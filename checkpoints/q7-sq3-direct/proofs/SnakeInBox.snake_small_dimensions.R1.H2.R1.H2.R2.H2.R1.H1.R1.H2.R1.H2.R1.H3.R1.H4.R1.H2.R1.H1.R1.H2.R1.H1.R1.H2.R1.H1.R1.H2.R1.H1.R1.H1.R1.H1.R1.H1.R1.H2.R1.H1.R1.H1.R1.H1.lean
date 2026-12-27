import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147)))))) (.fork (.fork (.fork (.fork (leaf 9329238147) (leaf 9866109059)) (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651)))) (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))))) (.fork (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 11545744547843)))) (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))))) (.fork (.fork (.fork (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (leaf 90719709601923) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 21441080778755))))) (.fork (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507)))))) (.fork (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623))))) (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))) (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 40134925950981) (leaf 22541666230281)) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 40134926082057)))) (.fork (.fork (leaf 79791760605869319544422404) (leaf 92919001325703)) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 92919001325701))))) (.fork (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 110512261243017) (.fork (leaf 118482109704489460334379140) (leaf 118482109776547054372307076)))) (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))))) (.fork (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 1155085) (leaf 15944059559941)))) (.fork (.fork (leaf 24740152582149) (leaf 42332338626565)) (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42334217707533))))) (.fork (.fork (.fork (leaf 81000834017453136196747268) (leaf 95118293049477)) (.fork (leaf 112710479093893) (.fork (leaf 112711552835717) (leaf 112711552966797)))) (.fork (.fork (leaf 119690002524450360552145028) (leaf 119691183116071077963448452)) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 81605370723245044522893318)))) (.fork (.fork (leaf 113810124955783) (leaf 113811198697607)) (.fork (leaf 120294539230241169366663302) (.fork (leaf 120295719821861886777966726) (leaf 120295719893919480815894662))))) (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459)))))) (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 83418980732527781374738436)))) (.fork (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))))) (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788)))) (.fork (.fork (leaf 1237015) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47830836371463))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47832447049751) (leaf 47832446984199)) (.fork (leaf 84022336846697872777953286) (.fork (leaf 87421443301511) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 100615985488007))))) (.fork (.fork (.fork (leaf 122713866717090412655427718) (leaf 1253401)) (.fork (leaf 31337759301641) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259)))) (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 6107144219) (.fork (leaf 2080595987) (leaf 3959676955))))) (.fork (.fork (.fork (leaf 1812094987) (leaf 3959644179)) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819)))) (.fork (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)) (.fork (leaf 10537361555) (.fork (leaf 14698127515) (leaf 10671579283))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10671579275) (leaf 14698143899)) (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))))) (.fork (.fork (.fork (leaf 15944730714125) (leaf 51129237069845)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883)))) (.fork (.fork (leaf 88521223397517) (leaf 86322065875085)) (.fork (leaf 121506572230797) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))))) (.fork (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343)))) (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 88521357615255) (.fork (leaf 122606352326811) (leaf 87421577519247))))) (.fork (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 122606218076303) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))) (.fork (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657))) (.fork (leaf 53330676293649) (.fork (leaf 106113677910169) (leaf 106113677893785)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125736550106432867944038544) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))))) (.fork (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528088969221) (leaf 88255274378863047984037892)) (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)))))) (.fork (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))) (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103))))) (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903)))) (.fork (.fork (leaf 127005875298439) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (.fork (leaf 31338833158153) (leaf 57728185999369))))) (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 92919941079177) (leaf 128104447402121)) (.fork (leaf 128104447385737) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)))))) (.fork (.fork (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 59927477723179))))) (.fork (.fork (.fork (leaf 59926403964941) (leaf 59927477723173)) (.fork (leaf 59926403915789) (.fork (leaf 59927477723149) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 103915460059301) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 34637770743823) (.fork (leaf 61027123585067) (leaf 61026049810447)))) (.fork (.fork (leaf 61027123585063) (leaf 61026049777679)) (.fork (leaf 61027123585039) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))))) (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957)))))) (.fork (.fork (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 106114751766697)))) (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 1482805) (leaf 33538661720085))))) (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 134702859460787)) (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 34638307680279) (leaf 93696104730989123407855654)))) (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 135802505322675) (.fork (leaf 100617327796375) (leaf 135801968418983))))) (.fork (.fork (.fork (leaf 135801968418967) (leaf 135802505322663)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453901671256282153110) (leaf 1515577)) (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553)))))) (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 35737953443865) (.fork (leaf 94300641405253634983526424) (leaf 136902151184567)))) (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537))))) (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738221977629) (leaf 35738221912093)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))))) (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))))) (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 192)))) (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 4362575929))))) (.fork (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 4362477601) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953559217) (leaf 12953559201)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 17248559289)))) (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))))) (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 42336097181701)))))) (.fork (.fork (.fork (.fork (leaf 55530236715013) (leaf 97926681115943859833552900)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 136617030250594996665729156))))) (.fork (.fork (.fork (leaf 1630279) (leaf 47834058006599)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56630687948871)))) (.fork (.fork (leaf 98531217785703672605851654) (.fork (leaf 118211393167559) (leaf 127007486189767))) (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 118210990497927))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127007083520135) (leaf 137221566992417901034094726)) (.fork (leaf 1646665) (.fork (leaf 57730333745223) (leaf 57729259986953)))) (.fork (.fork (leaf 57730333745161) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768))))) (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 114912455614661)) (.fork (leaf 110514274869385) (.fork (leaf 128107132035271) (leaf 128107132035269)))) (.fork (.fork (leaf 114912455598217) (leaf 128106595131529)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)))))) (.fork (.fork (.fork (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 138430640403998419151503498)))) (.fork (.fork (leaf 138430640403999518663131274) (leaf 1679437)) (.fork (leaf 59929625469003) (.fork (leaf 51132458688525) (leaf 59929625468997))))) (.fork (.fork (.fork (leaf 59928551661581) (leaf 59929625468941)) (.fork (leaf 114912724033677) (.fork (leaf 121510062301325) (leaf 139035177109791426989342916)))) (.fork (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)) (.fork (leaf 139035177109789777520525452) (.fork (leaf 139035177109791426989293708) (leaf 1695823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 61029271330887) (leaf 61029271330831)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))) (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)) (.fork (leaf 122609573945543) (.fork (leaf 114912858267791) (leaf 139639713815582235803861190))))) (.fork (.fork (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815581685712470158) (leaf 1712209)))) (.fork (.fork (leaf 62128917192783) (leaf 62128917192781)) (.fork (leaf 62128917192777) (.fork (leaf 62128917192721) (leaf 114912858317001)))))) (.fork (.fork (.fork (.fork (leaf 140244250521373594172883088) (leaf 102158438020455122562727954)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 121510599237781) (leaf 134705007206549)))) (.fork (.fork (leaf 134704470204565) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))))) (.fork (.fork (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940)) (.fork (leaf 1761367) (.fork (leaf 65426915254343) (leaf 48934106488855)))) (.fork (.fork (leaf 65426915254295) (.fork (leaf 65427317907527) (leaf 52232641372183))) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 103367511432038389123694614) (.fork (leaf 122609976631495) (leaf 135804116164807)))) (.fork (.fork (leaf 118211661586583) (leaf 142057860575698924233867414)) (.fork (leaf 1777753) (.fork (leaf 53332287348809) (leaf 53332287348761))))) (.fork (.fork (.fork (leaf 53332287234073) (leaf 136903762026697)) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136903761928345)))) (.fork (.fork (leaf 1794139) (leaf 67626206978075)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))))) (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693)))) (.fork (.fork (leaf 105181121517887267174711324) (leaf 139103053717709)) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 143871470702081848601313436))))) (.fork (.fork (.fork (leaf 1826911) (leaf 53332690001999)) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903)))) (.fork (.fork (leaf 53332689936415) (leaf 69825498701855)) (.fork (leaf 140202699579599) (.fork (leaf 144476007398866557538582686) (leaf 1843297))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332690051161) (leaf 53332555800657)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6913040483) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7718363235))))) (.fork (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435)))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15772459235)) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603)))))) (.fork (.fork (.fork (.fork (leaf 15772475619) (leaf 16309346531)) (.fork (leaf 15504007363) (.fork (leaf 16309379299) (leaf 15772442819)))) (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))))) (.fork (.fork (.fork (leaf 59930430972003) (leaf 64328745918563)) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 55531981545509)))) (.fork (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))) (.fork (leaf 134705544192165) (.fork (leaf 146289027247455171178430628) (leaf 1892455))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 62129454243913) (leaf 62129454243881)))))) (.fork (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 136904835670185) (leaf 147497805479605312215908520)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))) (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 110016824868412175078228012) (leaf 139104127590605)))) (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732))))) (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574823)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799)))) (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 140203773452463)))))) (.fork (.fork (.fork (.fork (leaf 131407143362735) (leaf 149311710749391465442230478)) (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 62129856946281)))) (.fork (.fork (leaf 111225898279995991730552880) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))))) (.fork (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (leaf 112434676557187077582389332)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461493) (leaf 2023543)))) (.fork (.fork (leaf 69826975162455) (leaf 69826975031351)) (.fork (leaf 113039213253971786519593014) (.fork (leaf 140204444672231) (leaf 140204444672215))))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323383)))) (.fork (.fork (leaf 136905775554793) (leaf 141303956299993)) (.fork (leaf 136905775456473) (.fork (leaf 136905641238745) (leaf 152334099125940578825339096)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615675))))) (.fork (.fork (.fork (leaf 8523833459) (leaf 8523833403)) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 17114833147) (leaf 16980599019)) (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17114816747) (leaf 17114816731)) (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707)))) (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))))) (.fork (.fork (.fork (leaf 68727732084829) (leaf 68727732019293)) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 139105067180253)))) (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))))) (.fork (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889919) (leaf 154147487882384119948886206)) (.fork (leaf 141304358969537) (.fork (leaf 141304224751809) (leaf 4210947))))) (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4210951) (.fork (leaf 4227337) (leaf 4227341))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243725) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733))))) (.fork (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4276503) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))))) (.fork (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4276519) (.fork (leaf 4227369) (leaf 4260137))))) (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4243755)))) (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4358443) (.fork (leaf 4227373) (leaf 4243757))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292909) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4276531)))) (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151))))) (.fork (.fork (.fork (leaf 4227385) (leaf 4276537)) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4292925)))) (.fork (.fork (leaf 4211007) (leaf 4260159)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))))) (.fork (.fork (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015)))) (.fork (.fork (leaf 4260167) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4342089))))) (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4309323) (.fork (leaf 4342091) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (.fork (leaf 4309327) (leaf 4211027))) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4211031)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 4276567)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4292957)))) (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))))) (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))) (.fork (.fork (leaf 4227433) (leaf 4276585)) (.fork (leaf 4309353) (.fork (leaf 4227437) (leaf 4243821)))))) (.fork (.fork (.fork (.fork (leaf 4292973) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829))))) (.fork (.fork (.fork (leaf 4211063) (leaf 4260215)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4325755) (leaf 4358523)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4325759))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453))))) (.fork (.fork (.fork (leaf 4473221) (leaf 4407687)) (.fork (leaf 4473223) (.fork (leaf 4424073) (leaf 4456841)))) (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4407695) (.fork (leaf 4424085) (leaf 4456855)))))) (.fork (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))) (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4538779) (leaf 4424093))))) (.fork (.fork (.fork (leaf 4440477) (leaf 4489629)) (.fork (leaf 4522397) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4456865) (.fork (leaf 4424101) (leaf 4440485))) (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))) (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))))) (.fork (.fork (.fork (leaf 4489645) (leaf 4506029)) (.fork (leaf 4555181) (.fork (leaf 4407727) (leaf 4456879)))) (.fork (.fork (leaf 4489647) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4424117) (leaf 4440501)))))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4555189)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4440509)))) (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4424133) (leaf 4407751))))) (.fork (.fork (.fork (leaf 4456903) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4538825) (leaf 4407755)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538829) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4424145) (leaf 4489681)))) (.fork (.fork (leaf 4538833) (leaf 4407763)) (.fork (leaf 4440531) (.fork (leaf 4473299) (leaf 4522451))))) (.fork (.fork (.fork (leaf 4538835) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4538837)))) (.fork (.fork (leaf 4407767) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4407775)))))) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4424165) (leaf 4440549)) (.fork (leaf 4407783) (.fork (leaf 4424169) (leaf 4506089))))) (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))))) (.fork (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))) (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179)))))) (.fork (.fork (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))))) (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 1794059))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 1925131) (.fork (leaf 1925259) (leaf 942091)))) (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 10200743955) (leaf 10201751576))))) (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851)))) (.fork (.fork (leaf 11275493416) (leaf 11543085075)) (.fork (leaf 11543928876) (.fork (leaf 11678146606) (leaf 12080021523)))))) (.fork (.fork (.fork (.fork (leaf 12080799796) (leaf 12214255635)) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))))) (.fork (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556)))) (.fork (.fork (leaf 13825064979) (.fork (leaf 1794067) (leaf 1204315))) (.fork (leaf 1794195) (.fork (leaf 1925139) (leaf 1925267))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (leaf 92369177608216)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))))) (.fork (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (leaf 112160387203096)) (.fork (leaf 113259898847256) (.fork (leaf 10201292824) (leaf 14698086424)))))) (.fork (.fork (.fork (.fork (leaf 15771828248) (leaf 10201489432)) (.fork (leaf 16308699160) (.fork (leaf 11274616867) (leaf 11275624488)))) (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))))) (.fork (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))) (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 745507)))) (.fork (.fork (leaf 1794083) (leaf 1335387)) (.fork (leaf 1794211) (.fork (leaf 1925155) (leaf 1925283))))) (.fork (.fork (.fork (leaf 942115) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 95668786282536)))) (.fork (.fork (leaf 98967321215016) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))))) (.fork (.fork (.fork (.fork (leaf 109962437656616) (leaf 112161460944936)) (.fork (leaf 113260972589096) (.fork (leaf 11275034664) (leaf 14698217512)))) (.fork (.fork (leaf 15771959336) (leaf 11275231272)) (.fork (leaf 16308830248) (.fork (leaf 95669054717996) (leaf 98967589650476))))) (.fork (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076)))) (.fork (.fork (leaf 14698250284) (.fork (leaf 15771992108) (leaf 11543666732))) (.fork (leaf 16308863020) (.fork (leaf 11677425710) (leaf 12550783022)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11677491246) (leaf 109962840309806)) (.fork (leaf 14698266670) (.fork (leaf 15772008494) (leaf 11677884462)))) (.fork (.fork (leaf 16308879406) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))))) (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 14698315828)))) (.fork (.fork (leaf 15772057652) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 12214296630) (leaf 12550848566)))))) (.fork (.fork (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 14698332214) (leaf 15772074038)))) (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))))) (.fork (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236)))) (.fork (.fork (leaf 13825957966) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 1925179) (leaf 1925307))))))) (.fork (.fork (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502))))) (.fork (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 1925187)))) (.fork (.fork (leaf 1925315) (leaf 942147)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))))) (.fork (.fork (.fork (.fork (leaf 112163608428616) (leaf 13422518344)) (.fork (leaf 14698479688) (.fork (leaf 15772221512) (leaf 13422714952)))) (.fork (.fork (leaf 16309092424) (leaf 113263388508236)) (.fork (leaf 14698512460) (.fork (leaf 15772254284) (leaf 13691150412))))) (.fork (.fork (.fork (leaf 16309125196) (leaf 14698528846)) (.fork (leaf 15772270670) (.fork (leaf 13825368142) (leaf 16309141582)))) (.fork (.fork (leaf 1925211) (.fork (leaf 1925339) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 1925235))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x12f816bc58472c20214e00eaa0ee7079b81e741f5e07de03f15633ac20214e00eaa0ee7079b81f780fc554a6b07687a503d501444097d5b8e080284926bca220980828044c02280114408a404a5074703a580eac075903b001d940ecc0410025001444097c0b5e291b221b8b03e0eb76a59a51aebcac1608af2c07484553b517014de0b972bfc21398354a136e61d011c24adde8cef467b233e927fa075d475f214c00cf00cf7067d83a79af2e875246d3036dc1b2e103545430e9800e60861d03a821b840a240e0e13fd074d577a15ec00eba85ba0553a2f1da8b82047229195f3d0c440e9e451392ab009e4d7e622140bee85e3a1955a8b807304398a1cc90dc20dc60372039dc1bfe0e1703a0042bc194e8ca6463f0305c0cccbd5e0673819d00a181396154e8bc74633151700c440e9e61228289c955807504279275e409c00bee439821cc50e6486e106e301b901c1c0738073b8377c0e800488085781241194e8561063f4a0aaa2e01654af2e0ebe42dd017640ae440bf22918f7bd0af057a2074f35e6a1e5c2a9d178ed45c051392ab009e4860c2bcc0581a09d0188622f5123038c5517256a41226bbc55a12b4755e310eb0079e07d701fa81fbc051105af4bf185e321951a8b8577e42f502f580c6a065a076381444097c0b5e291b221ba98e55d3c0a220b5e025f15bccaeef5daa171f53fa08008bc66a2e0205c0984098604c3813100e92076803b503cd81e8f5216a46c886e2bb123abc0eec07d603f4154a478b55d50aebe1053aeb1545c03b203a3d1d6cd236645c011043a655d590fc359c2add48781ae0108d603a301dd01df655291d9f574943a301da81dde0efb078356fc8553a2f1d0caa8a6f2b8d218e40c740cc603b201e040f5207e103f703fec0a220aa7425f02d78a46ccaf944370171863f6571e49b726a94adde8cef467b233e914bc0530033c033dc19f607d5488fa36981b6e0d971d3001f11153c73b20f6cd68e430c1256977441444ae2a8f47025f02d7ab3955bfcae241053ae1756fa425f02d78a46c8886043715a447e3c2d78ae008936025f148d910dc56912b4203ad90e98d6f5919b04beade305cc075f81fa40a2204beade5545c075781dd80fac07e8ade905c6acdf4c041ebd05aea9690b5e28e5a21bab384195116bc4c0a28e5a6a961d7d517016bc4bf128e5b54a410dc0792a61d040145e3a20b8098204c50263026380e940e9703b483b580f380f3e03d303d58103c0bdf2b6483c9d7b72914646cba33ec19f40b5e09b75236827315a4d80f00aa76b5e01e55144e545c05af148d99406886e02e356b485af1280d0b8c56b72a8f8784aa2e13f740c441e8a13bc87004380a1c091c0c8e074370837180dc806e506e701bd01c5e0e7e03768383c1c4e0739038b037981cf6071c2a9481860215e07844e3ea329d3dc404914248351707bd9272a0f4085ae97bd545c02c1122e23d5559f8ad0e5688075b81fd00fe52fce0b5d58e20fb4d67842d75441828815a05acfe3adaacf8877942d74bf483f2216ba5f8d59e57ac007daaced567643ed216bab19c2d787b760eb703fa567083a483cda45bd5172b3041249a8b804e62b2fa2358128c074603b501dd01dde0efb05af154a4ac6e850e298e51cbab2b214e00eaa0ee7079b83ebc0fbc0b5e2a94d633aa2e122e0ac8a860e05af159351e8e07e8291a07f1aa2e01444a46cd4732a7f958f51d6c8b8ea8fd545c028882d78a46c90532a39953fcac78550ca639545c075f83ad9600152d2171d51aa0924d45c04a3949d03b641249154e86554253029dc0a78053e075701dd40fb00fc603c5229bcaa0085c62afda18380a2255fc03d72da25171c0aa76a2e01f69206a936e439821cc519de8cf6467d24ff40dc20dc6033c033dc19f607b947070385c1a0c0da606db8365c0c68ba60030e818a01efe851204ff21431114c045e08d106186c790aa76a2e157590b2a0511254fa2e380fb4d545031101ee5981407ae45139046cabca3d0b6a2e109141efec41a42ba55dfaa2e12825883485742aef03dfda15278ee178c8ba602f0017480bf005990e532301a130c3eddaba207da428882e3a54fc1608aad407ae422501444953ed59c2ad635719a8b84138a0ef0aa76a2e01ee5144e411b0fad129680fb89c35422f0f3750cf0068e035c035dc88f097a1424ea2c982c340628062b816805336848002a53df4aa2e015c8a0ee8b3f2ad3217661e5c2a9da8b807b95d35905bc82360f7f42c8278ed83290eeea8b809262ac2a19e00d700d77036402c98ab140572283ba1764491ac3cb02bc01ee582de411b0b21545c283ba2f190bb229aa2b3d545c06d3155e10ae4507742ec82e9c8260c13a07bfb1179829405780b210aa76a2e015c8a0ee85ba059f8f47074d607b94c7b83dfd3c76c11b21ddbe038553b517009cc05102aa295511124c470928e5a1f7126dc9aa5252d233bd0cf28cf6467d24ff40e348678033d033dc19f607b946e3034181b4c068206db8365c1c1e3a60030e83dfd750e8512045309fe843751cb8553b51708e1251cb43ee24db9354a4a5a4677a33d927fa439f438ca19e019ee07b9422f01b8419fe0d0606d30347c1c2c06345e2c018a025583dfe0912551f42881548d0f3a0fafaa234674456783cf8171f5362a8b855102a8a22b3c0eb20eef079f03ebc0fd207ee2a820f5eaa81a1e74171f5402171f2a7ea96885c82a5403ebea8055170159e0759077783cf81f5e07e903f713006a6c42e3ca9fc851194070511953f0749916f54ef422601d180eb00ebf03b203ad90a22545c2a7901d31a97322e209cc545c2a5cc90682003534909cc051025f8953609554846c023703b390a643e01468b21a310cf00cf706bf81b200da206da036301b50228cf5e2a8b8075903bb03bbc0fd207ee9281545c2a64a2b3c0eb20776077781fa40fdc48cf1ebd051125f8952d9a9828e8e03a6b01e0a9732bd6154ed45c2a5bb52e911ac0efa03c0cc0baa5c4a0484375236a9265236876bc96d875b81de64bb4160820a60b8e2a52952a0a908078547af03c981dae074c03d6c975826081e701e7d520e0a20549d426081d280ed2079c079f10e683c255170a9268acf075781d640eec0eef03eb01fa40fdd245e08008bc66a2e125350984098604c3813100e920e9603b401da81e6c079e03d251cc827354828288c8cdaa39951f90b900748a8d30bc66a2e151b9159e0bd7075781d640eec0eef03f481fba60241d500ee80fae03ee8144604ac1001a8d68408a8d548b70288c2d58553b51700b900e8f03c903c5c1e0e0f1603c483b3c1e3e0a6e0288c33a85e3a195517cc0be702fa01868186c0c37030e019900cca0762076303bf81dfe0f4e07df03f5c0ff80fff02f6817c00cc00b5e0288812f8a88150fa7ac10b6aa468861297bd0fe64553b50a97a00860e28c9a6a9426be886e03da2bab919de8679467b229b80b2a0678033d033dc96bd5052154e8790453782e5ca326886e2a10a4db9354b4c7a0f68861829c72bab90b2a4b5e29fba1b210d9286ca433c019e819ee0d06034101a881b7c0d1f034e036dc154e8bc6432a2319c0c440620061f03de913ce0cb74e532289c180c06011c8e83e192fae0fa7454b033990bba43b4093b53d24677a19e519ec8678033d033dc0d5c06a206df0347c0d380db70553a2f190ca88c67031101880187c0f7a44f3832dd0bd88a270603135b4723a07cc47c325f5c1f4e8a9602970a775156c85dd49990aa745e3218880c400c3e07bd217b1144e0c0626b681f31a7868d06433c02e9a1a3d4e750cf00d0e069381a900d840dae0faa018f44b7c0400424922a9d0ba2284505d3011a184c24132022f021381f0c840c4cf505f5c08301ee207d3a14b80a388a7e0c6b34e6808ba894e4376215440dc2f13e0d024347545d43b58200a23b832d284914453011640de084684370811780dc00e167e5d531e29c221b210d948678067b81b081b4c0db7299c86348553b4dad0cf006da036f14dc50c440f7a4513909141f0c97d707d3a195174de0620065ba19140bb4738e76588fee459f905b8293ac16fa6a10d0606870349c0d4806c206d3036b80c68d33946db236dd0dba867a067b833ec1a9e0d47036501a44a69e3b2c47f722cfc0c5a416e0a4ea63dc2c9c5c26154e8bc6431101880187c0f7a5f78018f422c81f5402f62289c1f0cba810302935b42fae07cc47d3b049d0a8042c2319d0654699021b251b2c867a033e01ad00d800d7e02d894c8486ea8620061f032dd7de011640338018a47bba284520eb2170909610e2e76da195274de14ef76593cfd1e694375a94e94c3911ac0efa298a949b508854a4a154e84e60220822181d9c87794537c7aa824922a9da53e84e602208221826dc8cef433ca33d919f48678033d033dc19f60d060357036980d040db706cb94bd1128e0ecf54c9029bd3d641951a5dc8cb603ff03f9d3c751e0e0924865548a3018d10c3a52cf42e7017400fba07f2478faa6489814470908a881fd90ff287bc45af815c8166e871e471f238fd0dc20dc6037201b800e60071a0374244ea965a1f653c52852d8f550aa754c9130288e123a6008a894ab18f54852d056302afc14ce0a6f03c321e214864a1ee430f015284850ba874264022980a008e0e4707a1b841b8c0730038d040d6367c2a9d0f1887f04537892fd0a600a5e03e4a1f490c8404791ae6a25fdee2549b508854a3208028bc7456b815b00ada056e077701de01f5c0fd607ef4c8da9462235809320efa03c01466c76741249154eaf624677a33d919f48678067b833ec1b4c0db706cb949cd128e077403c101db13e0e497245370e98022a205c60c7b8e9b4e65548d50ffc317443daa1e453c752096a4ce526343c103f781fcec8b80f6b08d6077701de591703b5e08028bc7692ca2b5c0ad8056d02b701de01f5c0fd6991b04924553b490d128e077403bd21db15dea0a6e292603b3d172e2047399504891e3204d7d19de8cf6433c033dc0d880d1f6fa1524143eed1bf8553b48f114dc460503f94d1d8553a3d9c92da87b063d5229bce28c414e919c7c1c171d25ca0800d2054204010240898093603a301d280eaa0758075f81d881d8e076404030f76d1a0c8d07434221a190cf0067a067b833ec0d900694034c035b80dac520f075b22a9da41c074c4537101fe302c7c1c82744c4c228c1047119e23ad90a5a053202980297a310c2f190ca8d1dd42f502f580c6a0cb603b281e000f0407aa03f103f780ffc0fff06570c5d10c1c51e9430903f9da3da848905cbcc3483c8af1900a640b8f5e5b07b54553a29b8a3be079168f083f9d80fd18160b903cb473d5048905cb4c34820022f19a3968817026081308130c0987026203a580ed0076a079b03cdc0f3c07a407a701ea660b546cd0a700756077301dd00f3807d607d701f741f7c07e128df10cf83d6cdf286fbe87d94364219e00d5c1e294296814c814bc05308c49040068c9a205811ac0e8e03b483b9c1ddc0efa077f01e04100e092728cc03b39a33684e60553a29bca33885c605cb925343bcd3d0e5fac2a9d1dae85369a3b0aa74244946509a3c3b5e8faeb2fe154ecf3e27aa145b5a2de5185603c03c9d6fbe86ca467b829bc1a3e39330f094bf10553a29b8154e8a6f28bda1e490f6cbc6412153a52a8baa1e410f68bd005eb313029542d42c40ed80785577801eb8171f250280f050b10e9b04014249344c5104e04140252012941d8c076602081457d0b8c05c928950eb7a8a9b42c40e9ad147422501d2178c8049d4347219e00d880b8f7081514c03a6adf289814368a638493bcc75bc1398a292cc7c798b40bf28a3131f075bc16088a4651422850875d8553a2f1d0b2a27db02b903af97bdec0a3684283a79144e4aac02792183017dc87314f7abd0fa894a171894064bf1254f944a80b9325da6f952336178e8655685f217d40bec0639031d031d80cc40cc6066383c180be20cbf286681ed9a22ed11655ff511243070f40050b240a3985b0401424922a9d18cc0bbf0329239dd0e788e7b439f21b841b8c06e506e701b800e3a072103960397c0e74072a0703038dc1bce4c7c03fa3437d0b2a285965af02c9c1fee862203df2289c09e49c6f4c88214040afc04e102190219c0c6407d542e282d59177cc32304b7012403c941fe1154e857202c92f7bd468ac3776868a1590144e134703df21e494108e4ce080289e64279210917694df286fbecc0a1b4531c240fe886ca43fc2183855d60ff7467b904f41a3e39330f250492432ab414d094c0a77029e014f40a7c077503ce81f601f7e50ac5befa1b210d948678067ba4d183d732a3998f9429e0e00ca0e357907da430c1428d0894d81a6c0cd09c684e811a9115c2c13093b43b71a0d04014553a2f1d1f6e8572282d341dd167e507e284281ee56fa81bf7208d870d57bde886620ca105e93268856603061066827948210093a84560235234190cf005d9819b0aa7451303dfd118c062d162029434bd0c2a9d0fb8a9d945af81c650e348e37438e21b841b8c06e506e701cc01bf60e7b0703929aca0bc04f242b2015947baa8ca64653a1902160c2a9d178eba4542b326908553a9f68814607b943ee2289c16bf0de609248655680621738173e05d003bf01e981fac0ffa049f140956f9437df660511c240fe486c84365246940fec87f9433c033dc0f78857205af936b01a0c0d1f023521275114c2d2202ce23c7d0e3c8e3e471fa1b841b8c06e4037001cc00e3406e84a850f67680eaa16556104c7b078fb3708171ede860fecd00d558401fc998f6460542b907bb9089206e04370837780e5205b642daa190847bcf4026e1c1005178ecfb8441701314098c098e04c783b581e9e081e05ef9280d154e8c6627e383c9d9fc28595142ca18880c1c079545138277d0e008701470321b841b8c06e5073f01bb41c1e0739073d842bc194e8c7e0627048c913f6854508bb07a245c781e1199a28aa7430c011280ae44cd04278a25f80e008e064703a71c90dc206e506e701bd01c5e0de6038e0f7b00920a7db20bf05909be50df7d981407a04365246940f448cf703caa15c81a3e4d36024eab4444ad41e1297e24e630200a12499f3888de046f811c008e20eff020701044093c076c66e713e8d0912091e448faa42d5610a8621d9eaf13024ea1a390cf006c41b03b840a7c7a12247a00af1303070ac20093acc0e43473355d0cf02eae43624714a7c4934740f0acc7c26b0a93023cfc2f1d0caa861a061b018700bda066003da21e419efc4c7c981d0aa742c1011280c304f56431103de9144e4f6f05d3012750d1cb7b4433c03418f5341001174c049d4347234791a3e8678033d033dc1a0c06c0067b01af808d29ea60206216c410ac0429045f83e190bc018ec4beb863602e150d288146ecb2159e0759077783cf81f5e07e907eb81fb89808494047af217189e820b8e07e3a2e3c1e2c85820f7047788553a29bc171e3c5a12be09262794a2b3c0eb20eef079f03ebc0fd20fd703f71301092808f5e42e3137bc99988532052f014c08c2a8f1608028492676a22098104e04140252012941d8c0766278e937be78b417186f6c867803640df7c919a05c91d6f4ccc42aa93be998f80eb7677e81d358e1237df66050da290a600532075f246940eba860e03a92d3140e908e9e42b9011e479fc05d16401044a03a422e3e6ea531f01d6ecef003a6b1c249814368a475f21d750c1d2b5209cc0618205f9148c9dbaa8594553a17480c440e9e553ea289c0a5c0bb6027923a9d137c07504230cd7383aea15c84fb60590475f2d8310af00d06433c447885e3a19559ce885f502fb018e40c740c77033103318198e0f062763137be75fc17186f6c867803640df7c919a05c90fe90401675201ed98e1237ca1befb30286d148ff743fa21b21234a07f843070abac16be0678067f834185dd0846a473ba39ed08b086e1037281061ee6c139809248aa7666633a149d1607f4430c0bba11cee873c439f21b841b8c0dce037a0387c1bce094e674601e490a6207ce4543b60a98fd9ccb82c110b5556104b7a02e40d856616cabfd0c1c061813ed0f4000fe8bf5143df21e4996f404450447875dd63f607f85b04b37b0370412490caacd5125f8937ed094c0a77029e014f40a7c077507df92a7d0b8c4def273001eb96fbecc0a2548368a8273131f00fb486180553b33310aaa0b8f03c5211289c7ea8596504a18880f728a27208d8e93d8834857402c4939181f3e852e07c7211e61bf50a4c09e487004e5021b840c94071214ad0aa747dba15c80b744e0407c7214b81f3ece341b0a89f6a703417449c5686e1038001c643af229d947bfb04e1044c1005154e86e0038901c940e6005b2270781ee59c3685641dd5211e0105e84850270852aa09c0a7650e34871c46e3037381bf6072a0703816d97ab60478855d0aa745e3a289c37ee411b214982fb90b208c1614ad07b961ada9d98321011e40a408e1e4388a1b841b9c0725072bbd0ca6f8217186f6c867803640df7c9550c8cd24bb22e5c9ba925c69bdc852d9a394d1c42aacdeba1c032d88200a12499b9888de046f811c008e20947077f810380822049e26ec81db16fbe8532029804695acdc13989b9c4dd30767ad81c7968b2260912091f448f2a8615610d7620de0b7c6408f0492432ab36a50b9c0b9f07fd136b01ececdc2263e8f1f85e3af4010a620a5f03070ac201f2e8fa643f9325a10c841eee437021b990dc20dce0394839dc1cce05b54329215d10464df7d0a6411a57a2d0bc7432ab3599186c061c26cf81ed16f944c0a1544b68a8553a13989b0e07905e80214c414be060e15840bab90f988fa76607218881ef48a2705430267c20228e0e437081b80176c1eee9af70aa745db135c41ef48a2726b681f310a5c0fa7663e1303908940582030c134a12fae285947c3211840ba42c405286c41293ed21838561006225d5d0aa745430190808f2099f02912d9ac808d35709ac684e686753d76263e01ec10f18b68a43070e955800416089aae84e61b453354a3c6d0b108f54a4c003c2af4010c1cb2f608028aa745e3a20b8098a04c604c783b580f3a07a607a79280d0b8c4d3e660512de81e4e87a045374d3783d1334710a5a4cd142b9134d81e4eccd06bcd0aa74299029780a6007845aaaa1e690f30847904bf817583e9206421ec6052185e3a19550c3405ed033003f997658b615638481839539429b885890cea9a1c85c605cb0bc880f140f17078f83c1c0f22079203a403b3c0f08079092810bc7432ab339517cc0be702fa018680cc80665076303bfc1e9c0fd707ff817b40cc00aa7663d01ed114dc4cf35791217207a00860e15392174a609c1e4198f80fe6430c0112899d24c2026271028c50b2ecb20a940a9707d3af7f47c341005154e8bc7666621304098a04c6074b83b580f3a0f3e03d301ea89406cc7a0793a29b8171e07846668131f03d0412490c30044a0f7504f1a64da3ab80eea0f3707d781f600fc40fc6254fa2a9d98f405e003d7229b8171e078a665d131f03ed4186008944cae261f1313850b240a313ed0e8c453b287b94c7bc11b8553a195119ac4c2042e91301d0a940966054b819e01efe86b806bb8289882940b2614cdaa7650c50169208028bc76644a2b3c15ae056c02b6815b80eb4077803cf03f581fbc0fdf040f8104817bc05f297bb4c7543b081df80f4807e903ff03ff8985c0aa7478fa29bc98f44c7b55843a56a63b07f2832a2df7d981443b30d912a1a92d10aa7661d122dc985c4c6743ac83bbc0fdc4c04078b32501171c0a6f23fb0fc7832a260dc987c4c4e14bcb028c4fb42859033c0fa3d743219742009b30741ace0d7b06bf818d108d285b105c7018a40cdc04b0045f4c2f85e32ac209888046a42cc865d50cf006c821a38df7d64542f191a0ccc1d433c13028868eb22a0ca8855402a688ed6603c18d40eca078218ba21838985c1e3a03c8a7aa06000923174ab057c0b850b8f5e450aa743b303c180f2487f847fba1ed914de4af945c701fd1542c0618827b0654466b1302455b419511a0e8685433d019f01b0c06b05679080e05e7017a6451c2f1952f28678036410d1cacf42a9d0f608a6e97e70a6e853704e68e150d5e54ba86b0868301ab8826611a698020b5e025f49408553a171897f00f1642e403f1d14dc1e660f7748b885c703f1d089522e20ef28b8e929b0fe6219d07b08200a2f1d159e0ad702b6015b40adc075a077701de00fb00fd603f603f7c103e041205ef017c8097d2f76171d233696ba85c625dba1398171c07e445c783c5d8e1407e6638483f3d16be4a9202492da297bdc886e0677a4ff4163c867807bb21c650e348da60370837180c6886f4039081be00c501ee205a7a16a565b004ba129d0aa747afb2d7d0912053625bf81f99171c04924553a19550fc8844a1ef7a18600e32871a471b238dd0e38aa444370837180dc806e506e7028b80de80dfe070b039f81bf6071606f3039ec1c0e1ee20857812417be20ca64653a253918fc0907025c025bc0ccc913b4673826b9144e04f245672139509f814320b2a4b7a03f232de484a83f3e85bb0b720924865542250f7bd0c300719471ba1b840dca06f40390839f81bcc0e7b0f71042bc0920849146532329d11dc0c7e04a72199912de04b985290b8f1e2f42506c1f4b3c443712d541e2ec94f246692aa108941f920ca884891e80325d47284bcb41c2b218380fc8853102f1219c00b9207c842e88b2580c8418ec02daa1f990e54946f06e303f3d0e34bbaa154ecaaa4273029b8919a07e4430c12ca9091239424298817240f9085d102c8219080e34b1fc0b6b4a0454d7016410e32871a471ba1b841b8c06e5037a01c841cfc06ed071f037981cf61ee208578124109228ca74653211f0190e4b016585217484b7c05e2508fa1b115db216c60fcc8492650e023b81f9e894e45af825bc097216a294c407e65e28a187413dc08ee05b3811702cf42f1d0caa8639031d49658200a1249082804a5076301d981d6ebcc5256da12247a00b9425e32014c414be05c92291902fc54fa8ea74ebc81d4194ce075d609c09f6c75f41d21172e4ad3253101d7582ae0ebe45afc607a558217488a460aa7432a310e44b7c062202f123a7954faba3803622289c0ea086780279275e41a9c0d6706bd835fc0db406de04d783a9d0b620cb7429701914152c052442df2e038090215f20ebac0bf13ed9287075f42a9d144e65f6954ec6d32466caa5a4b9124200e9a07b607af81ed00ed80f6792250492432aa29dc0a78053d029f03ab80eea07d807df83f18951c494e0f5d11464d5281b21234a8d02154e84e60537123340fb48618253b27bb90894088e037021e290dc23942470f014c414be05c907c723e7d0c842eda5ee321929c2852999091205c920ff929a11c6e86e5073d929ac1f1c853186ff0aa74321045e2155d1e394ecc1749d07c1e29172e4a59252fa188074d4409e867b3c5160ab8a765829439e71eff0b5f8c193d2825161292d0ba425be2504a17890c443a3803dca63dc1efec24f65079e3b8200a2a9d1f6eca1c14eca1f710e328e37438e305289410ba4505af8f7550dc206e506e703dfd084804790370037981c0e082f47c72124109e48485051383e7d7a3e1ee6154e8bc742b30159094344a1c14eca1c651c6e871c437081b941b9c0730073d8381d78941764825c178a0ba425be0311128250bc487b95d1c1046c1efe9e3b612ba1c010c6004e003708385850b431384ff511f83ee41c71748a0dce070384f1878bc9718200a2a9d178e882e026281318131c098f074b83b580f3a07a607a783d58103c0bdf24cb1267109cc48cd03d0326c00f088536030c02e5c09e29c72438021c050e048e064703a1b841b8c06e40372837380de80e2f073f01bb41c1e0e27039c81c581bcc0e7b038e07b88215e04904248a329d0b743d2824dd82a9d18cc1e380477016d018fc059242c82f6a082fc8ace45af82a3d08ba0c4e24650aa742ae8289c144c07954797278e011dc07985ed10f47c3cd42a9d0caa84891e802e50979683c640307029b814be05e24278a1e690b9207004e3921b840c90195e473f3df28793b0e680f08c70a236991859e28c21b893240f27646a32e18553a195109cc48cd03d0211280f08bd005ca12f2d070ac860e0296814c40bc4867003cc2b2580ba218ec02e4819080f44857202dd0f63056a811235db5077a92e937a092e50fe603fa496982c1401e83c903b3c0f200f1f919f07b603da01db01ecf245a0fe525021ff42ebd224e8f678553a29bc9292494f03db323340fe88b97030c0194963f60e77439f21b841b9c06e0037a0379c092284904200a84c4249413989297252a0b040612803d1aa592113d856fbf086e24a0a13986fb8368943fa21838172eabae919aa85a919e491647af21440922e0fc7432a3241910dc491a078b2e1590a640c672493817890ce018371c2ba32dd0cf006dd468b033ec0d22aa660d8886c646c7219e019ee067c034701a300d0a048e5ea1811a909501276154e8a6f05cb9ee0a4620654a489a16085671007a0a220aa76480124180f60c39a03c6229bc9210860e14c930009970b1c29df4c2a9d8f54852d029a829bc14cf1fce154e886e247681ec191f03d001d19092d03c2c183891e084891e320f2d06fc0852d02e4aca28553a1e15535a92d2154eb68948a330e68183e0611030701b210d948678067b81ab80d880d1f06db8a6487b903a555665214d414de0a670787a1e217b7e6952228c86c843652365d874ca78e09cc05119199058285ab0aa745371231d0c30407e91710654619d23f1d9172385b435aa35b90cf00cf7036d01b180da805e25992863483073d3d82c14605820022f19102e04c1026102618130e04c4074b01da00ed40f3703cf01e901e9c07a9040702f380bd20511244721718912a0f26644d221b86d12ba5552603302998122a9d14de0b8e23bc0f3f827302e38171e0f3f4783abbc870a304fe90120f266437221b8154e8a6e02888a668910048820783b208d905475dd172c799a124c29bc15e6a1e510d8c8d8e467b819f00d9a06850235222b879788c2642c10e955172c2f131e0f0aa7432a229b890148511241203c1d90ae8a27051301e510f2ca9d414e701884641486c4433c01a380d4206da024eb0e6465bca7505334485345cb42ed824922a9d0ca8865557e3218383ca2863461a001cc10e6486e1037201c500dec07400857920bc641486c45cda819e00f2c868e06a701b68093a8cb744af815340cda094e6413819990f328a8e6fab092614e70eaf4751c3c634457063b157ac11a20c8a04800a4b060e5f8d0489901b06c44362a1b191b1c8678033d033dc0cf8068e06b3835fc0da206da036f01a941acc0d9f06b701b340d0a049d45db39309e320110878f8c82a8c0a3cfe09cc051005af11fd41e0ec7fb4296829780a6007994797af1481e7e88866f9546914a35818481e7e8b97126047aa8244814ca34951f841e3c07854787a78e80f108789076703c581d1e051005af11c288fc49146436431f4d1a051975e5ec19518fbc05cd8f9b0754077301f580fc007ad428811848f14d1a048ed28d1663043de9836421b290cf00cf70357036ddedfd1f151d5e077603f683d790fa08b5e0220c323828882d788f6047be43c001ed50882df82080086545ca1211b0100e0927076baf80508820d16634088a6d0cf03d808ed3074c5eeda3a9908820684447f1331882991e341ebc0f2603a603b5c0f5a07b502e491e7d12f71e6e16bc4799028891e688cda1e160913045a0ab0466d03c2a2e3c7990860e205f91e4083fe1ec64fb607b25e5a146f85e3219510a20477842f502f58196c0ec703c002d780b92477a18ba218385ff4466d03c8a1104171edf8212f6466d0f230b5e235911b10097c0400637891bd08ea88816024c0201c124e05c923b0119b41d9c8441165fa345d0d18867a067b81a000d0887be8eb83de9233691a0876741838228c86c8433c0345860000ece45c7be01820031ce1081205c923a581d717bb68d066304439282b90f76d1a0c8686433c033ec0d9006da036b0451829de233c43af2110416be0e8f609e08cd50afc2c7a08008bc66387a1014101e05e603dd217248e3007e552b503c590882471f4362a1b191b1c867a067b819f00d00068c0342811a98c12116228de0fce45af9181d0c1c0b8f2090bc7e8249319b01e2cc71305c7bd6c8362219e0174c3d542009467402492a6488cd847070f0d257a87411bc91e7ebdc1832a31b410c1c10355b4530e800e60873249b721e350dc206e4067b23a180e800cf7219ba36dc0cda5faa0ea80ee603eb46318299029780a6046152310918748dd08789635c87c68553b1b590c1c1035439821b848daac3a002e30d89c1e1e878643c421e35150c061d0321015c99b4d1b488da643a0797f3d85228d05c61800102fc8d94368a61d004db979fb0482228c9bc9036421b291b2ea57682410400440b81d240ed00f36025f11ae10a6405300783a3cbd172f191e8d6a848905c7c692824923c1d172f19b208008bc6634821308130c04c405e7012f88d360f0745cb9191c1e5e853018002183809d28d2f4310819e80d4a0daf031ea1648299011046fde8d2f434c219e819ee0d86034229718220b80b996c84e9a316119c50912097b234321d501dcc07d60f14a4525d1dc10018cf4881623408110511bc34590d188678067b81b200db406d423030400633aa1024089a044e299d46731ec33d0085c781105c01518d48cd68f1645cb8124961acc0028c6e463e2327119911d9ca9ab2323c64aa32d8a6488cbe8e8f6323875188ae1195827fa136e6c0b0a7f02649194422b8464c48a32365d19f60cfa09b711a5820021134113c27de1a7cc63c1a7f13fd09b735eb82002235c08daf7ae54feb25d081aa1cc10e6486e1037201bc00decaa2a0d4886a5433c019e80d9006da06d39181868fae94c8ad41d501dcc07d6025f078a50d5c8678036404519bcdc15640a640a5e0298118548c3a4621230ca3e790f12bc520f8d29ac0747a3a9964d01d461d9c8edf43b8aa6ad93451859228c89cf234b13fd7b830f1647c7af1483e841ab91abe8678067b81b20228d0e060b248591457342b882541180884d114682e4902fc971c2a9d09cc0a6e030c112748b088595082981001154e865445af117310a1c056402ae8289c144c45e5422702278126c0ec703a723a7d097c3ddb4683219e00d4206da0cb03dbca04a812f80b9224cf22e8112910800c0bf02b909f6c0b20c58642bc051bd171e06c462b6a19e0102e07681e32447885e322f580f0040a40f23040062dda1020126c0ec7025f014447bb68685433e036380b922fdb0747b02fc4fb6146f89c90bc6428890254097c45a242f502f580f0005e505e78c5d1184c86cc4366a1b390cf00cf7033e033bc0d1c068403468bf180f228b8f7289040045e3217248b1a429b42b4815a85f8c40bf2291815c88948a7db02c823f39833e146f625021b110c4206788731076817e3102fc8948a7db05c790dc87a343d181f9d0b12154ec567428701590144e1053025f115cc812a456f2250315d48ae28b9722b4c52682e302e3e2b541d710c441d3a812a456e4fcf8fefa2b5c4a0a14da1dd9e91d15a449ff149a091244bf8945451b45ab814440b92453f22a02122412f6105322a8a24d80eb88b8f032a217487c2805e242ed032dd0db4867806833ddb85e330254171e44bf229190a6d0eec05e602f401f95869244a21eb6218808940b9b50f1d87c0a261452685e3219510bd40bd60637031bc0cb40cb6076381e000bca0bcf0657019601fdec52e2260879184bd8bd4d184c86cc433c01a38171e2f183dd70e8f078f01e26252419550e008e064e3930a390dc206e50647420fa28ba12700ea80511867d44c30829812f889c044e20288913f889c8c4e74310114248536c50422610f16820021138113e3ddb52869f03820022f198536856902b507c161cc41001178c8654440b81d240ed00bce02f483d190f42aeeb436221b191b1c8620033c033dc0cf806da036681b54196e8c266c1d07e503ae03bda0d943f380ebd0a6e0b5805ad0feb0bc6432a217a817ac06360637031bc0c700ec703c001794179e0cae032c03fd90b5844c203c8a14445fe28c6706132b4e10d9a8678067b833bc0d1c0684823d05c989810b972176a4ffa05fba4f83b401e850b5a3d6c609081b110d8a86c646c7219e00cf40cf7033e01a381ace0d7f036881b680dbc06a506b30367c1adc06cd03428e4c10c4096fa1e2c0f07858942c4431107e583dd01d380f290b120924865542e601738173c0b9f02e803afc1df407a403ee81fa40ffc04a1032f019840b93122e46582fba88e40f1f44bd82d78890207f9624190f803fb41444171f07fe167e4473623ea1446236c1fd90a223c6402b9104e2221c1a380d700d77024ea2c99253c1445e8041224097c051105af111b220150940e664195188708b3f02ec910e40fec85722221b04e80f84c14a02c8215e00cd20bc660862150408ac4137423011110888c8678067f0341808d484445efe213d10bf00d37434f272990cf40cfb035e035d8164ca6aa0d700b267a9d412f1a7d04014553a1ef1144e37d4208d870d50b2088660cd4c3b982cac2548553a1fe587c007f6431101ef1144e07bc608d8e93d8834858902ba015d48816442645ff830f8e5341005178e8c660e50064d117dc84f24398a10c81b8c0722073b2f118553a164115f6057e2127a42980acc419a13cd0692034a90d1c325ec13e025aa23fc26ec10053c769abc4380218c00dc206e0039090f94417c1005154e85ba21e901fe587c007f6431101ef1848a0a2703e13046c3c76ba4f4380238190dc206e5037001c840e600e7b21f2216240aea1ca04417a18c008ca2d5a154ebe035252a159a0b9c2a9d18cc057213eda2d7c0e348dc6071f01ca80e720b374e4b8313d144f0de6167e3cff02ec81fd90ae443cb20b7c3c285e32f4711b4c8678035c035dc0d900b2614d536978553a1ef174d6411b03e1216413c76c17a42b3419a83e1218b4d55c19e00d1c7bae124c08ae750f06781bd5a1b0819ac87c226dc8cef467b219e019ee0da606db818d10cd30e560cf00cf7067d834181a3e0cfa6f9d3cd27bdb368949b7233bd27fa067879bb3d7f7991046132c10654436d06589ea741951196e867148870d064343219e019f606c8036d01b59e64d0e1c799286da61c28db6836421b250cf0067a068301a09d43c33d9bcd41b846f7c14461a442a9d133e0a86051f275ec4f350d6882369f6e1fee8b5f0ff10bc7432aa1869efcce91c28de86c44362a1b191b1c8678033d033dc0cf8068e06b3835fc0da206da036f01a941acc0d9f06b701b340d0a05d972610a278237411b058fa2bec0afc10a60c9a227990c4a0701615223718116c0dcf071f02cf916cc109654e50a6e0c1cf53616bce50a0ca8868e036d01b7826e4049d60928cb783100188619dc3eba04ac1789174d076a79861e5285f0886e216cc3358553af84432ac1de4097c0b5e2197212243aeec2d73ccd0bc643c62f4010c1c2c3142e31049070ac86000e5322fbe1914297d547c1001154ebc641ca12f2d058108531052f8b22428de3d6c02f1219e00f9287d25d0f212750bb40d060321033381a3c8d1f42352b1010cf40cf7045301b4819ec062e4280822fc0c42040c47bba1060133e0a8616e3aaf7085e01c02097c0b5e216c01de485de860e17e3102ac3c641b85b534f40085d61e323dc4afbf54e3040142492a6483ccc2fc64f28a1cc10e6486e1037201bc00dec1ee20ff5afa082c22b089e690bd8942cc172216ac16b8171d0b560b8c2992600f21838183c06100f83a1b210d9286ca433c019e819ee0d16036101b000db20d1f06dbc04082c102d7a14dc120024ec1005154e8bc745f72305c09e484f14513810904d742f1d15f6057e05f730ac822421cc208028bc7457382b9885142f1d17dc89ae56f30719438e21b841b9c06e003980381dbe4410050e008e074370837380dc0071c0417a15f858fc1860097c41c8611aa1718827e2ca485230ce716ad04e1027119348311030f80c410a16178e8700470321b840dca0730073d82fb90c80c80e154e865545c783b380f0cc0bf0513909c0848a0f0e4f1da1c011c0c9c72437081b941cfc0e7b08578c80d33c9095e154e8bc64e532301817fe0ba602f00166484c20f0e4f1db095d157c0566033b29a4945d2e8600cf00d0602342118431d8849d54eeaf71c68f46af13c76857483350b3f0f122f3fd18ce719a38be719a08028bc761240279909e484d1086010a68380272810dc305ce178c8654461f0188022c8063446d3219e00d9006da036f0a2e90bd88cb7460701531f2f5078983fc41ff02e90100108028aa7432a2195570b886c4433c033bc1af60d7f036d016c4196ea9920336896f88400413f07872df2c817e0a260f771082c081884180417a26fc09e48700470321b840dca0e7e073d8199918fcc80e080284260417a15d47bde857805bf216f909020c870ebd078883113a389e5a3d6c82002235c08d841d542e4907a40bc485d220f5019510bb40cb7436d219e01a2c048c452f814c40ee2b6961dbf41ca154f0aa74363233dc0d18048c452f814c60e6cf7a474d4409e02f122e980ba441d420ea8127526e48967033c01664a87501fa0dfc2a9d09123cc85f00a14c414be05c9076fa1dc56d2c8a270311076d8200306c908d8046e077b301f80b9241be45c78bf187674bf181d9c8572205f816414fb6057803be251bd0bb206c44f3f8b7ea0a00f40082aabcfd20aba17188354886e8147416e20b78bf180f1a8786608d815c80b20c19f43802a8220cd42f1d13cc84f2426881830d29c1c011c0c86e1037281cc01cf6929608028aff057f04298326889e6431281c010e0286e106e301b800e3a0dcf071f01cd4105e859405ff222d80b3c8b67084b040145e3a10d0182c1606178ec173437081bc00e003d14430604f2837001cc079ea9025268f3a6b31ef040048ad0f4714fb48da646d3a1b590cf0067a067d834d80d900d3f03431056508a8083602342231808c404f453ab13f34b36198c9f47ae91de8e505307d1e85c6209f82a9d0f0c8a27203f1046e09049f6910dd050e0e32871c4370837380dc0073007039efd94c90bf18817f04828246844a5f8d04612fc527db438ca91a9d2fc2318826e06218219045605d3811a14a1a65f212cc2ada0800ba7611cf1a54433c40cd85e321b110cf00c6702fc01ae0164c6372146eba820a39054d53bb3d4a154f407e02e4c11585c7a99a83c6a9f6c3c74f19026be360b093b0719438e21b841b9c06e079ef0b8f72850aa76078a15900aca055d05130289c820c8b8f742919756009a19e018ae068e0c6017a185e321e351e1c8572207a09f6c7bde878e42bc018b4118c17a142fc019e0394c8d06030085c84234438dd0dca0e7b7aab40ab03c6adf2c0ae440eb2055078e8200a2f1d0caa8c66059f817648190c0cd433c033f81a0c09560235211a108bc08c6023003c39088884180417a26fc09e49cb74380271c90dc20ce7030481ce8318c2f190d700d7705930a6a96455030c093a8462205c1030032a419510d1c867803349975838ca38dd0dc206e5073f039ec215ef5560cf006b806bb85e8532f88b26031503338168c9ca642bc02fbc36d0f7be171ee57e4fb68719471ba1b840dca0e7b7a8b0b8f74093cdb54bca19e00d902d926381068e468fa1a450cf00cf7067d836980d9406dd79930654429c014e40a740a7603ab03b981e6c079c03eb03ef80fc007e1024a832bc0b7404be05af101e080f4886e203eade406f967bba0fb28b8e15e2401ea026101dc3ecc29b8553c186080e68b8f17e3078997e3017240f12c0631eec03e7914be08fe055b21ab91abe8678067b833bc0d18135f091b0aa742b282898144e0f7e43dc301500ba20ab6429881f190c840ca755aa215c9b7ec1ab90d608678033e01b200daa3ddc54ed10bb82c102e38803c9f0743642365d0cf00cfb068301b0819f42f6256db04be1eb58df04807689277af504004553a19510ba886561ebd2235811ae046c023703a380ed20ee7077703be81dfc0781076ba29b88048afc645cb021b9618c3b397c028a5f048ba1918160e17020800bf494296815600ab20aaf1ffe224d8126e0806024a400f832a21751196ea1e00d853d8105e32fffc80048da646d3a1b510cf0067a067b81b201acc0d6e7cf90634432a219a5fe2c18787bb699731a0f04005fd0a235811ae046c02370126409340e8e03b483b9c1ddc0efa077f01e047fd00ece42210feb1796a245e7f9e84e6052f014c00ee28edf42dd0ff7c110cfeb20da88cf706b701744172c0642023c8d9a8431c1ee21ee22247910dc090702c422b7994cc2f191daebfc444370feb10da88cf706b7016210bf4fed67ca8f96a5f8c8b960f28a79980e608732437081b900de006f60f7107d145ec60edf429707719f9b0feb10bc48da6436a219e019ee3e8e46b7368b85e3219510c6898371fd221790630219527daf0bc658beafa2945e4fd8420a63f8a45e32bd8919de8cfa433c033ec1b2e05ec42bd07c685ec4843e0677a33e90cf00cfb035901ad41b4c0d977cfb3f751fc28fa3d74d429660bc50654453b01254195e3f54031a2fdb57ef68678035a9f9c85e321b200bd886040587a88606b74195153168a76024a832bc7ea80634431102f197ecc8678035a82c3d0c0836a30bd90bc64364017b10c083f55161f3f5218c08414c0bc48bc6432a2a599092a0caf061f017e80b1099730d6d0da65bcc86d4861fbf509e8f3e8f861f0187820a63e8f424a8bd89467c33be0ca885cd032a2fcdd0a72053a03aa03b98097c0511055b21ab91abe8678067b833bc0d900d6e6f1d05117e5b0bc6436221b190cf00cf70364035b8203417b231ae285e08008bc6432a2f9fd190e3eff4403012507e1e3ef245e3217487e32063443108301c0bd886c8433c012f9e3fc2f191b4c8da7436a219e00cf40cf70364035981adcf83e187c183705e32195132e8063442fd019b8196e86da433c01ad40d88058545bd012f82f1410017d5888d6046b811b41d1c0769077383bb81df40efe03c0812f9f744fbc07ddc18d2178cbe0d0ca90da6433c01b200db405ec43220cb785e3219517d9c06345383019b8180e3edc430f018840bd8909a78ff0654465ba36dd19ee06ca7c7b0bc6432a260dc196ea29e436d217e80cf006b50b110aa7432a236991b4e86d4436aa19e00cf40cf7033e01b680d4a068c0358036387c0e3e0142f1229bc19bc0cb75f3f02ad90a340b96076fa11e40c841d4a18fd812453e8a086e114c8ed79f4d8fa911b4c86d5433c019f0306e28bd22450bc6431a29c18180e3e8f4994030fc0c423d090bc50bc6432a2457132928d1f4348a19b8180e0cf7067d81b280dba4de27a00f89a178c8d7f0364041f42e042f190ca886b546b7219e019ee06c8036d01b500bd8b610196f18377cef0cd60ca93e0b0c6905ec45e3217900ae2057a0b0b06545f2ea36991b4e86d5433c019e80cf806c8036d01b781b0c0d8e065baf9847cc43e6302f1217510928a2f612f41752124e175274de3d81455701768673418d17c4204be7ca73de248a8a1b690cf006b2035abe0b919f06c893830f92d0d9086ca433c033dc0d5c0db748650400432a2f8f4196e91510338819c048868cf703608f8f908d8046e16ff3cb77c4d06da46dba1b710cf00cf7033e034581a7c06b2035a81b0819ec069d02ea2249c12ae37c31f13230fc22e43e0b427a0f7f14c5cf14479888f1703c203b3de61c195109283e18065ba1b690cf006c2025f09c182ea419510ce004be02f1236390cf806857bb7066642a33cde82f6215c5efac19b8180e8a7a178c85ec42b8818102c2c19510bc48668066f0cb78f1da78ac2c84100111ae046c02460ece9d5a1d798200220d8083227de178e865542f681981d96418182c2c1a48096a528a199c199a11dc05d6775506180b210f5f49b7368988290492876fa29fde90434590d188678067b81b200db406d479930c4651d0a92291b3e86297a1b2f190801369e0c6904004226811382344195114ec0ee67b9304014248a4f490de08de6457381b840dca06e0071b820bd0afc16466f1a1eb66f3e178a0cf436fa080290aa178f0b9603210c6adee044db9b454d9a8248c19513cd28a9603108cb782d702e39db641005178e882e02628263c0ed2079c079f01e940f540f561ecf22e580f08897b1eb0017243d041249154e8655437a039f84922253a092486f403890f45c4a742a9d097c0b5e1b44af40010dc136e43c224ff414de07955af6214c014bc07985aaaa11e46bcaf4121c3c87114370837380e4a0e57569d0b8f7aff06ca467b8347c1b6ef5ea7ab419520bb45d52228c85321bf4a365d21e84e460ca8ab3153c705e242ed3a7482ac014c81ebc07ad03da83c981ecc07b042d70f599e804b224ca3430780c2005d2114f26545e29c16b80c2407ad03da83c981eccde820b5c08876fb90aa7433b01920653415d8e4bce9a84e0c85e246d321768baacf510653c1001178c8569056b02e3c16bcf50a3d3219527a7e848904bdbd48851382899e91ce69508820c6770ad3203463f3a508220af229644a7a00176cf4a61e2c8b9760910aa742c1018481ebc8a6e025f0f4d07a5e05117a5705c602e403c595f8cab3a3aef086e1beca1ad56f7235ba735a2fc61e2d08fa16fd06ae4358a19e019f60d8f532b0aa742b201575cf44132428c41524f34c2e3853349c1a187e063443108315c0c548a7a120e14aa0a600a5e67c70401424824d1d086806e242c0a371838c4425c31a416c85b7c3edd79fe1f72178c865442f628a7962ec1b22154e85340543897ac248c2e3de6441655b2ec2be9e78c33bd19ec8cfa433c033dc19f6eb020e600e070200a2f1d09e4aeee13cd0aa75b06abba9158e055c055f81c650e348e374370837180dca0730073f01d101d0e0e7b1e6f21779e6bcf36432ac33fc1a0cea0e6c2a28af52f30666463f352a85e3a323c0cea8c9f462f19e58677a33d919f48678067b833ec1b4c0db706cb8e9bc31a4f2f974d4062070b92ef41d6f3c510f0d3cbc474b0f2f878a21d22797a848978cb3c5179013c631e3e8f15917de3c657965298b5c32af14899806d4836227c2dca6c1e281e3e079203c801e357900bcaa4437368c8553a29b8793aba5d1d23817890c689a4442d0818780cf01ce20683199d83c72f249758489261d470eaf4174e09561d43a11a9744abd8a154e865543c62186016be29921d27a1c650e349b684370837180cb8062602a3031f81cfc0e8766b73b9c0f0b0da61e2f86549e328f07836221b150d8c8d8e433c019e819ee067c03470359c1afe06d1036d01b780d4a0d6606cf835b80d9a0685036a8df6d5018e4c2758489265e270bc642448f145179cf15a0c68bc5c0334a48a832a219580ce023970bc5049d4230ba838c1b88e5c491485da0bc50b9764d13c495e25368c8200a1b801c2c082f44df850d9de329929e190f05928d63b711e218ee703a6c100109cc3ac24493012a412ac0ba704ab8ea38757a0468423522138778c0eb7430c0eead53ec100509248aa7420a8105811bc08df04a30251c1dfe0f0603b7229bc7834091f437821b840e603c1c03b62edb048e61dea154e8a2774db086e1b450a5644e92a862092486555df98ef150b9c0b9f03fb251ac76e204005d61224980952095605d38255c751c3abd0234211a975c0084e1de301fc90ae40aa7575e8efd90acc3bab07cba11e5489ceea908f23bab1f2f0aa743ce81f601f7e0fc603dcaedc414de3be21dce07ae9d612249812ac0ba71d470eaf475c011a2154e8a2702002eb09124c04a904ab02e9c12ae3a8e1d5e811a108d4884e1de301f6977560f8e423c8267c74588e1e470fa1b841b8c073003808420c4f34e1957b141005178ebba8456b815b828d63b7102002174475848926025482558174e09571d470eaf408d0846a44270eeac0f90847902db2eea948d41ca65334ecfa0922b1fd0b6d04014553a2f1d76d684c5026301e890f2abb7105378ee441e4eb2e149b7233bd19ec8678067b81b101b4c0db7031a2b3b5d6142a9d144e09de438021c051c0c86e106e301b940de806f806f307b880922847202002124965b0047904a721e617584895f04ab02e9c12ae3a8e1d5e811a108d4a99a04273b3e84370eb0912ac3abd08d5066939c538656f9f040045e3217447584892604a7812a412ac0ba704ab8ea38757a046a4234221b8109c045e1d70051ac765cbb3e46d32369d0daaba470cb5a19e00cf4067c1d43a33bc0d2a0d46145d21a941b5e06b002a601031156c88360297013750a2a05e43a970bc6432a218d157ac14a2465ba92290cf00db745fb017e40d480cf7051ba14711a8eea0a75b4a99a764d0bc7432aa30d8186e061c02f83aa9820022f1d0ca88655431a218740c502bd60a51232dd4914867806db236dd17de06c4033d033dc0bc48d4f067b0351c0b4237c4020621450750e841802830141475d2baa71d568ec0c636c1eb275f0847c0292a321c753086e1038c8c6d80f948f9657d727db9d79a1b840de007191d4e091f8200a2f1d0dc006e903980ea61105e8bee460b8305821b42a9d1fcc0f7743fa01ec10f928a270fad07b88fa2c4db919f4ba25067d8ea1d1b2e67e60ca8bacc031a2af5829448cb7433c036d90d5006ae033d029980d5a37ba156d06d4436aae91c32d68cf7033e0ea1d0d5206b002a629db832a219a5d0f436981b6e0d9729df0d064342a1a190cf0067c067d81b681b1c06d6636f0700470321b840dca06e0037a0379992f430dc0c3805f0033003fb946461fea178e8655431c831d818ee07b643df2bbcc0f9c85b55b1f2ab497d7011e40f94a7db1f2d040145e3a1b800e6007360417a2fb92106058004e3060d8340a1a090cf0067a0362036981b6cc6de08008468423522138463ce9e8200414b828ac100174f8040c4473a12a0a33410010804e9e208d0b7c208d30400420621068106e11aa178c86344a778d920536018ba178ca5c00ca906f05be32fd9846319e385e3219510d888d8e433c019f00d9006da036a8970031a4d92031a438dd279ee9520d888d8e433c019f00d9006da036a94ef85c7298b83072c7d94eb8491914e1146867b01b29d1cc1900db441005178e859242c8a15d40ae80afb02bf10a2836aa44a0cc4c10050e328e37437081b940dc00de602482124510ce437219de06c808a33a2685e321b110cf006c8145d23018acf41719b464195132ea9974033c0e434cab412490caa8a77029e81ee5516c3e3a2722da260ca88cef467b219e019ee0da606dbb9ae9d0c817510bc48d86433d06c5919f1372854b8153031d8233e29453a0443f481ff80f8498371caaa19511a3e8691467b833ec19ec06dd09af832dd0c58e15a178c86545cf4217a80bca0bcf06570c5d173e4868e468fa19e019ee0d06067b04d7c44a837b65e67394d1cf6219e00d980c26422139ea867784d7c59122f135e6739ab73cd299a22e539e00c7ba1ee8306e39555ce906549cee845680c42e55608008bc6432a210140bcc05e803e02e6b50b0406211ce621a390d228678067d836980dbae6ba736a05e242e881760737685311c20834181a4e0d3e03610b4e1099c062202ea225586102a73a70aeb99b433c021b81a0c39a1733306544362236390cf0067c036d01b54721a32de1f8e8442706d0bc65cafa17980bd039a542212ba19ccea1b1919ee06cd184d09f602a0811a108c21276184cb8410d992ccf178d849d8200a2f1d0ca88d06068b0349c1a7c06a4035702ad90968067202a48127531d80cb743e82253c0952095603f2a36dd09188468467b811f008bc05020463015c81a8e2e0f54e723f390a2a06e1030e81320099c85ba05af81bb00e00071e039481cd00a3484f1459f218f009c4045c45ff0211817dc85b847332d9b02d94e5590d1c8d1f433c033dc1a0c06c2067b04d7d64dce5380ca8b94d02f121768196e973b44b3b9339ca1a1b110d8c8d8e433c033dc0cf80cef034601a1426bee062174edf420ca8b7e049afa33bd19ec8678067b81ab80d880d1f06db8178972640cb742ee8bc4c24ec1951174e940a08008bc6440b81308130e04c4074b01ea40808080e05e7017a471aa391c4288830996fb6844204932bc882a60a0f9c398e4217216389542ac0110808d4b91242c4222bc2b8c14440884046a51cba16602c4428780c5818d20c40044202b88588832a23cfd712286281c6d032dd199c062103ca2bbc871f28531052f83cbd6dbe1e6671ee06200f4304014553a195170168511043701874199e066a028c83cbd150c099f04f321c010e0286e106e301b800e080e0f0280227ed114c08b6027b211a1105e845e5a4b065443370315c0af8381a6fb7065443070e1cc71560cb75c482e1450b0438cb022138568200a2a9d0c50062c03cb2bbc83ca287304398a1b841b8c0dd60380038381c2e389542988297c0c440f2f43cca18740f288a8604cf82a78137c050044ef214350840085e112d0654432b018840f2886201c48ae145154eb894030e8e2550a620f2f4f28a2a18133e07304370838380a0088a60221046a8221380b850f018b90af28d3e0a2218d20ca88cb75c350e1453ca287314399237180dc80e1703828e2080c68855619cd0aa74314018b00f2c8511022108e5d5398ac4044f70297c08bc04f503cca2a7828642a9d0ca8850e05130289c0c68879643ca21884c94419510cac066e031a2287c6234195119de8cf6433c033dc0d880db702f1219a5776496f82f141001178c856802b485858c1ba8bd9c06a15600a6438351c2405e2830c0f3f96cc219491cee86e1037001c480e602fc814ad0bc65c1f21608708085e602f40b4e10cf0a65659122f13641538361c1c03cfc591205da16c1b20a95ea0a66831a4ae847e3c2f190d8886c646c7219e019ee067c0347035fc0d900d6e036681a140daa063442fc0e0890bd037d9184d0bc65c0f217a457a8309a178c85ec430081809c09c23e8176c17060800a2541620211a957e2127644a82c40424ea12c012ce17060bb4a776700437e04200210100a222f221789812750d1cb7b4433c29b8820022f1917ae04050407814445e4437f3436221b191b1c8678067b819f05a664012532ab20a433c03458a5341001178c84c204c303c990a2013a26fbea9e35befa1b210d948678067b834581a3eaa660a22de8609cc051008a33689828837c9824ea1445789c1001178c856802b48586854f0ace837b268110dc8073221072c89093b235a6f951e2d49b70259d17c41724f54416b80c24da2a09e4afc813cd06e103981e5197b12254978a14a6820c8458820022f190812044d0227017b14a1c11a20a0c153a0cf00cf703632995868301b115c441a390cf00cff068301b1008d485e2422c21748caf41b210d948678067b834180d5c0d1f162022ad912cc1276599ebcb60b90ace20ba40ba6114f2177424ec2d79bca44e45816c19e019ee0cef0364035b9b52412f83c52b689519486ae8841a4280f774bd89b5241005178eb6cc1b7e01f650b5c375a44d78138409c409be07bf228786ecc376703c4a25ec6dbc87004380a38190dc20dc6037281b800e600e1f073d820bd17dc8bef04d38dac90cf006ae0f14a14c46ebe1f1a3dc4dd8a08028bc7473f264083a0442bc172c10f16d5b10af032081941149e08f60a430aa745e3a195509e487004380a1c091c0c86e106e301b900dca06e0038681c480e600e7e070f83a1c0e2c0de6073d8dca0097c05111b9ca42bc6dce864803250199917dcb5d46dd707c65b9a81e25172cbd8e0b9004420298878a50d5c8d5f4358219e019ee067c067781a300d0abc92154e897702b3015780ac21ee203c4a14440b9004421b8b01f190a2c05310295278a508f813311abf0bc7432aadc21133e37064324019280ccc8bee5aea018902204852245b3066c83dc2dc140c84b762178e86554324019280ccc8bee5aea0babc0c443eda6d9a078944bd82d786dbc8700470321b840dca0e7e073d842bc0b9211020653a71c918fcced20a8809a6051fa149856742a9d0caaadd8463f819990aa00ace428e8a5682e4b69684f3275e409e4b6ac07bf226bc09c204e203e322878214c05310f14a1ee10d5c8678061fb6b28f7136c28200a2f1d0de886f6437081b900e000dc703990bb5c4f342f1d6d5c86e046e3a1b990dc206e406e701c001cee07400733813c909c40bee45cb910285e321b202176108e0bd90b97104baf6385e3a279909e492e144d301388850c39f86768b72252d410020d90907c433c02bd80d6a2c3e154e8bc645130289c1efc87b8462b030fc2f64c9743ddc12e1576a01c0138e486e10324019286ba8c80e20a6a5fe16f42c3e09cc06545970a17186ce4849c029c01d580ee80f3603ce03eb80fba0fbe03f0832bc0cb232c65920a14b40a6007c658db02e383ecccc8c20a635e01b08a297850b2d9720dca393e21a41c42178e8c660378a37993a94a09746e301b940c94072a073788c8917f41866226ad83e4fb4363b024ea1a391a3c8d1f4348a19e00cf40cf7067d833fc1a0c0d2e06d301a080d9406dd031a253bdb2342f1926f419520800ac404235211610804041c0463a14142754395d1b9c1c46171c1f6a0ca8b6364683a19e81b0c9c5e5880846a445f01184080086545422a19a40d849974033c018d119de3625420e040c98db0d0c43e2c19510cd205d44cbaa36190cf0067a034a81b681a0e0d2f065bab10109d48629045f04de82310b1011a0c909a2a35233c6bf506290c690b3f3c490c570c692ee95dd50ebe42312c40823d05208200a406424942e3c767c2e3c3c5419516b56119744eba19e0132c0da611e0818d10c4406216bdd35e9432a2d6ac232e89d7433c026581b4c23c1031a21888306e229e4338a1e292b525de82648d6ac4ebc91e04bbe248308d50b8f0f090aa742b087b89147ca8020de9092604a78cd250a5a05550299014c014bcd73a154e855e02b08a005456c2f1d0caa8730073f02fb9190c199a4fb4d692154e8bc746330cfe108f231da064b01928687a35b8437081bc01c3c0e6e073b8cea1123c856202940329d6864148609248bc7437a01cc0129c8bee4483824790de2a09746e302fe80e548c8a1a5c8698433c033dc0d9006da036a115199f18d66c6aaa358103c423e7c0faa0fa70753b39d8200a1249154e8415020b0237808e00946077f83c18081c041103b821db9150c06420290238791c3e86e106e30375c0de2073c0e652c80c44bc12490caa8bbf1aaa8d58914ee053c029e81f601f8c0cbe03c523e3908f206420290238790e208711437081b901b9c07120392839781cae31f602d902dbd16dcb3bb175f0401424922f1d6aa88ad703ad01f211e2e8642023c8ce550e52b1980e5531a60f090aa75a6e81e480f20074803c323c3d0c840a861a94a32580c90064a05c701e3168f486e1039481cb40e680e861a9e21b900e80d4ba178e865545df839380e6405b205f7240d409aa05740e4baaa3417fc8cd7175f065543332d4a8174c1e360c4ccd6e080284924553a2f1d66a8334e1a84a15980ac80651473ba1cf10dc20dc6037001bd00e600e1f04a7212d869ca2dde4291223d8174c082f43c6a271c09c804f605f7218944fdccd29080284924553ac97466b08e77439e239e91cf686e106e301b900dca06f40398039f81c3e0716071b82539206a10af054f82b390a240f0e504481e3969ca0522447b02e98105e878d42bf2eea8200a2f1d09aa04d405f7220bd121e04e45bbd0aa745e3a195569908639031d031dc0ecc05ee02f881f390f7cb1fb0543011e40a40b3fd470fa1b841b8c06f167df34c45a6281909a18c19083a94100509248aa745e3ad1b908a00452076301d491d3c847905430d2503a94334e1a4b239dd0e7886e106e301c940e600736070f81ca80a448520426a82fb9692a8c271a4c87d240922891e42d90293816de857202c501d750c1aa6cc21f90aa742b2018744ff4cd60171c3ade154e8bc7464b019200c940b8e075bad1e90dc206f0070f01ca41cee33a84291214810acc04d502940329d17dc891f4733216340dca29cf16df0bc7432aa1cc01cfc320345f7240d40ccc873c426a818900ae8660a68608aa7432aa32580c943431423c8d1390cba0f7a454302e381fccb45a4f7121bd165ae86e102940387829042efc6772b3a84378a1b841b8c0725039501cb80b640b6e58fb8b6f824922a9d178eb2681a1e8ce61150c33a8437081bd00e60094e45f72241c09aa091e4f1605228553a2f1d18cc05610f7121bd14a7e86e1070f039b80a448bfb0c3307cc67490aa75a1203dbd0f981d4a18fd8cfbd673e06e119c7a39dc0aca194609248aa745e3a195567f08c36030e017b40be00f7a58fd811e4150c33fd437081bd067de894e4378a379d153e090706e3037385bbc8e1f039f026bc0a4486514264013500aca04ea59d6834b91f0c867805d3992f863301bc01cdc0e7719dca32a8553ac9a063f61d4a19f7a1b841cee065142b2b37a8200a1249154e86e0037a01c485ec6894e454f8241c0a58a327675d0401424922a9d178e865542e702e7c0ec2077e03d303f581ff40ffe078fa3e5d1f4c87bc432102a1808f20b6e4394a1ca91cae86e106e3037380dc00712039801cf00e220522426a8135017dc882f43250121409c8ca86171c05720fb50492448f21245120e101824630bc7432aa1cc01cfc0bee464b86668218082f8200a1b801c2c082f44e38a16837803878123c85280a41339059cfa7b890deca32f4a7f24ff4fa8b39783e881f1508f231da05c707d285c70f779260071c118e41005178e856e03e4211e45b7c2e383e4c1249154e9d4a18fd8cde91cee8e7a437081b900de8070d0389039f80e2c094e485782a7c120e0ace452ba2a1828b41249154e86524328abc40157c05620857a2539516a0740448381b90123c8a574387011e428b42f1d0e680e7707430cd610c90064a19ada1d010dc8073205f7240d409aa2ffa0caa90af0cc506668328a1949215ea95a206b0704438321b840dca0e7703a09d4487072383d0dc20dc644910b8e0f193338467b81a280d2c0698035f01b040d9409d744eb22f1917ec05ec460701368136e05e044790d5f036a036dc0c68b2e51998a19e199242f190ca88d2e11e08275d17ec3326432b019c40ce02216477917ea0ca906702fd52ce90ca9040045e32130409840986026203a580ed40f3703cf03d1c0f480f4e03d481010179c04ea4697234bd0d308678033d033dc0db40d0f0352836181b3e0daf06af81b500c68b30105c78f078553a122414de32ee04738cbd90a600a5e0797a1e6564d0cbb60ca8866902ea232dd0c7a06220338828d8fa84cbb0171c3cfe65ce8530052f03cbd64d01e6665ca0ba75a4d0654431081504268632de08008bc6596821308130c0f3607a3813a9637cca7e116e92420de886f6437081b900de00dc70918891f8553ac81c6592852d05378414c658cc8aa655632c145cb3234832a232bc0cb2078942993241995fa3f5995bc10056578882e656f32b9195421f6195bc2f1d0bea32b442e601f759124cac50fc20ffb644932ae43ce01e959124ca950a7007de64490774077d8a5659154ca951f5c07ea6449323442448414c6506c8920ca28abe0a590654469721a610cf00cf703632c1d8200a12490c84047902dca1ca50e548e564370837180dc806f406eb81bc40df21ee204a721245123c913342100217c44bc10010ca88539053b01d581f7c092f06578196464828530052f01f191f3cb26803ecac9a51b4c86d4433c033dc19de06c806b7045d0210a103264b618d264ba1231153fa40d50e608732437081b900de006f60f712f63837327a6d523411e463b407d95929a19e00d6a296b48ba107c820022f190d100d7b06bf81b200b62296b435b235bd0cf40cfb034a036180d3405d44311030f98f2c2f193c5286ae46afa1ac10cf00cf7033e01b2043d60698036a88ef82f64414c644887894299078a50d5c8d5f433c033dc19dec0b6266a05e2432a260dc5da2b17626e50654590f214c8266a05e24c1bb17885e32a6680c68b20a436221b19266a8678067b829781af60d7f036401b680d3031df18fa216c40bd88bb652d1065442f1219a4caf42498092a049618df31d98398039f8206a42f20b72b0970ed787298378a371839542a9d0acc1ee24ca5065182b90baf864b0243852bc1001178c86c44362a46200cf0067a0344035ec1afe06c8036d01a500b6231df02f624105180e06040201012082e042f190ca885e4030f0c6a465bc7b818da49f6808008bc654cd0af350c6886c44362a36390cf0067a033e033bc0d2a06c8034a01a1408d4ac40445384105081885e405fb022fd4d441b200db453be1a5c8698433c033dc0db406c6036a0b3b431a47b8008f22a7f481aa1cc10e6486e1037201bc00dec1ee20923090e10b01f49832a2a6685db0c6520802849245e3a1314131e0e9703ce81e690f308642023c814851c3c8e1f4370837180de806f160d9040045e32a6680bb4063442f1218b017ec06c44363219e019ee069506bd81a600b6204ea508fa215c26f42f190d8c8cf706b7293b85e329bf00bd88634486b06c8945eabb450cf0067020b10bc6432a217a817ac0635031b031b818de0638032d032d80eca078003c101ea80fc40fde03ff03ffc0bca0bcf0657019605fe2b080586f0c5350b8c315458a982e5860281e4662a48532629d314f05cb0c4183c8cc114172c1e4661d0314942968c420f1d4c4350a640530052f01e450f9a87d45898812750d1c8d1e468fa19e00cf40cf7068301b101b3c0da60369033d80c68b0e1179d85e284a78c3ac09248aa742dd0c3840bc485d104ab02e980bb005d9023523fbd1fec8d074342211e40c84067a067b8c25c431c0d6606b703f9d3dc4094e42c42241c153e0571448f210600de086e1481330f0081da255c61cc09563ec10b8f180a01001093a868e468fabffc0cf00cf710a4a34581a5c06aa0357033d80c4409d744eb22ad93cd605424206228bc10ae245a0d1c8d1f433c033dc19ecc3821b1ca06417b5a3979832ac38d7f9415504532230b0c690aa74537885bd86c434181a5c8f0e10dc30cb42e30bfc9154e8a6f0fcda1249206a8730439921b840dc806f0037b07b88092084915249231c98238c2546156079149c8a221c19de8cf647f3a19e019ee06a4068f812750ba20957025482e980a340fef481aa17240f9a85720398239990b740642037081b940e520e4f569d0b9602e884db919de8cf6433c033dc0d480d1f024ea255c09520ba61031014681fde87cd43210c25c110c3f9e206a857246f10aaf04e704db919de8cf6433c033dc1a0c0d3e06cf036981a3e069c031a2127512ac0ba60623227dd09e88a0708d130051834a14b40a640530052f01e450f9a87d4583a221b8172cbfea60ca0b96104b8bccd0924894f129f811e43dc4094e4483891e982301e456094305f45db017891b1c932f033e07ef51cbc78e8172c3057433c01b100bc4aff64fb1a1df867781a38093ab00a467b81a601adc09d744eb2c12c1fcea4c05fed235e0801086e05cb0bfd1267c8ca4ca9cbc61811c10015e2c3025433c033bc0da2302d467b8355c1abe06c6036a02ad90bc4863442ee012c80c5c848d4346a19f00d3209d7500889d6820021a300d30048e4246a275d13ac841e3e2f0d16036212e682208c0502076868e57ff819e01a2c0d2e035501ab84292848e44eba2ad90c447c620800b00a467b833d80d18069802472123513ac88e63e2f0d5f036a018d112ae230b156d05c6180122e3cf1d4bfcc5fe4aff44147068e433c034b813aea2ab13ad0532029801e4554fe1f360f22a14d529f9ee290b782e3c3c8c2a9d0f6aaf5303c8a14d85fbe9d7743702371d0dcc86e10372037381cee0740073387944172c93ae5fb485c617eda1860fcdca9c5267cbf0d7e341bc1213a0bc74378237991bce9e33437081b941b9c0e7e070301cf8215e09e642792a00c6534100521982f1e5f880b96499f0b9654e32f9c57d90bef13dc486f6437201cc8f28c79450e6087324733a1b840dc80dce037801bd80dccbe160c300fe757b126550677c10050924908342e501cc10e648e67437081b901b9c06f0037b01b983dc4094e424821245120c4372154e86180f28a3f9d0e60873143992399d0dc20dc60372037380de00df7037b01b983dc42f6d42ae828981f0eaf8017b102e5853e62f6310a6abd903e6c100509248cef467b219e019ee06c406d30347c0bc48634481da17600c5a094f07fb2253941940b9621bb2f6a45cb29f3822b13cb83e6abd845ec40b9610a6abd8c0a5c1f52444a10064e14100219de8cf6433c033dc0d480d1f081da255c09520a3745cb0132009228478205d048905c78bd2d5e302f13024ea347d19eeb6125e302f325789812750d1c8d1e468fa19e00cf40cf70683036781b4c06d2067b018d10bb2062e4200211a958809f10045f847246234adc424ec17890d88867803470bc4c81dcbc88093a868e468fa19e019ee0d06068b033d808d4ac9a58812f1b02f128a6d1b1c84b0033e01a15620412c812ceb236085015f2176c08fa423f04b40258a29b885a840084a7aec7934804f283190b568553a2f1d0caa8c66037a21bd50dec8dee4370837180dc80dce0737039dc1c4c070e03a1042bc0ca2864202fe031f80a2c06194333218200aa0295a0c301db20c301d360ae41fe2154e8a6e1e4d0aa745370f678268813408654176865bc78903d0c2d7d6604bb9032ac2f1d0caa8639031d0652838ca38dd0dc206e5073f039ec215e0ca64653a323cca24190851fc19e06bdc19b831a413c909c404e131f90e7754da0e7b821a882f832a232dd0db48db7433c033dc0d94114611e088c4914f419515a7e852d02aa814c814be05311755219600cacbaee0fe486181ecf040045e322e3c53a805da02f12b5f50984098705e70a738174c8e5e188e662a178e8be702fa03b196c7cba9d098207aa5b07049256cda16080b90044216ce816e85cbc860e16db8b60d0c6a076503c103f780ffc0fff03daa79455ce807304398a1cc91ccc86e106e301b900dca0729074301d140dec0740072782539215e05b20553ab6dc5b0687d442e882558153e046a573881a110b6a8cf7056f035b82c44b6dc5b0686420f9b0aa745e3219550c9c0c9e16db8b5f45b0685e242f281f350ba20ba602ec09d000c688628030e819d56fac100109248aa745e3219555b6e2d7d16c1a17890c6a076503c103f780ffc0fff05e781ed50f9a87d442e88255809520ba602ec0b6950c84046a47f7a34191a0e8684433c019e819ee0cef034a834d80d420d3f0346035b8122e847c023f02dec081884dd02c322c3d08300ade041f8b7501ef6a9ce430e8319c09e88509422f0b82d0ac8056502ae815805c1e86e1073b83a180ca0866c0324019991cfe874246e3037381bee0dee5c190492437a037d812ec253a178eade816f9a19200c9a2e00437081cc017dc89a60cc1adc78553a2f1d0caa870007430b71d134c0bee439921b900e80066642a2066c85e3ab7605b8e89a605f721cc10e6486e10372039dc0e80b722154e864a02710b7790dc20e77032822af80ac40566586504924553a1bd00e24094e454f852c8380238190dc206e55b950aa745138267c5b8e870047032b6fd0dc206e50325039f81cf610af0ca1040144efa279909c2082f444b21b810dc2375a178e87004380a1b841b8c0730039a8aa345f741001178c865443d401010179c232b15e6aaf500d8886c542c4219e00cf406da06b3032dd0c4015c6178c865456c1a31b818de078203ff032b95bc43cdc0fc4b63a5b2c8f3703f12d83851fa75d032942f195aec8bcf02f4ad838a8d07929114e11aa1dfea9ca0ca8895605d385289196e867806dba341819ee046a467b135f832a22e3c5afa2bcd45d38b4609afc1b111b1c8678033e033bc0d0a135f44a905ba05c78b57c5ae297e10d8906544a378af35174e086f0245032dd1b6c8db7433d033dc0d6806c0036c81af80af8064602d885c085e32195117ac06350637031bc0eca078207ef01ff81ffe0fe743daa1f350c302d410a3781744174c0ff64321017241fdeaa4605af815c83ddc12e455aa0b02438cc1b115a1cad3608008bc6569121308130e07a805e72d36836603699693c2e3c53a829ce5a61068c034288fd0247419515a4886c44362a19e00cf40d9f0a51219596934309831a42e98623426fcce0c1789174c8d2e0ca8acf716880b45c171e2ccf42f124d7d174e05da099e0cf685e3219510bca0bcf032c0b4310882b3aa0d88acdf433c033bc9afcb3e4184c2d0809afacea8677a19e50cf0067a068301ab81b4c06d2031a251bc0c5c895604ab811a10a0c2ada0b900442599f06cc4366a1b390cf00cf7033e033bc0d08068d09aface7832a21789174e4cea171eb33e12ae13432945046a5672012a048b4100108d4ac404453810a4206410010d8886c646c7219e019ee067c067781a300d0a046a56202229c0950040c421489168a53225580d18846a467b86848200245190d908678068302d785880846a42270255965ec15c82c743b390a6488de0800aca2436221b191b1c8678067b819f019de068e036401a300d0a049d48a302d785880846a4258022f80818883716520930059461e163d507bba171e245e59102c92024ea1a390cf00d06036102d794b8c1001091a848e4214a808832a2259c0bba173b2fd51ea80f77048c40f0a8b5e59132c404246a4cc0342417e0e5342ed8e50c45190d9086ca46cba19e019ee0cfb06830347c19f40b5e558d0401424922a9d097c2c31430903f9c1d6c07d907e383f980f4007f103ed03cfc0ef21146436421b250d948d97433c019e819ee0cfb067f834181a2c06c406930347c19f42c3f03c6229bc588a8530052f01f250fa4aa46104b82d78234a25700235294fc08f21ee2048f2217c120e082f44a721060129e116216bc11a512b803ddd4ad41fc216bc11a60a642c3a15832b0d9096045ea587085e0294d1ca142f094a6958322ed832c284b122f528b50a592b2f45af0afb81fce0eb603ec83f1c0fe20f3f03bc82e3c5848892657a30654560da34190d0a8678033e036380bc4866926e5046942352b0590d889fec582105e244b3840e10d1c867803612845820021b110d8c8678067b81a380d18afca5410329e19de068e06b3835ec1afe299542d881b191b1c8cf7033e01a300d0a046942352a5c02cd8103845db012c0117c057c16fd10384258022f85010245e080085c815f3a10200812044d0763ab2082002ae1c20a62bdd42050205811ae046c048baa6f4f83cae855ea439dd0e7886e106e301c101c1e9ab218ae062c118f2bc8449301254579a8d8e433e01a1512a417890bb40956023525f846834195157848f36065787c1d56e01b220800abb0436221b150d8c8d8e433c019e819ee067c03470343c0d180685024ea11a508d48bb6571b040042f122ed80bb4049d4347219e019fe0d0602352ace132bc98ec02020188422c41001178c856802b482f5c0fac04050407816190d6a8d6e433c033dc0d0806c60234a11a90bc4896704ab1004825808a6d122e8531041b8474940605e28553a2f190ca885ea05eb031b818de065a03c001f881ffe0cae03daa29b95bc413884efc16e8569a05e245db0174456d8103b4347219e01a0c06c20f8805d482548255808d48684467b81a301adc14a6448ba14c416f607cd42c32190815bc2b540653a42bd1cfc8740437081b900e520e4e569d0e77439e21b841b8c07250395016c82dac1b110d8c8d8e433c033dc0cf80cef0347035fc0d1806850234a11a95320103b447d0259c5bfc2ad919ac1752154e8a6e3ccd06544f83a1b2953c68cf7068f836dc176c05da293f2b2803d821ed41ecc0f2607af016b958442a9d564287aa03f103ffc0f22853656290b5e563f250f3e0f2b1a078f03c1c1e2c2b080f190aa7429b0ac4d09820f3707a707aa0ebbc414c561e8f3e158407a08ebbaac2c1fcc07da3d512b0847d783f5cf5447c1d52f41b220c220c1f030903f9c1d6c0f3f03bca4fe85e3a19550bea05f6031a818e40c740c7703b201e041e0c07a903f081fb81ff62a9a156222d780a2204be156981fd10c241f0743db21b210d948d974329219e019ee0cfb073ba34181a2c0d1f067d01b840dc01d7703c92172053c6aad22ee32ad05579046a54c8234388a321b210d948d97433c033dc19f60d06068f833e8234a257034a904be05af0aac40f248511155b2aaed0a642aba0f6d2ab955551eee83db24efc171ea0160fe885c853170aa745430267c51fc1444555caaaa246307f4555381ed93aee86e04370839dc32942a9d5536853003e7219490e788dc6070f89f680f7c8a86023c852092efa74a8296aa968246a529809641276154e8a6f053381e490faa897b05af02e3c11fca2d20c8204d503128bfe8f7129f3832aa19940ec40ec6550306554332019940ec40efe12990fee8553aa9845e3c100509248aa74228011480e9a8752474f2289c133e0a86392904be54290aa745e3a15980ac81ee2437a21bd90dc206e40380039dc0e6409e64279232995006329e54ac85660f7121bd10dec8dee437081b901b9c0e77039929e69500042bc53da29f705e3a1bc01cee29f34653a1bd91bdc8641063f81b901b9c0732407d0dc74879a9ed83f223f7c1ebe844a0200a1249178e8ad702b601d680ef007d803f223f580fd8041202f903d7d0f90a9ae02c821c651c6e871c437081b941b9c06f406ff039f81bcc0e7b070387b88215e04904248a329d08ec051e04a72241c89dc1fc908943d9e0ed8844a0ef507b6422507f485e3a19550c340c36061b818700cca05ed02f8019801fdcaa060f6906e1073f10af87f32527516be07fa4be5a1178c55c39f90e808742437081b901b9c06f006e3837b94f9c1b840de8073014f281005092484904248a23bc08ec4d82178e86e0437321b841b9c0e7707338a43c653c379d1b9ca4460d9086ca433c033dc0d880d1f32ab0bc6430017d885330ab682fc0bc683ee29f6c7dbc11e011dc507e539c12761a7c8d3f433c019e80d8aa6561c9e16ca0a82045613ef28b4447d012750a8229bf4362a1b190cf40cf7069f81a3013ee84a8091d05e242ed14a28ca186c882a08115808d4914813ef0d160362052980c42a2ee0dc206e5037003818970c301c0c081702172e3c5e172e1e16172e3a3e172e3b3a0c540af70b4504004f16a4db8519a8cba154e8655438021c090dc206e4073f01c58215e822e39763dfe1b4c86d5433c019f01b1c05e242ed02ed8a5142e580b921e32080088a70254010310852245e52cc05e2436221b191b1c8678067b819f00d900d6e036a8a5ac31a4a5dc0bc485da05db052890cf00d06036129718362a36390cf4067c06c301a14508a11aa080088a702540103108fc245e22e641b2210a2098161f0604060385be85e3219510bb40bb61195865ac161e8588431a218100bf406694df910a80e810401424921054082c08de046f811c008e204a204a30251c1dfe0f06020701044093c093f147f017890ba22926549d02e581d9e853103b822a9d4fb428ad4543076e82fd05888553a2e580c9c0c9e0767a297c0a62053203b921dc10ed89e51439821cc50dc20dc6070f038980a408ab714af29124298814c80ee0876c548da79450e6086e10394819085b74a4540c8429134290242bd356c387a154e856203211daa94868ecf85e3a78cd18fe0641407d290b1484091e8553a15840ac8a1220de28dc603950a1740b6c877a456f016210bb40bb646570bc6436221b191b1c9328033c033dc0cf8076e434a81b200db4069806b701a140daa06345475218784e6617b2154e8bc6432a232dd0c580629076f29bf10a240bf602fd016200ef4a8d445cb03b3d0a62053203b821db1150c0618515b0400546203b3d08d2a8ca430c01db109d48a5e021504de8553aa2b550fe0a8603b6214c03b842a9d0a62053203b821db1150c061850f506da46ad0604161f195e0bc50654436d064bd0a9832de133e28fa32e22a9e091aa29b468b22ed80bb45f860cf0068e093b0aa745e3a2efc4fb4076e54302a225172c0ecf452f814c40a64077243b821db1144e099f051f238791c3e86e106e301cc01cfc06fc038081c540e7810af02600277d159c84e2029482fb90c821942154ea87a0767aa1310ac80a27048f21db114bc20970ee5044a0e6529c25412e099f4ebf0aa745df8122414be0531029901dc90ee0876c44cf8289c147c8e1e470fa1b841b8c0e7e037e01c040e2a073c08578130013be8ca642948ace94058a109171ea1420ba2285902db215c877bc2f190ca8a6cc02e9018d1187c059902352903068342a9d1d9ea84b45138a12128641db14bbe256a1def0aa742b3015793f34195112ac05994e2f0aa7540381de9505286c4436323639465c0678067b819f00ed8868e034601a14144e046942352a0b1091c848d425411ef8767a998d0ae49866154e85e24c1b8a0841d9ea50c42b3015913354a054503c867846ad0400467f834181a2c046a4247252980b32083708b106da436ea5ced0cf00cfb04b3834580d2214a6093b096708d305c61403817243bd420dc20649d254eb69c1a465c25df469d05fe396306e11c3d276c03b6214c014bc077043b929fb83994a7f0044ba40d50e6087314370837181c3c0e264fd10dd653f60dd7837821bc50dc20dc603890387c14ae864c0a41278403b729f6910dc1cca437821b840e6027cd5023a91cd3bbc15c919241001234a27b508a8a1b691b6e86dd433c033dc19f60d06067b01a448cdc1001178ca7ae03b629e9c408e1cca443701128234a077a53da818d10c441151461f81b690bd886780302034180d6406b5139a8b0e8200236990dac8678067d833bc0d1c46da2356886e0443073290ef486f0484ea4738f28a1cc10e6286e106e301bc01c3c0e260e65221b809da04ee0295028f80ee48770453f89e440c689172031407c8476f436990daa86d6433c019f019f6068e035801a18156c846a42a50115824ec27b84cd4077a53aaa9d741deea77712b501db13ca28730437081bc13a649db00ed8853003b8219080a408e1f46e30375c0de2089739951e51439821cc50dc20dc60378038781c4c1cca4276813b80a540a3e03b9214b83b849d6c171c9c1a08008da65366219e0087c0439220726c413a781db14ad4088612ef8ef79383a1654408e1cca443702e38178ca73042f209d000c68a733430201b69206c2c3e08008da7436a21b590cf40cf7067d835981adc068602c4211a9083a15c60ca88634431497ea820029c7d1b4c86d4436b219e019ee0cfb0677835b80d0c05884587a11a508d4841d042b040c832a218d14e2c8678068301b0808d48956033485d485e3219510d9006da02f6217e80c3c0588465ba35b90ce20cf74887043e2ec71cca481289e6937b0ef785e3219510c688c3e031009bf10c520604065ba8780f8d42f190ca885ec514f21b210ce06506178c8bc750238732910dc26cc031a230f80c3a06200314045901dbca6d34276013444db886e1070b01cc00a1a8bee422f02ffc08d2a50e0bd90bbf071701ca40e5a0e7705778329d0b6c8c7e175f261c46e309a510e6086e103760383930d410011b4c86d6433c033ec19de068e0343257c92f201db14d5620470e65299e44d1a86e1038201c480e60269446e301bb41c1e0e1f022e828f813f48770427b214b80ee489be0a5504f613f50bc75023873294cf2268d437081c480e60269446e30387c0e6a0a3e03b8214b80ee4852a452ba305c17dc862502bb019005ff42f1d0e02073c04efa329d194c8c1733cb0bc7432aa1c001c3c0e7704efa28f8194e8ca6460b81dc118fc064005f7214b80e6487724372019200e80199a178e899f0276013440ee0852e03b9214a90e248e264370837181cee073110460ca6932003bdd0ae42650133181db14bc895aa178e844a0e6521bc10de28de64370837180dca07300395038181c6e0b6f44f3213c90b2085fe03060bee9324895a80ed89083422501cc1211e732a206a8618039821db10dc20530039481dc10c842dbe0b2a25ea531a240d50c30073043b621b840a600e1e03b821908290498bc3994886e02250977c3b641bc10de286e106e301cc00dda0e0f0841811740ed8a58152efa19e026dc8da6031a21874187c2482485106ed07078117428042f1d0caa8c6605df81128399486f04378a1bc91bcc86e106e301b900dca06ee038201c740e42072c072f81cc00dda0e0f039c8391c1c0c0e3705938117413cc84f2426882fb9398a0c1703060182808cc04f602e28164513fc85b0462722d590cb82efa3c5828fa408e1cca4437011280ed8a5df429801dc10c8405204eba0ca7919e1f108200a2f1d098a04c604c703b580f380f3e03d121e941e9e081e12de8972d228c86ca467b895e91a3e4572178c865452d9a457132928d1f4348a33dc19f606ca036e830f80c404532174c657a154e856102b2025fc3dc486f4437081bb01c1c045d13f50bc6432a29681114c2581433c034181b4c046a431a24db9187c0620067b233e919ee0cfb06db8365c8a6496751b4c86784b0304924553a19550c68861d061f018800c501164091923cb91c1c8709428901b840dca06f4070b039f80df40a16455b815440aa4094e4333223b8175c257a08008cef034704db84678046a52b6046988a321b210d948d97433c033dc19f60d06068f833e808009aa50f16a11a93d4c08ae226f04014553a2f19178e859505cb092fd0c1c061203088307c4a6425454262826381dac0f3e03d0217b10ae406c846cba947d0cf00cfb04bb815840ac81ee24683033e80de8936e0370811a91c1c08a613f50bc652a0a3bbd269c48c5227494fc3dc494da0de886f646f721b840dc80dce073b81cc80e8493ae178ca51f42b903f1d269c2f1d0caa85f4030d030d8186e061c077f83ef81fae07fc02f6817c00cc00fe64a4ea2d7c097c1bc90ff50bc65286012f84a0888a6128aa3cf80bd886c84d52916f85e32933d10dc24c007e3817b108d486c8433c0d068200a1249154e8415046f0237c14de2047123d04be02dd24fa824ea335809682ada4980933e178c8fc7081c24e342f64124949ae24e44370837bc1cee249004a721bd91bdc86e406e701cc80e8424e80553a2f1d14de812e08028bc742628263926cc12490de8072504a7216c811dc05d61248216d90df286e41cad0e0e030e923285e32257c49a48f3e0d7305ec9266a4cf86830347d17c42a9d14de828e10dc932e0a80127649800bc647e3817b10d9086ca433c033dc1a0c0d1f112a1038925a0aa78553a8e6520a6243742b90910449088eef079f03f5c49668a6f3dc10aa74a35892790acc1ee2437a21bd90dc206e4038c839dc0e6492960bb80462168d0bc7481a81641194e8ca64320030585f7412494638a0a3481aa1cc10e6486e1037201bc00dec04914248223b8843c2a9833342a9d0a8a08ee490b05e00a512315c2d141951196e8c46436d219e06cf417584af412f92394920431a4132028042f190ca8866904ab08ef10ba88bf606c328ed04ebc36990da88678067b833bd1e2440d5023c195148be8678069701ab81b4c06345234a46488449ee289b7233d919ee0db70334a43285e328f0413ae983705fb23a1867781a3826dc233c0f16a11a908008956024ea22f812cc040c420e0275d0d308cf710f724438200a2f1d16be0b1e42c922bec0afc0bee4417a2fec116c429e1abe0d8743e3065443eb032bc0cb204be0f14a1ab93e708678119421eb9200a8f144804063445c72430832a2905865bc1f64097c2412120fa187848504dba19ee0d1f093b0bc64677a33e90cf00cfb06970365c09d286050bd906545194219e00d5c2416065ba36dd19ee0cf626dd0654433882ad912ae65d6178c865445fb060dc188c8d9e433c01b200db4453208028492437001bd01bec082f5065094e91948da691e282f190ca8a33c11f2018d147e685e40302827591a5e867a06cf9a128254046a85e3260dc47428bf604eba34b91a5e8678033d01a381b0c23ce425e025e8171c40e21b4c86d4433c033dc19de068e034c0275d13aca260425e025e82070a3b310fe236990da88678067b833bc0d300d6e47470bc6432a218d117ec231244eba19c40d308cf743e50b8e1f8f069804eba89804eb42f191a5c0da604eb2181431a419513e7023a14623278a40c520d9e50f00cb7833d0d2f820022f191b4c86d4433c033dc19de068e034c035b820709cd944eb2303c09b8235b20651cd951cf09d685e3217b13e741b2208008bc6426602fdc229410320ca885cd472d1f370d8b183711b208e4512f4233f22b90bc6432a28dd50cf00d2e035701b080d880d9e06d3017890c6885d44623219c012ae05e405fb032dd156c84e946db214100cf406d2461905b9439821b84394c19510db40cb751ab017890d8a8d8e46c7a19e80cf80cfb06c301b540d6205d4431a2255c9a1c19510a72053a024a812f846b22ada0b108b0f4216820fc20647e74200417511abc867a1b0d0654465ba4dc90ce0067204ab842c831a415c42c2c17890bb40bb64675065442ed02ed82944867806cf1a1285e3a8d0832ac259c24ec18e418ec2dbe0cf069520d1c85d4433c06c28683242688f74195129448678033488c48f9cc8c7116be05720f7007b892208164a215040d60d88a329266b0dc60e6317e10d6b06190ca506780677936e8200a12410842247a16be164a16be5276178e87260398816c817dc864016df04014f700828d206a87304733a1b841b9c06f0037310dd85e322fd80c3c09d750f5a19e06974176431741001178c8654433488c05098407a804eba32dd43c034ba45ec09d6469721a610cf00cf7034701a1045ee2254093b096608d3040045e3219510c0a0504116a8275d1a5c8d2f433c019e80d1c0695069b01ae01aee06d1036d034fc1b3e062e465ba179445b0103b42a5012d012cc04de4216a2af85d302558436e311a08008bc645fb08ae8457c22c4024ea2e9812ac116e433c033bc081884ca06232367d0cf479060d1c8d1f433c033dc1a0c0cf644c1054a04b3013792e7a1a560800842d021508ab50968173c433c01ae01aee06d1031722d190b2c2c9a3c80973d0d5904004347234791a3e8678033d033dc1a2c06ad067b079000818841e23010bc648b00654867b86ca8246a7c182f141001178c8da646d3a1b510daa86d6433c019e819ee067c067d833bc0d10068e034a81ab01af60d7f036401b600db40680034601a601b1c068604eba275920a604c211230892808008654512d2897c44da88070493824b8196e9e26112621fc82f001001178c94a2454b81528096205b11130a179009bc842d44391f0a178d225d0801040043c0011a908d2841c402105e2425a0789844a68780081da2558235410010ca894a244038249c43f88cb744cb017490f7c1001089a11aa1cfc073c3a890654432c0337c0ce4054d02a602a580bc4a22f111b82f19446405ec460781371119c100111ae046c048b0ece85c7a21e820022f190bc888b208008489111401379080c042d042ba21d85e32303c09b8888a092090db0242882f82002887908d8046e0b85048202d885c282a7212d00b6206460b850cf703421f10820022f19098405ec436421b250d948d9745d3019e00cf40cf7067d834b80d5406ae06930347c19f409d6455b212753cd6040c42150215c25ac1001178c8da6436a219e019ee06c8034c017b10984275e1abe0ab644ab85d4822c046a832a2357c0cd42ada178c8654436d032dd3c528d5f45fb033dc0d30275e178c909b429306780db50bc6432a217a817ac06350637031bc196c076503f103f780ffc0fff02f282f3c195c065810ba886f42076868e468f219e00cf40d2e035501ab81b4c21b004eba27590c688ab64fcd214990c421550174c1ee007f3a85bd0d7c275d13ee8698427a233dc140c06d40c6906d24341040044ab086910da28678069701ac80d6a09d742c4220fc2b8c86810cf40d9f10cf0c4686978369d003434fc1acc2198031a21b5119ee85f20c5c8a060282027dd13ac84ca034d215c419f60d6f0b1106f4437b21b840dc8072907271d8f90bb885bc12ae1f3f455b235791abe9ee0033d033dc1fce8d66034c035b813ae8588426505718fada22b88b7c2498176c216f10a98178942da858a171c1ee01fcf0400508fa178911fe06c4500aa19e019de1fa9081904c9053f85198362a7ca4f9bc2a9d0acc055e0f7121bd10dea86f64370837180dc80e77071301c390a94803d0a74325814ae865143210516825a05e2903d03fbd4146860e42870d2e03570367813ae8ab6427c8c468200a12490b74212f4f4b03f9d206a873043992399d0dc206e406e701bc00dec06e60248a124108f008ee26c10ff6508f03f9d16be1035439821cc91cce86e10372037380de00719037b01b980ae44d3a3de0178a08008b8e107ea2ed80bc486c44362a36391b1e8678033d019f019f606950350835fc0da20d9f036a81ac416fe85be431a212c40900042c0258031190c5c8ab64f94827bc09ba283a0800a0eb433c034b80d4806b2035a81b080b108571441f0175112ae083f028d0275c0f9a9f450f6b04014249233bc0d1c0d4e06bf81b442076894f106021bc10de286e106e301b800de80df6039281cc00e54094e42d9079440f6aa0c71064017890bb005d11065020bd08f00aee0b6d09060232097690079f358553a15200aa20a9f07c3a1f5109b0291e080084914248211c808f2047c03e6a17010a800af6028d210310d4a86a6433d033dc1abc06b606d381a800da00ab642c4218d1107e041d0623218b9140c27de0802849245e3a7aa0408e04914248211e011dc082f44832055857b040c85e3a1bc11bce86e106e701cc01cfc073e0857832992204064a17dd0ace42a3066683168231808d28d06433c194d83472347d0cf00cf70683033d80800846a4234a11808e4c165440be8b3f02e882e980b3220720f6e9f4a9037840ed22de1a3a0924895f0f4b03f9d206a8730439921b840dc806f0037b1ee3836227c586c7411c808f2051a0f9b203b430701249178e8ba6101ea257c408e04914477025390de886f646f721b840dc80dce073b81cc80e8410af0653a190018fc80fa178e86f046f3a78cd0dc20dce0320031f80e601eab17dd103b4fdd868e9001a2e98405e1fa0481da1a391a3c8678033d034b81b4c06d2400d095f100ba1550152e054a04b3018882e7a0400434a81b440c5c063446d3a1b510cf40cf7068781a500d4a069804eb2137908047c3e0c441fde1ef70d8f5007833ec0d622ada09b27d02085410320d8886c646c7219e019ee067c036881a600daa09d6431a2141031741ed53fe61fa042aa01001174c103b4fa281a390f9a8678068701a900a32851a420f08e784af87e7d09248aa7451387d683fd6253a0cf033be178e88ee0248a1bc11bce9e504370837380c800c7e039802fb93ca27aae080284924553a2f1d0ba21fc103daa7998144e1f5a0ebb825390a8a08ee0cb4a124508b206f046f327941105e86e10372819000e600e0605f727944138c13ca3f780ab64358219f00d0a7c423f72867806831f108200233bc0da21fa90206222f83c5a86844343233dc19f60698036b027590c6884d90c5d1fa1433d035583cd609d7434c233dc0d087a9a1a0e7a9a3f3c06221ef709ee3f1f087739ab0b2f0b110b8e1fcf0400468f2347d0cf40cf70369033d80c5c84d9020622e98f35c10013efa07b54fada19e01a0c0d2e06d3011a53d4c09d6431a214140854062e420621b490cf419e609cc1f70433c01a38207688ae023521a150cf806b0055b215003e8a1f361a0c0d0e069381a900d5406ae023527a98156c88ae02668150911ce28da1a0c0da60fae0469855b211a90d60867c0d0b05a10c69068e3ea506f643720371c0e641d770f289a048200220d8266c2e9881dc424081ac34bd0d30867a067b835581abe79563d2c3f9e08f20642048703258f2b411e40c841e660f28075dc248c79ac20647ce0156c8957081da1a390cf00d9e188d0d5e433d0367c62341b110d8a8d8f433c019e819f6068e06cf81ac420768ab642a08c4683632363d19ee0cfb034c01ac413ae84f9156d07314399237180dc80e170382813d450b41ad4165e1616145e150a10ae10320cf0067c034701a14207688ae08d5059908d51f0c44cf2239c28d44498200419e0347417b1181c0c0f0b851ab0178d11270d1906780362146f832a235dc0db40cb7462b82edc2d241005154e8bc745130279909e484e004df98fc8553a1cc1348486e106771c968362279fc5bfc10050892088e105f0ba6093b0700470321b840dca06f406f307b883996253a09249349154f1231437327a6cf5447a543d501ec70f1987b551b9c073e03a110bc8200a1249154e8dee03940395c0b6405b545b7215d411dc082f44a7225f8a0ac1249154e8bc74320031f836d01eb705f721cc10e6486e1037201bc01c8c06f609a51ead8f55a37380e480728072b816c83d5a9b44423c015d42db43198177e768e0caa873e03a11b478553a7a945e3c115423541b810dcc9d9f4863a1b841b9c06760647039dc1cce679a1b9c0e67206b0d77036d073682d141764f4242a9d178e9e7e44bf012103ca884904320031f80de08de74d2101b841b9c0bee473f01cf8e27c2e380af21e6742df21b110cf035fe09248aa745e3a79c10c800c7e0e5806908129c8bee44bf823b80c9210fb092304924553a79510acc097f3c6b04ca04cb85428297029fc55b42e389cb42f1d0dc08dc7437321b840dc80dce073b81d001cce10af0f28832993b3e8ca7464719e58ea5091e82a10ab68f19878f9090c124220602f1e178e86f04f19a1b84185c061431f5040046d321b590cf00cfb067781a180818846008d30d0708d509b6026c854e8200a64903c66437620a8649e154e8a6f0f230642023c878cc248c329d3294253a0de08de74370837381cfc073e2179136e08d313381c3f071c46e70e07832a214e40a742ada136e04da0a9d040045e3273a90b8c1d72430707351098204c2026203a580ed40f3703cf01e901e9c07a9020202038179c05e90a3783c1d154e86544537816e8171c05d9079fa17440ba40ba60ee9832dd31d886da46db2257c0cf0067a0683034380d4806cc06d701af011ce0c26431e877bd10dc046208d30aa74ef2214c01e5e84790321076b90dc206f0073b864d4248c1249154e8a360797a118808d088a60597022bc168c879442bc02a183b4e86e1037a06ae04a7419b418ae1d960ecf848c43b961da24ec49d83832a21534152c0cdf024ea1a391a3c8d1f433c019e819ee0d0e0352036b80d1206c0035f0239c0c7a048202d8828d80b848f2f42bc011e40c841da7437081c941cfc05b2085782db9194e98f80e550c6605df81c641c8c05b00b230ab64357219e0ec7419550dc08dc7437081b901cee07400333242bce49416643b1c8678068301b30184c89cf08d505b216dd068e0349035dc0db406de38830678034701a481aee049d423117d2868701a900d540dae0473818f4146c06220a851d730e031c720553a2898e5e41005111e0445105f073c46e30e1f820022f193a0a1d430eaf073f1098204c204c30261c09880e9603b503cdc0f3c07a407a701ea408080bce3a85055505d301951093a85dc02e907544196e86da433c0341808c4059908d10c57031a236990cf00692036f1cef831e8a3783782379d0dc20dce073f01cf8215e19460c4074fe09d20f2642e91d38832a21a390d228678067d836980dba736e154e8a6e0e8d2315c176e063446d322e980cf0068e035081b78093a854d06732283c190e0796451302e381e7e86180863871c80c8a079944df02e3c09e492311e0f0654465ba1b690cf00d06068701a900d5406ae06d701888174c18ec42cc818f43a0e8542451b251bc473c2ad912cc11a20ca88d2e434c219e019ee06da036a018d118ae5cfa39f405d239d10c5705db818d11b4c8ba6033c01a380d2406de024ea153419cc85bc023104b584e381214cc041789176e64fe0ca89ce2065ba421921ac1b6a152c339a0ca886c84365219e019ee0da606db818d118ae32de080089d74274a213c088010320ca898bf0e66245190d948cf706db81888e294717ce48c23b8248c1005092488de046f8247c767c2f1d0de08de6437081b940e600e0605f721380279426f8279412490caa853e0beb8f9f8553a13c933828e064677031f8c894305c5f742f1d0de886f646f721b840dc80dce073b81cc80e847142178c85ec461321b210cf01b32171e178a178e87004703a1b841b9c0730038e02fb90ae816420c8016d618fc0e77194f09e6499b89fa863f0ca785e3219510ba406220e26871fc32808cb742f0036d90dba99b8433d033ec0d78069102fc05c28c6642edc31e066e208028aa745e3a1314098c079d03d303d3c1eac04f0453701c01334a381a090a1242178e8655431c864410f88865244df839ed204813ca178c86c44c7a219e0176e05f802cb18dc862b819512fb28678068301748174c18ec465ba118808d0973b022a97538bab1c4d85c7878585f7242bc0c92329a0d9086c94365219e00cf40cf70e1c234980d780dbe068f836dc0ca88620065ba2edc2fa48ba60c66212750a9a690e34a885e245db994082ca86acd344404be0553a2f19178e9c010df9a1fc937920f6742e4870490c50062a0d96017b117de1abc4270013c90e008e064703a1b840dca0dce070b039ec0e38050d455f03299182c69260bb21a54433c015c80d700d7705930168931b8857805f7816413578871c4270037381c0e13ca09248655453b814f00a7c1bc903d726fdc357884e0356b0625026882799266e27ee36421bbe0de481ec13554846202300100109249a54433c033bc0d1c06b806bb81b200db4040c424ea59b0164c041804a78253937b0078545cb9bce832a210f008d48d074343219e819f60d9f036b019a4cc342a9d12fc141f02ec86da42d144519354a06c843652365d0cf00cf7067d834181a3e0cfa352b0628062b818a8376091464d5281b210d948678067b834181a3e0db70d918469820021249154e8bc645e3a19510f609b2c02f622fbc36fc0cb7436d236dd0dba8678067b833ec1a0c06c40cea233d80d22046202d0811802cd8049d42f12103108d4894f02e30106026be094e43c2a15440ae4097e0a0f8164136880bee439826d010dc20546067701c505674333836bc8678034701ae01aee06da059306dbd1b1c867c034286dc108c4528a2f0811a2344685c60d9186da00bb20b4642bc1a4985e3a19550e328e37437081b940e600e7e073d86d1c5f742f1d0caa86c40cea211880b42046002f122e9c0b8c100c420c015c836800bee4da2016410e328e37437081b941cfc0e7b0333242bc191c329a08028bc742c00305886441005154e8655439821cc50e648e674370837180dc80dce038c8385c0e8006e602c821999105e8552021a850d836421b290cf00cf7067f834181a3e0db70ce9211882c9e127609cc0bc6432a26b8835cc1a54433c033bc0d7006da059306c48196e8bb702fc18dc85e322f1d0ca88655432b03338360685e405f786b553578860a062f813c9356e199a0800840145e32195518cc05ec4bf4a2ffc08c01abc420621344083009e64811820bd0e008e0644df81b840dca19c1439d039f81cf606314673842bc0c801942178c86544364219e0d23419510c500c57031506b550d9086ca433c033dc0d980db706132671865bc1249154e8bc6432a217b117de1abc4270013c933828700466701b84196e8e16036d21b750a1a8678067d8154433a8869104a7211888bcc2f1d17dc99344cf4073084bf9969838021b8473f413c92c0e142a355c1aa84d4a0f7f8308030782f641f090c5a1a900463067510cf05e8634441a134d451aa388a3243d49b746a501eae9146436421b291b2e8678067b833ec1a0c0d1f067d0457026dc19f108d31a54433c01ae01aee681e178c8aae08ae21a391a3c9a880d211a41425f1a80833c019e80cf80da6035101a74327a89e7216d0bc64d32a1b111b1c8678033e033bc0d1c06b8036401a14164c1a714316817e0d2bc2f192cd8046a49af83c39172e1a5505e32694d17de05ec43151a5782310527834a88678034701ae00d9006da024ea2c982c9e1a560d29a2fbc0bb26372178c8bff2b3d0d9e3491040145e3a2fb932688730437081c000e3204f2421a815c82c842f19348a19521b3c05f834250bb734470b7619cd1a340cab04be0cea219e02f42862d062b868d91b1c9784033e01a1423445278345c688e0e608732437081b901cee0740342304924553a2e3c1e1c85d10a512257c129c854504bf822dccb4c5dc82f142f190c200c1e02f621b210d948d97433c033dc19f60d06068f833e822b818982ee31a0e0f830669188d10af03332323c653468150d9286ca433d033dc0d7806b9059302318b0d42318cee42f1d0de886f64caea1b840dc8070003990279909e484d1210904be0231067c11b4c8678067781a3826dc166c08d514ef46dba33dc19ec16cc09b7046a837a265750dc209bf21330ca743200bee864719448316818d11b4c8678035c035dc164c586a154e860e08a301ec114dc04be0ce8a19e019fe0d060cd0840085e3219510db417a14314018b418ae062a03e0a32dd0bd88cce05f786705137e04e032690aa7432aa13c90e0086e1070b039f80a1a85520ccd0bc6432a263a50bf0059602f625c2d0c0206bc46bd219e80cf80db606df85c4c65bc649d119c8700437086ee837081b941cfc0e7b2183046942342106412ac1162080084be0234a11a1083205990cc6053bd1b6c8db7436e219e819ee067c035e033d80d745a721b4c86782d5705d50cd905e245db81770cb5c2f1929de85f8188d070145ff2371839ac12410a58996a0de104d113cd0654435c035dc0db40b26065ba315c2d241b082ea4369d0cf40d860ba90712471321b841b8c0714073f90b38bf08da6837087128553a29bc11dc049144af21bc51b8c1be2176e32de11f412d60c58054c0a1113e50ca90401437a21bd90dc206e403800371cc81c1b6865bc45702f1419e00d884dce0ce0178a178c86c4433c01b2082ac34d80d4209e70a1118f90de9055a08ae2650831a417890bb463b218fc199a0cf0345a21ac1a3a21a2178a31e805e242ee18ec85e32156822b88634468fa17e019ee06ca0bd90566194f0bc7485302fb913cc90980e610654469b01a840db409e7065ba18b0507c18b065bc279909e484e0214d06e046e3a1b990dc206e406e7039dc0e800e6705e3a1955218e90af03248323c194e8bee431f06668653a1b9473dc1005178e8655431c818e80f7c8652473ba39ed0dc206e503700381822ea20be0dc206e403800371c0e6409e64417a269c5f741cc05f741b8473bc371839e42a9d144c0a271edd06544362219e00db45cfa319004620c74a2edc0ca885d205d3139585e322e98093a868e468f219e00cf406cc035e017e00b2c0c26430105a285e3235dc0d90170a0b4506451f4f09bf105f04014c1b027f9105e8e0e44df81b841c2c285e155e05540a490ba602cb0127512ce168a0ca88c5702e902e98196e86dd467d81a4408c41276178c8c1e0308017b10d9086c94365219e00cf40cf7036201af01b6e18b0462b97e0832a21880196e8bb702cb189a85e323fb93042182d0c49a30780c2005ec436421b291b2e8678067b833ec1a0c0d1f067d189882f122c182d14100108c0166c0206210f823541001154e8fe64a4ea527808c008c6023103e19144c1878436421b291b2e8678067b833ec1a0c0d1f067d059b00818846a4437010f02d0885360f2104004200a2a9d178c8a6e0c0705b750cf00cfe0683034f80d5c0d9e0bfa017e00bd886020c29236dd0db886dd467b819f019f60cf6034e81a44081884f4024ea59b00830046a4417a20d8306c0f7a42a089f7832a260dc188c8cb745db817443086049d468f21a410cf4067c035e01ae8164c168a12ae04560235221b80ae417d70bf8a3e9d08300a9602222297c55b419a432a42a9d0dc086e24370837181c1c0e1704ff22adc28642f190d888678035c035dc0d900b2602fc017b10c0405a245db97728553a2f190c5a062a062b816841f0c8a260c06a1b110cf006c802f62184014dc0fe64230011882dba888e2c1b04004553a17890ba205c605c703f99293a84600231052890cf00d060bfa05fe91b6e8cf7067b05fdc20642a9d2c9e1015420c015c814dc5fc6114c164e4437046a8200a16790e3c86e10370020bd111c5bfe0cd232de178c86b806bb81b20164c05ec43010b47824004b5833c14a285e3219510c2005ec4365233dc1b6e5cfe2ea819520c02339a154e89be054f013c92c0e285a176e05e242d2a2e98093a854d05bb84b58bb883f992f8004684683219e01aee06c8036d05d6418ce5e86154e86544453016641fdc949d4bce85e850cf00d060234a21b82ec4972845130289c0d9286ca47c323de90cf40cf703108115809f006a2068f836dc196e849d42a68508835c035dc0d900b262e170401424922a9d0c5a0c5707c3228982ec4886e0447011240b1804694417a34190dc08dc7433c01b840dc8071e037b052890b3c895f226304004362236390cf0067c067781ae01aee06c8034282c9808d2970b420c8315c0818842805a321770a5141001178c8c1e0308017b10d908d97433c033ec1a0c0cfa0234211a5083204390819173507f72166408d08d06433c035dc0d9006da0bab81658b85c195118ae5cfe0cf006da2e7f0400432a233f81a0c04694222210a02e8a05d20597032dd168c8db6433d06bc832a21770093a8691467d81b740ba432de0c4032de0cf00d0608d306da46dba19e019ee0d06067b17298553a16542e5086c846cba5a110cf00cfb029b0341819f4079049af84698b892319c178c85f802f6218080c020654486aa1af11af4867a033e034781b6c0dbf02ec819a412ac0cb7424ea1534673411a11a0c8678035c035dc164c0c670ad00bc6830105ec8200254682dec84260b7f811a108d284190206257ecb55c1178118c160d47c3226fc142e8e16437081c78b4342f192da6046a423421180118c046207c325b750cf00da6031a253bd0c540db742f6233dc187e05d1067b03de926be079049b5815c82cf41001080284924553a33bc0d1c040c424ea1060129e595e2d8e84620b66236990cf00cef0347166c8a77a1b7519f609560348849d820021005178c8469420c85aa8105e96ab433c036980c6894ef4315036dd0bd88cf7061f833d81ef4935f026801e4109fc936b0707a37180e02168613cd169f08010400437021b840e00071e0b430279909e484c80b4d219e019de06b806bb81031164c59ba178c8cff0352036980c68862d031503e190bd889be061f817e41f4e8f7a422c2267c095004aa03e6214b828e42c5c0ba2167a080086c84364a1b291b2e8678033d033dc19f60d0606d301af01a3e06b906db833e8164c16694b36011a50832040c4214017645a34100108c0046224b10401424922a9d2288846a423421060087a08c6023101ed11f0c849d44a78593c0c68860e0b06820bd0dc48dc746e301b901c2e06f6084e14a58b1506548200a2a9d0ca888a602cd02cd82b7e159d4213010342c5286c843652365d0cf00cf7067d834181b4c0d1f06db833e808d4846849b704d7c118c046203da21e411f0c849d429b058610c1c0634462b917d8553a58190c1c114603da229b82c1a04684683219e00d700d770593058601f0c862d02ec85a48200a26fc09e487004703a1b841b9c0e16038e0285d10cc164208bc08c607c3226fc142e84f2484c0e168a8d011a908d0845e0463011881f0c95f603c824d7d19de8cf6433c033dc1b4c0db729df0aa74af2a1570157e0536029a052950f688e16421e81b84202a86ec06fd03838129e146a08b904924aeda36990cf00cef034704db8093a87b444a795cd824922f190c6894ef4315036dd0bd88cf7061f833d81ef4936e045b81ed1137e1096450ba1b841c2e870c4380037180dc804f2437a81ba8162c109e129d0aa74adc856b82a34046a49f084688553a1b211b2e8678067d8341819f4046a423424db8118c4f8e154e8bc648a301ed1144c0f864463018b408d08d06433c01ae01aee0b2605a3a18080bf017b2080294d20a9ea1060108c08b6022d0211c22880f7a4abc01e412b02860e08a301ed113cc870047032381d0dc206e506e701bd01c2c0e2f06f301c70a7541001299a151a0235211a127e6884e033c033f8222455cc2a34046a49f9a53189afc100109248aa74307045180f6889e6438021c051c0c8e074370837180dca0dce037701bd01bec0e16038681c481c5e07250395039ec0e38094e42db216e50b2085b245c3019080af005c40a86a1458157c056608980529412ec8fa742342233d1a0c8a16433c026bc19de067e09af8103111f610ba080284924417a1b810dc48dc74370837180dc806ec0378037e80e00071903948385c0e3006f60a7501e412a100f7a422e2253c095a05b94a85054710c1c114603da227990c8426ba2a28046a468321a190cf00cfb036d01b58a77c10f027e6886f080aa19e008c40d0608d1060e02c822e1c653446950878451209248aa7445b8253912be1500446305194a52c11a11a0c8686433c033ec0d700d77036401b680dac0b260a77a18380b20857805a322edca5142f190ca8863443150315c9bc41249154e94d604a7225f80920896f0242012e00a1805810a5283e190b2084684316818380d0c8634467d86d6824922a9d12fe04ad09230aa742ae02afc29824d02262611a2083008b608a203de92380936e49f9a33d90cf00cf706d3036dc8a8c2a9d29748418045b045101ef4933f291d04014553a20bd0dc086e24370837181bf40e0e070b8529408d08d06433c033bc0d90135f0a4702a9d28da40460952123a08bc08c602860f86832a21a380db4117d093b05c6272d125609c82229828d2946b03c8225ec29140aa742b905235116c0f7a499f8469423804cf60802882f4a0086e08a3e2171828f605e242e8817600ae40b37438f217640dc207fa4390815f85a7c51d10d888d8e433c019f019de068509af846a8a37015c8163c857e03fd22e3c9cb450e438d429b80a6a135a14de2a9e09ac27ee279c0790425f146489fa046a82a88f868200a1249154e85ca0a1083de9116c08b70a1f215780ac8097e04a721bd10dea86f64370837180dc80719070b8371c105e94204200a15e010cc057e028601fe91f0c85d90463018b408d085a54683219e06bbc507c286a9437024821bc51b8c0e3e23b70401421a14208200a1249105e86e043712371d0dc20dc6037201bc00e300722037b01241129c896f0242012e40b540581284109ee28290572163d0401424921c651c6e86e1037281b800de80de60844082f84830490824922a9d281613ed4256025f808b8894e484486ec8200a1249154e8ae704230116827fe897e04a721bd10dc2071e23b5049149ce06f18677a33d919f48678067b833ec1b4c0db706cb9151842704688200233bc0db4040c48a8a21389bb415c80b9413e646e301bc40e3413dc163d139a09250bb602ed139587c3228983da423181f0c8a2603da24e309b741005092484904248a10d0095a082f422e21b810dc21bb20b248491471ba1b946f3425ec274805722793067c0342846a89d603de908d48d06433c01a380d90139f090584e803da42f190ca8853208cba19e01a5c06ae06d30275d13ac863445fb018140c4204f902f622ad90d9486712679046a48d2834190d0c8678067d81b680dac4e86088207b442b913a089cf9151830c139e830704b8d0e348dc6071f11da8376838f808b884ae166f05d90bc5049d465ba1a4519f61b7621a81002097c133949a1135c880286ca8553a2f190ca88cef467b233e90cf00cf7067d836981b6e0d9708a3045440c688f7a428903e1918ac062c02f62187865bc11a10dac8cfb0d0d0bb60bc50654434701b682388127608008438021e840c838f238f90e4086e106e3037380dc006f4037881c28255648ca210e20be0800843c0437840c82b9016750e3c8e3e4370837180dc006f4037881c68269c0790422084b903da41249154e85ca058f24d1d12fc097f129d0401424821245086843720ce22ada154e933f053787908553a110414dc1ed219ee0db7196f0670196f132122f70dc60de30e0f46e307018362219e00d90114623ed048d467b868c820021b111b1c8678033e033bc0d0a47320d888d8e433c019f00d9006da036a9151838f238f90e4086e106e3037380dc006f4070b01c841cbe06f1038d01c28986434190d0c8678067d81b200db406d6230312d707bd24694238007b4497984bb8154e8bbf0234a11a908bc0454022b0405508c008bf03fd23e190b5285aa457d02898177c85510a190bbf04af84bb808d2845e25b90d064343219e019f606da036b045450c1c4b8e091a84b20bc5061802b9017242c94100513cc84f2426901384417c11880ff485a942d522be85df41005154e9232426404a800f2092ab03da24b090a5a0530052f01f311f4e84d4054302e5c105e89fe42428159024842a9d24d0114604eba47b81a5c86984234a11a90cf00cf7022f047f40d1c0d5f024ea12a8114e0ab648b6815201f0c85120a190401424922a9d144e04d0029b027f92252082f42b0845fc4a74100509248aa7493781ed1144e099f0268027f9225207cc4417a29f8156e094e42988109812be1285433c0341808d2845e028603e19118c117e0ff50400467781a381a8c040c424ea2398114e046a4683a1a110d0a867a067b819f00d4a068c035801461122c8ab6452305158299049a0228c09d74697219e00d1c482e080086c843652365d0cf00cf7067d834181a5c0d1f067d011a508d484e848fe810a8093a88a7081904014553a21b8097c11d907bd248b90cf00d060234a11a908bc08a608e1a1c791c7e8720437081b901b9c06e0039081bf80e1412324211020bd111c0431026b216a4150c07fa44ff223180a243e1a22ee2a9e080284480223082f8200a1249154e868e0364047880f689146090581e41089004460417a1b811b8e86e1037201bc00e3c06f608bda2298116e046a44a7247b912fc052d0298029780f988fa7448382e5c08f2247a0a6411ee0234a11a9114c117b438f21c810dc20dce037a01c2823fa0956093b04924553a257c08c2094e47c321448894c2f190d8c8d8e467b819f00d3006d523cf04b0093b0bc6434221a1919ee0cfb034c01b5813ac89d7431a2181417ec17b20802888e0224820bd0dc086e1038f015c80ba22cde080289ee08d2847000f68888e0224820bd0dc086e1037601c78239045ee08d2846a445f011502064124908b884ae02b90b3782ee8cb78683011a9114c45ee0800914608daa19e019de068e036d045450dac8cfb0343119b85e3234181a5c0da60235218d1187e04fa02f6218142754465d0cf00d060697011a909f4275e080086c843652365d0cf00cf7067d834181a3e0cfa0234a11a908a80456226f040045e3233bc0d9006da08a8a1b5119ee069804eba2759099409960206213702f641b111b1c8678033e01b200db406d508a3115185c7848e8483117c82bf05a985d38cb782e5049082b9059d85c7848d84a7849d82b28ca784ffa158027f413404f3421dc15ec2c3e0c688c3f03109164833c03418235410011a5c8698433c033dc19de06840206222fc234c2f190ca88c560316017b1196e86ca467b8db7825e025e824ec1a391a3e8691433c033dc19f60da6036501b74178c8654431a230fc0c4205ec43148cb782169032833c06ae869fa19e8683c2f19183e437a080086c846cba19e019f60d06067d011a108c01032154e89e64278a2898272c1275117c10320d8890d01b1d0aa74543895e82eb094e8553a2a7c14ae8c9602c0a2d380b4c25da22482a9e0cf8363a19ee1b1a09d2884f13af054513fd0562194f0d8e0bc50592437087198200a1249178e8655431c818e818ee07ce43eaa444c092090ec092304014553a1bc10de28de74370837181b9c06e0070f81cf8105e8651447781588290442ac81ac33bc20641955215e0ca74653218f80c90199a0c5018d20de08de74370837381cfc073e21830d97467d8cfa837201d00857c2f1d0dcc90e906e70399c5f74241c08ec08ef2033065543702371d218e86e10372019201cee07400333218f8653c18442f64124508f020be092484904248a241c08ea253a0cf0369a0bb216960874087e081906e40e1106780d890678033e01b200daa421a134c04d205f722718417c20bd0dc08dc7437081b901cee074008578ca685f72219c0e60908f092110af194f0bc6435081b200bd8860006030a0f843b021fc206442bc56741b55156c867c0d610aa7432aa33b80cec199a202c1cca09a409a6214506e40e650478084b040145e3a134009a2082f45f721b991b9c399e120c10da0dc21cc20aa2253a0bd886780d91070009e506e10e01067a1b4f04924553a1bd01c2c094e42a8850a839821b84378431580c688a0f46d3219e0350c1b8437a41241120c253a20ae2f1a21002f1a138c2fba178e8c2f030a8bee82c422c3d0ae0057a0bd9040043642365d0cf00cfb069f01ad41b3c0cfa02c421031107e0adf02b80107413ee311a08008bc642c422c3d20c806040206215c02f642f1919de8cfa433c033ec0d6a0da606cb82c3d0c68860402fd05ec86d30634831a218a8187c17b2137e13ca0b9a1952092084914242023b84a742f190c68904242fd017b10c080b8e161f0bc64288018d1208285fa05c7058885e3217b10c0a04ea44eb214c04cf419510cb40cb6093b07f103ec849d833c06b585e3a1858184e2fba0b5c0612161d0c2e030a0bee8200a1bc00e00049044f3227790c2808670811882f86f321b9470342f1d0dc086e64370837380e000e6704f3230b85f7415e8587c20bd129c8dc7437206f6820023ef81fae07fc20110bc7432aa18680c3809fb1ef5040043d683d781ecc040c424ea33d919ee347e08008cef0347010310fd01276

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 18516 22611 == neg 8 ||| neg 13 ||| neg 32 ||| pos 42 ||| neg 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 13 ||| neg 32 ||| pos 42 ||| neg 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 18516 22611 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 63, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 27 0 0 (by decide))), (sz.lift (by decide) (m.bitC 27 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 15 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 4 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 4 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 13 ||| neg 32 ||| pos 42 ||| neg 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 124)) (b8 : f 8 = true) (b13 : f 13 = true) (b32 : f 32 = true) (b42 : f 42 = false) (b43 : f 43 = true) (b46 : f 46 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b54 : f 54 = true) (b56 : f 56 = true) (b60 : f 60 = false) (b64 : f 64 = false) (b72 : f 72 = false) (b106 : f 106 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 27, 65, 84, 87, 93, 97, 106, 109, 113, 120, 128, 144, 213, 249] := by
    by_contra hno
    have : (neg 8 ||| neg 13 ||| neg 32 ||| pos 42 ||| neg 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 27/2=13 by decide, show 27%2=1 by decide] at ek; simp [b13] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 93/2=46 by decide, show 93%2=1 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 109/2=54 by decide, show 109%2=1 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have b13 : CertH5.Sinz.extAssign p w 13 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (13 : Nat) = CertH5.slot 12 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b46 : CertH5.Sinz.extAssign p w 46 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b54 : CertH5.Sinz.extAssign p w 54 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (53, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 53 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b13 b32 b42 b43 b46 b48 b53 b54 b56 b60 b64 b72 b106 b124
