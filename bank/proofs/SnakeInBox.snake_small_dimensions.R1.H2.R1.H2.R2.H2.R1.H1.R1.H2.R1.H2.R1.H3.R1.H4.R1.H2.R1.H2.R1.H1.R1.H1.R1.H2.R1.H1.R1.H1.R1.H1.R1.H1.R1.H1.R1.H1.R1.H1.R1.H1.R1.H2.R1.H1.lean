import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))))) (.fork (.fork (.fork (.fork (leaf 9866092675) (leaf 9329238147)) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827)))) (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907))))) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595)))) (.fork (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))))))) (.fork (.fork (.fork (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 81922811273347) (.fork (leaf 108311090339971) (leaf 81923079708803)))) (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))) (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 39034206347267))) (.fork (leaf 39035280089091) (.fork (leaf 83022322917507) (leaf 91818415939715)))))) (.fork (.fork (.fork (.fork (leaf 109410601984131) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541129293831))))) (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 22541129293829) (leaf 22541666164741)))) (.fork (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281))) (.fork (leaf 40134926082057) (.fork (leaf 79790579942186610048679940) (leaf 79791760533807327459983364)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404)) (.fork (leaf 84122371432583) (.fork (leaf 110510650499207) (leaf 110511187370119)))) (.fork (.fork (leaf 84122371432581) (leaf 110510650499205)) (.fork (leaf 110511187370117) (.fork (leaf 110511187435657) (leaf 1138699))))) (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941)))))) (.fork (.fork (.fork (.fork (leaf 24740152582149) (leaf 42332338626565)) (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42333143932933)))) (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612))))) (.fork (.fork (.fork (leaf 81000834017453136398098442) (leaf 81000834017453136196747268)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525)))) (.fork (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493))) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 1171471))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17043571204103) (leaf 43431850270727)) (.fork (leaf 43432789811215) (.fork (leaf 43432789794823) (leaf 43433863667727)))) (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175))))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 113810124955783)) (.fork (leaf 113811198828687) (.fork (leaf 120295719893927177397289094) (leaf 1187857)))) (.fork (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))) (.fork (leaf 79724190736521) (.fork (leaf 114908697059469) (leaf 114908697059465)))))) (.fork (.fork (.fork (.fork (leaf 97316510998665) (leaf 120899075936032527735685256)) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)))) (.fork (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801187861)) (.fork (leaf 83417800140907063963435012) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371656237074)))) (.fork (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))))) (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 117108525670533) (leaf 117110136348821)))) (.fork (.fork (leaf 117110136283269) (leaf 122108149311589196837830788)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447)))))) (.fork (.fork (.fork (.fork (leaf 30238247673863) (leaf 84023517438318590189256710)) (.fork (leaf 84023517546404981246148614) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))))) (.fork (.fork (.fork (leaf 118208171532423) (leaf 118209782210711)) (.fork (leaf 118209782145159) (.fork (leaf 122712686017380005652349062) (leaf 1253401)))) (.fork (.fork (leaf 13745439023113) (.fork (leaf 48929945346057) (leaf 48929945329673))) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))))))) (.fork (.fork (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 88520954929301) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))))) (.fork (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571)))) (.fork (.fork (leaf 6107144219) (.fork (leaf 2080595987) (leaf 2080595979))) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 6107127827)))))) (.fork (.fork (.fork (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 10537361547) (leaf 12550643867)))) (.fork (.fork (leaf 14698127515) (leaf 10671579283)) (.fork (leaf 14698143899) (.fork (leaf 12550627475) (leaf 14698111123))))) (.fork (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))) (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771))))) (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 122606352326811)) (.fork (leaf 87421577519247) (.fork (leaf 122606218076311) (leaf 105014032031887)))) (.fork (.fork (leaf 122606218076303) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661)))))) (.fork (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 106113677893785)))) (.fork (.fork (leaf 106113677893777) (leaf 106113677861009)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))))) (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 88253503491431971867082756) (.fork (leaf 88255274414894044026257412) (leaf 99517413499013)))) (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (.fork (leaf 126945623585576177102004386) (leaf 126945623549545180858433668))))) (.fork (.fork (.fork (leaf 126945623585573977877397636) (leaf 1368103)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120685952352403462) (leaf 100617059360903)))))) (.fork (.fork (.fork (.fork (leaf 127005875364007) (leaf 127005338427527)) (.fork (leaf 127005875298439) (.fork (leaf 127548389367904913555996806) (leaf 127550160291368085293949090)))) (.fork (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)) (.fork (leaf 22542605918217) (.fork (leaf 57727112241189) (leaf 57728185999397))))) (.fork (.fork (.fork (leaf 57728185999369) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964))))) (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 34637770743847)) (.fork (leaf 61026049810471) (.fork (leaf 61027123585067) (leaf 61027123585063)))) (.fork (.fork (leaf 131403384938639) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))))) (.fork (.fork (.fork (.fork (leaf 1450033) (leaf 62126769446959)) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929)))) (.fork (.fork (leaf 106114751783085) (leaf 106114751783057)) (.fork (leaf 106114751766673) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))))) (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 33538661834773) (leaf 64324987297813)))) (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 99517816152213) (leaf 131779851142528144019587220))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 34638307680295)))) (.fork (.fork (leaf 34638307680279) (leaf 34638307581975)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))))) (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (.fork (leaf 100617327796375) (leaf 135801968320663)))) (.fork (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581)))))) (.fork (.fork (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (leaf 94300641405253634983526424)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))))) (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (.fork (leaf 1564735) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)))))) (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 4362575929))))) (.fork (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 4362477601)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093)))))) (.fork (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042054213) (.fork (leaf 55530236715013) (leaf 55531042086981)))) (.fork (.fork (leaf 46734412128261) (leaf 55530505150469)) (.fork (leaf 97926681115943860034904130) (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900))))) (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (leaf 125907571875973) (.fork (leaf 117111747289221) (leaf 125908377182341))) (.fork (leaf 1630279) (.fork (leaf 43435608825863) (leaf 56629748359175))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98531217821732469624815622) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 118211393151111) (.fork (leaf 127008023044231) (leaf 137221566956385805480247430))))) (.fork (.fork (.fork (leaf 1646665) (leaf 48933166964805)) (.fork (leaf 57730333745221) (.fork (leaf 48933166948361) (leaf 57730333745161)))) (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))))) (.fork (.fork (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 128107132035271) (.fork (leaf 128106595147913) (leaf 128106595131529)))) (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))))) (.fork (.fork (.fork (leaf 50033081294923) (leaf 99740291233316286277107722)) (.fork (leaf 138430640403998419151503498) (.fork (leaf 138430640403999518663131274) (leaf 1679437)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 130306155323533))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708)))) (.fork (.fork (leaf 1695823) (leaf 61029271330891)) (.fork (leaf 52232104534031) (.fork (leaf 61028197556239) (leaf 61029271330887))))) (.fork (.fork (.fork (leaf 61029271330831) (leaf 100948774286038799349235726)) (.fork (leaf 114912858267791) (.fork (leaf 122609573945487) (leaf 131405666967695)))) (.fork (.fork (leaf 113813078204559) (.fork (leaf 131405532684431) (leaf 139639123456720932223631502))) (.fork (leaf 139639713815581685712470158) (.fork (leaf 1712209) (leaf 62128917192783)))))) (.fork (.fork (.fork (.fork (leaf 62128917192781) (leaf 62128917192777)) (.fork (leaf 62128917192721) (.fork (leaf 114912858317001) (leaf 114912858316945)))) (.fork (.fork (leaf 114912858284177) (leaf 114912724066449)) (.fork (leaf 140244250521373594172883144) (.fork (leaf 102158438020456222074355730) (leaf 1744981))))) (.fork (.fork (.fork (leaf 64327403610181) (leaf 64327135043605)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974726246480931749908) (leaf 134705007206611)))) (.fork (.fork (leaf 121510330785941) (.fork (leaf 134704470319301) (leaf 117112149942421))) (.fork (leaf 134704470319253) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 141453323896930263274913940) (.fork (leaf 135804116164807) (leaf 118211661586583)))) (.fork (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))))) (.fork (.fork (.fork (leaf 142057860602721072089448598) (leaf 1777753)) (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377)))) (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (.fork (leaf 103972048106303450790821912) (leaf 119311441764553)))))) (.fork (.fork (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033)))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 1794139))))) (.fork (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525))) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (.fork (leaf 139103053717709) (leaf 121510330736797)))) (.fork (.fork (leaf 139103053717661) (leaf 143871470702081848601313436)) (.fork (leaf 1826911) (.fork (leaf 69825498701903) (leaf 53332689936415))))) (.fork (.fork (.fork (leaf 69825498701855) (leaf 122609976598687)) (.fork (leaf 140202699579551) (.fork (leaf 144476007398866557538517150) (leaf 1843297)))) (.fork (.fork (leaf 53332690051161) (.fork (leaf 53332690051105) (leaf 53332690018385))) (.fork (leaf 53332555800657) (.fork (leaf 53332555800609) (leaf 106390194929471084095537232)))))) (.fork (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98)))) (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))))) (.fork (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 6913024035) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15369789603) (leaf 15772475619)) (.fork (leaf 16309346531) (.fork (leaf 15504007331) (leaf 15772442819)))) (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (leaf 1876069) (leaf 64328477483107)) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 59930162520133)))) (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)))))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681061) (leaf 134705544192197)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163))))) (.fork (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526567))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))) (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227529))))) (.fork (.fork (.fork (leaf 62129454227497) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 108807751456828358694338600)))) (.fork (.fork (leaf 136904835915977) (.fork (leaf 136904835899593) (leaf 147497805479605312215908520))) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))))) (.fork (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957)))) (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 139104127590605) (leaf 139104127590573))))) (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 1957999)))) (.fork (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (leaf 62129856700463) (.fork (leaf 140203773452495) (leaf 140203773452463)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 149311710749391465442230478) (leaf 149311710749391465442230446)) (.fork (leaf 149311194236051052899713198) (.fork (leaf 1974385) (leaf 62129856946281)))) (.fork (.fork (leaf 62129856913489) (leaf 62129722695761)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491))))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727329300565)))))) (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 112434528969722038816768052)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 2023543) (leaf 113039213253971786519593046))))) (.fork (.fork (.fork (leaf 113039213253971786519593014) (leaf 113039213253971786519461942)) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215)))) (.fork (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055))) (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 2039929))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528306077785) (leaf 66528305946681)) (.fork (leaf 66527500640313) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 136905775554793) (.fork (leaf 136905775554745) (leaf 136905775456441))))) (.fork (.fork (.fork (leaf 141303956283625) (leaf 152334099125940578825339096)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736)))) (.fork (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731)))))) (.fork (.fork (.fork (.fork (leaf 8389615707) (leaf 8389615675)) (.fork (leaf 8523833459) (.fork (leaf 8523833435) (leaf 8523833403)))) (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 8255135803) (.fork (leaf 17114833147) (leaf 16980599003))))) (.fork (.fork (.fork (leaf 17114816755) (leaf 17114816699)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))) (.fork (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 68727732019261)) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067180253)))) (.fork (.fork (leaf 153543024963568506460930236) (leaf 69827243532351)) (.fork (leaf 140204578889967) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))))) (.fork (.fork (.fork (leaf 141304358969537) (leaf 141304224751809)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019)))))) (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 4227333)) (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4227341)))) (.fork (.fork (leaf 4243725) (leaf 4292877)) (.fork (leaf 4227345) (.fork (leaf 4309265) (leaf 4342033))))) (.fork (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4276501) (.fork (leaf 4210967) (leaf 4260119)))) (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893)))) (.fork (.fork (leaf 4325661) (leaf 4210975)) (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4243749))))) (.fork (.fork (.fork (leaf 4210983) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4243755))) (.fork (leaf 4292907) (.fork (leaf 4227373) (leaf 4243757)))))) (.fork (.fork (.fork (.fork (leaf 4292909) (leaf 4358445)) (.fork (leaf 4210995) (.fork (leaf 4325683) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535))))) (.fork (.fork (.fork (leaf 4276537) (leaf 4211007)) (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260167) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4342089) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4227405) (leaf 4243789))))) (.fork (.fork (.fork (leaf 4292941) (leaf 4309325)) (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4292943) (leaf 4211027)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4227417)))))) (.fork (.fork (.fork (.fork (leaf 4260185) (leaf 4276569)) (.fork (leaf 4325721) (.fork (leaf 4227425) (leaf 4260193)))) (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4243811))))) (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4227433)))) (.fork (.fork (leaf 4260201) (.fork (leaf 4276585) (leaf 4227441))) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358513) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4276597) (leaf 4211063)))) (.fork (.fork (leaf 4260215) (leaf 4276599)) (.fork (leaf 4227449) (.fork (leaf 4276601) (leaf 4325753))))) (.fork (.fork (.fork (leaf 4358521) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4325757) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))))) (.fork (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4424069) (leaf 4440453)))) (.fork (.fork (leaf 4473221) (leaf 4505989)) (.fork (leaf 4407687) (.fork (leaf 4473223) (leaf 4505991))))) (.fork (.fork (.fork (leaf 4407695) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (leaf 4538769) (.fork (leaf 4424085) (leaf 4440469))) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4424089)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))))) (.fork (.fork (.fork (leaf 4489629) (leaf 4522397)) (.fork (leaf 4538781) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4407723)))))) (.fork (.fork (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4506029)))) (.fork (.fork (leaf 4555181) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731))))) (.fork (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4555189) (.fork (leaf 4407735) (leaf 4456887))) (.fork (leaf 4555191) (.fork (leaf 4424129) (leaf 4456897))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4407751) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4424141))))) (.fork (.fork (.fork (leaf 4440525) (leaf 4538829)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4424145)))) (.fork (.fork (leaf 4489681) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4473301) (.fork (leaf 4522453) (leaf 4538837)))))) (.fork (.fork (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4522455) (.fork (leaf 4538839) (leaf 4424157)))) (.fork (.fork (leaf 4440541) (leaf 4407775)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4456935)))) (.fork (.fork (leaf 4424169) (.fork (leaf 4456937) (leaf 4506089))) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456943) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))))) (.fork (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4522493)))) (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))))) (.fork (.fork (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))) (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))))) (.fork (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859)))) (.fork (.fork (leaf 13691347020) (leaf 745483)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187))))) (.fork (.fork (.fork (leaf 1925131) (leaf 1925259)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))))) (.fork (.fork (.fork (.fork (leaf 1335443) (leaf 11274616851)) (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876)))) (.fork (.fork (leaf 11677319187) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526))))) (.fork (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13691412556) (leaf 745491)) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195)))) (.fork (.fork (leaf 1925139) (leaf 1925267)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))))) (.fork (.fork (.fork (leaf 1990803) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536)))) (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776)))))) (.fork (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 10201292824)))) (.fork (.fork (leaf 14698086424) (leaf 15771828248)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11274616867))))) (.fork (.fork (.fork (leaf 11275624488) (leaf 11543085091)) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678)))) (.fork (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 745507) (leaf 1794083))))) (.fork (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 1925155) (.fork (leaf 1925283) (leaf 942115)))) (.fork (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016)))))) (.fork (.fork (.fork (.fork (leaf 100066832859176) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))) (.fork (.fork (leaf 109962437656616) (leaf 112161460944936)) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 15771959336))))) (.fork (.fork (.fork (leaf 11275231272) (leaf 16308830248)) (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 100067101294636)))) (.fork (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 112161729380396)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11543470124) (leaf 14698250284)) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 16308863020)))) (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))))) (.fork (.fork (.fork (leaf 112161863598126) (leaf 15772008494)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 100067638165556)))) (.fork (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316)))))) (.fork (.fork (.fork (.fork (leaf 12080341044) (leaf 14698315828)) (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564)))) (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))))) (.fork (.fork (.fork (leaf 112162400469046) (leaf 12214558774)) (.fork (leaf 14698332214) (.fork (leaf 15772074038) (leaf 12214755382)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499))) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13423304776) (leaf 13690830907)) (.fork (leaf 13691740236) (.fork (leaf 1794107) (leaf 1531995)))) (.fork (.fork (leaf 1925179) (leaf 1925307)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))))) (.fork (.fork (.fork (leaf 1990843) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))) (.fork (leaf 1794243) (.fork (leaf 1925187) (leaf 1925315)))))) (.fork (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 13422518344)))) (.fork (.fork (leaf 14698479688) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 13690953804))))) (.fork (.fork (.fork (leaf 14698512460) (leaf 15772254284)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 1925211)))) (.fork (.fork (leaf 1925339) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 1925235))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27410bd6835b4187e220904af8bea448d20b250b9282e242ea63a6985948a9a63ff6160704dd829ec1a2e09171a48491a63cfa176b1c388262c16461f5b0afe4bea610021e7d0adc826e4575315fd05c088ea615b6084b0fc54b6a63d760bbb04dd85eec3ff61627060b85c5c1652097d1d48898442b660d43048e82d3279530b0b04094b2a61802086505328257c133e3b29046082eec585237298bdd85c5c4c213b2984448f0242e5133298400879f417020a8b0fc585a2c10960a4b065582b6c3fc215fd0bec827e24c5309491d14c5c24111231009914c341c18f63ff104604b0a617661ebb05dd8ea44137617bb04e98305c2e2e15f30529856ca779308a30afe4af26180208a9065c8b124729232c906a2825e4170e178704dd876ec3ff615bb048382ca47ee217289964c25f466c20c6f0f81859144312086505328257c133e23490ffd8581c13760a7b068b8245c47112349860082ca42e521ea5044489a427293314919b08d60262930c0106a2825e4170e178704dd876ec3ff615bb1124c5ca478930c8904604b1261802097d0f3082ca43ff6160704dd829ec16ce0d17048b87c0c4712338986a28988247130c6f0b228862414ca099f1ac0898441aa615b290c4c30043cfa097d14f88788c164608a30551857f42eb61f5b0b458262c2dd6176b049d8275410b2178f0bae8d7c464121e6106b082ca43ff60a070b03826ec10f60a7b05b38345c1a4e09170f8189844169a0d430ad94c82657e222099f988f0263ff6160704dd829ec1a2e0917130882f4c13653ff1845482ca42e520949058485ba257e3095f06bc82c94170e0b8912484d7c617c6091f043c8f04253e339d10bc7895c419f616fb04dd85eec3d761e0706038d3c245e30af904028b3c640220aaa9a78c5974180208a9059485ca43cc23f71846082c246ee30d490b7449dc63df22151057c4adc63cfa0b631f808c9843bb617d91470495c63f5a3cd11a1887be415f215d91bd888e4410020d6d061f8cd441942387105928257c10f226209c38c2dac2ed6168b04c58776c3eb621a09bd8c25f47a620d6d061f8dcc413de165d19b087c0c18022cb10460827d417c6091f1358832242e5126b18ffd8201c13761dbb0f03879ec78412cb18f5d856ec13761dbb0ffd85e1c1af23f318fa485974165137318f3e8fc042fb22b318eed8ccc62d16175b14e04f4c61152097106b88e6442f2215bb05dd876ec2f7617870683825e42e6216e90ae882744187e2c5104f74d0c63cfa0cab0b5585a2c1716175b0bed82c4c13c615fd0b318798c187e09ef1ee8c35b45ba31dd106b84d74612da08b104b84e7461002085904ea85bac13d6168b05c582a2c2d561ef91968c23843dc20b809e68c30043e420a6104b8835b4187e3351057c832ac2d56168b05c585d6c2fb621a099a8c20047ca221a10bad82b6c2d16084b065587e2c44a121518f6082e027ca308010eed85f6c2d160b8b054585aac44a30b810f6087be258a30b6318088fc0248a31f4905944e146111217290b908201c7f231dbb0f3d4be462d16165a9bc8c5a2c2f16175b0fed8868267230d49059448e4673220d5d1b404b6462bd60b130bc587f6a73230c0104b8835c414c208c11748c5b44682209ee9348c230475231ebb05dd826ec2f760c170b8b8d2464c2209b29248cd684165138919308856ca512320e10f3e4c24619c209e105c04fc46137617bb068b8209c76232611045a4ac463cfa16eb0f7585a2c1316175b04a587eac2bfa17510f31858127c231fdb1708c27542f1615ea9308c2ecc1916088b0af94c8465c021f669108c26ec19f53c1184af87d4c2e4934118bc887b447dc23ea09408c776c162530119e30858124023098b0fd54ff8610861f0297f0c5eec3ecd37e18454833ec15f609bb0edd8781c2c8e16e9044a824124bc30abd06cc4e78611821f0318f0c31ec14f60ce69f70c30fc17b60b6304c587eac2c092ae18f81833ec45c309bb05b34f38611520c710fc28274471c30a550b744a3862bfa30e18b4585d6a41c3175b12d04fd861516168b05254dd86100a0c0505b185d4256c315c10ba84cd86180208a905b387d9c19ce09bb0bdd829ec19f61ffb0683831ec11820b290b948788467413261860282c4c78c31fab04c582f6a68c30c01045482d9c3ece0ce704dd85eec14f60cfb0ffd8341c18f6302099d0c2c244f8123a18ba482ca27b43172905b38d68613761ffa92d0c578c2bf939a184dd8781a53430b2918d0c79242dd121a19090879f27d4316d10f68827bc187e0a451f804aa8610021e7d0fc685e3461420cc305c0859d42bf928a18f368cc0261431e7d054587e2c2d16084b060d8776c15b6178d05898330c3d0615fc9a90c79f43f1a178d053a8330c2bf9212185898f88613c616630afe4d8861a62262185f18247a744309bb0f5d4a8863cfa09230b91857f2784308a90b6885c8418e20b090b9885ba260430b290b9482304161216d113e0c5ba415320c7095e0c7ca43b6608dd066e831f25b830b290b94835243e1216e894e0c278c2bf931c19d8085e34153a1f749760c7ca43b66097306b9831a255831f290f3f87f7c18d13cc184be8590c3e7134c18400879f4156a16b50aef832fc68023b010b458306a4e830c0118a085ca4180e0a070bdd821ec2df60d2706b8824843e99314186008788416422e4186b88f6043e9926418454835c412e215d11120c24c42dd13c41860089e0416520c07050385eec10f616fb0693825c42cc2174c93c0c300418c2096119c0c25c42e9a3d818b7d8b6062f7609269ac0c25f42b4609a30f814a60618020cfb0ffd825c418c20b289b40c7aec177609bb0bdd833ec3ff60d07059485ca411520d7104b883064153216e89f80c21b416c60b129b80c35b419ea1f4c9d80c31b42d460b8c9980c30041152097106b882cc43e6239018f6885744620308c11080c5ba417762e018bdd8341a6c03097d05d982e8c10c60d05050f4880618d20d8b1600c2e2c18553401840087ca415161fcb05c0826fc18d1) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x298104dd8781c2dd226410f2485bec165217bb06034fad61a8a1f6f064f8cad43c462ab5847a87d32656b33f90eed82f6c2fb61fdb0b458262c1716178b053582dac3f5616ab0af58a0d413761ffb0b9482ca417122e350eec8305414ca0af904028321413a92e358ba2888d46d721e95055c82194164922358f9082d242dbe1e95055c8219447d1283596ea8c0d611ea0d4c901ac3004115216270693826ec10f61ebb0f038281c534208c096eacf254180135d59a8a89756480a0a8a9ceac7d342e5231d586938875610f60a069f6ac21644eaa2b55156a8ce143edd2ad5847a88a142cb21e07138c826ec2c4e1f270416877742cfa0c9d0486835326eab1e9d150a49d56632a335515aac7744143d33558f688d5543ede2d558f32889126aab1f2904548788c2ba21f6f0f328dee42eb608db0b4582e2c4a4a095d0f35830ac2c4e0d271a4a826ec10f617350f038785c2b6616e905c982d4c3c320a5f063487764142a0bf105e2496562c4e3a2104604a6563d3a361498cac7744143e1f6f138a82a2c3f16168b04258776c15b639849e4ac7aec121a08c09a4ac30042c4e092704dd85eec3d761e070b7d8990411812715996882002762b276516728c852662b0c69118acb00411b53d158531857f25a2b1e250fa24d45610021f610b7082e02522b08a70edd8789a422b31a104604f85613761f26970ace68445093615854585a2c2cb62a158bee859f2642b08f5051687c9c114e09bb0edd87aec3c0e0afb04038789c43ca0d4f1142835c4100225250f1187dbc3dc208e105c082d1415162405050f4879611520d5d06a68ab944dcb0a590f2c85ba255cb0c01059485ca412c23c489672c78d4126a0d71057d876ec114e2a849072c33944cc93f6585a28287c730a1f6e93b2cb19455093b658ba482434163933658edd8201a46cb08010f4e830a4105208090bc482e0252cb165b0b4585d6c6f723a249732c20a46ccb0b8b0ee5499962eba0d591e208ac1264cb0d5b1132c5e2c3fb633f89632c22a43e4e08a704dd876ec3c0e0afb04038789c450a0d710f1a82d14143e1f6f1e52878642dd23ea50b4585d6c6f7236a51e224fa963bb62ca519fc4da963cca0a6506a78297c2eba22a58b8485ca2794b34a51652c788c4a4934a58f94822a467f21ddb0b4587f2c788a0c690f32821943dd20d4f0b6f85ba42eba094905944d49614aa17849292c23d412ba1f4c9492c31a43f220b809092c5d845d893e25860082c443c2208c09312c2a2412513a258f3e8256c1ab60b8b0bc585aac3fb61ef904fc82c4c604b0ac31012c260c2bf93fc58f4e87f742cf937c5840087ca42eb608db056d85a2c1716084b05a5830ac3f1615b10ed88214414a22bb89762c30043e5217110b08834441a9e1f6f0460821643cca1ebb0add826ec3b760987052387c9c168e3185050f8aa1410e20bb1138c87864448a37b90bad8236c2d160b8b0b75830ac18d21e1504ea85a542f0a30789122c9014788b08010f3e82a2c2eb633f90bed82e2c2d5609f90f7c82f642fb20b8115c2c76e42bf933858b2d8356c2d16178b0bad87f6c730b37b919fc4a6163d3a167c98c2c7744168a0b050b8282c54117126858634877c418512a85847a828b2650b1ee9063448a161152165904ac85ba2690b0c01067d82bec13761dbb0f5d8229c11823705857a87b4414593b058f7485ba2560b0c011b4089d0411813d058f9485d6c11b6168b05c5828ac18562205063483544103136058f82830d416093a0594e0879f2540b16a30fb74c816107a167c9102c7ca42f321f9906344d0163f9624058b458e0163bb633f89402c7ca464c21e050efc87a54172a1f4506348afe613d209c499fcc358c162523f9840089be42d160a8b157c82e043cc60ae110fcc2c4c13f217db1b7cc2e2c2d5526f984008b5e43cf92af98400879f41516175b05c0857f415c21db90ffa87be4155616ab04d58262c1716084b0bf585f6c12363f0118e04b5e619561ddb04fc82be416260ae105618798c57512e7985d08ec026cf30c150eec8c9e413a92a798b0c85ba264f316eb04f585a2c1716175b0b558dee415f128798b2287dba60f30be3064f481e62d1616ea9fdcc31f45f731f3d06344dee63cfa0b231de44eee613161f1a95dcc31a410620b8091dccbe442eb53db98b2d8de441ab535b98b8a858624b730b8b0b9d4e6e640221e0494dcc5874183931b985c58256a43730af90550827e25d7308950b824dae6180208a9052f898a42dbd32b98600822a412fa0bb30b4987a4c1b261e5f04ef8dce4165226290b944dce618021ffb04038581c13761dbb053d87aec2d8e0917046085acc1112163506124f8e63ff609bb05b38d6024c7332111ac04e8e618f62a39853d8339c6b012239860087ca43b6616e50f72827942bca09d70eeb823dc15ee17cf04178577c3bbe093f059f85cfc3ce62bc9100c8788c18de1645118c8936410ca095f1ac082d9c3ece0ce704dd85eec14f61ffb1914493661802097d106c8da64165120d98600822a412fa0b890fd68fa642e52209904dd833ec148e0c890460856ec17760c7b0edd85eec14f60b4706838339c3e0608430b218914412be0be3048f835146d020d6d061f8e1c4164a2ae90adc82a642f622b710b74827bc143208849accc2a2c3f16168b04258776c15b621a09f4cc300412fa36998ffd8201c13761dbb0f5d82d9c3cf608c10f818ba442c860a43158c85c8241330c01045487aec3c0e3f70938cc3004720208a8958cc30043d763c48918ccd88467123518968cc2a2c17013519970c829342e920b2905b087fec13760b7a970cc300412fa298104b8826ec2df60b670bdd87c0c180e0927052182ca412c20d4c900cccfa471d13fe985d9898442b6609b305298afa613a615f299f4c87a4474123e9840082c9416d6176b0b458262c19561e8b13b8487a63ff609bb05bd8d8842e92090d05b04aba6157215b9048f8adc41a8a09ef0f718f38271d30c0104be8ce2466c21f0306378220c2c8a2ca916d4823041982) (ReplayFast.packedGroup 6 0x2d4c98d1c2ecc3cb60d5b04c585e2c3e360abb0fed8a6343be6083d0bc88db7418e20815067d87bec1376087b068b8309c60052723860087aec2d0e0d9904648e0b42da208c09a91ca6544e2a29649c91c300412fa37010fa685d343e060af5068682302744709bb04334a88e2ba61f029911c20043e521db31086822b418d208d1063e82c642c6217dd05058275417020b75053287de43cca08f90f04830826b871e0d0f814970e6d9a0d269ce1cdee44a86175b046d82b6c2d160b8b042582d2c18561f8b14a148b0e12fa0bb30b138349c1376087b05b38345c3c2e37430f814bd0e56861f289ba1c57cc4c2216d304d94ad0e1462210d063448d0e13760d169ea1c7c8c1a4615fc9aa1c76ec114d25439bdc88ea46a29294392c1856c262870c0105d987aec10ce0d170460857cc121a08c90f698227278870bb305b387d9c137617bb060b85c5c5f052043847a82d327f070c0719c84be0e4c2215f30f69826ca77070c591d068776c2d160a8b0fe58d4544b07250d0ed84e60e12fa0bb30b098768c13860bc30ae187e142d6616551941c594c2be522838ee88b332790715b31641c254c3e0534838ae9826ca490709bb0bdd833ec1a0e3a029041c79f464ba09cd04f182a0c2bf93b0385a585c6c1362165104f18784c751935038b298940e2c7a090a9c81c2cf418f929038b0987af419f61ea71701c2db41ae13603853e87cf44c793a039142831c410ba3fdd1afe8bff45006168b0eed8c8f25007313d04544c00e2be626110b2a822d25ffb08a9046d82e2c18562ac10f7485ba42e620be30f8f4d7f63e5208a90f0c832a43e7a16e9044a8dbf25dfb2c3d0ffd4dbf64afa1ddb0bed85a2c17160d2b0ff58346c2d36175b0b5583334195a09e317be4fdf615a61e3297bec2004101a2ddd0b50876841742089906aa82d543df2096e92bec200418021db3191e85d6c3eb608db066d85a2c13160b8b0bc58232c13961e6b0b2d82cac10361e9b058d859ac18fa0ccd0eee85f742fe60a0b0405832b417c609e31a1e87c7c149e0d310406828042d421da1044c8355416aa099505e482c4c3ebe1f450af8834243c46176505e9858642b8a3a91044385764118217bb0afa825ec2e413d3d8ae38b4f63b8e09bb0edd85f1c162e3b10989ec2f8c3f961f1f156085cc47609263d8eed8b3742d16340c991ecb774741a164504b74b0f6137615c69a1ec33943e121729141ec5864100e1dbb0f834ff763daa22050fe5830ac2d160b8b0eed8236c741a2ddd9bdc825ba6bbb0c690f9e829f273bb08a90ee88274411fe0a3f0b744bb76450a3dd09b6ec79f414c6385d05894ab76107a2cdc996ec881414f922dd8b318ed7279bb0ac105a84b3763bb61fdb0b4585e2c3f960d5b1102859f27ebb1f35114282acc4ebb26cd0f034ed763e460b1295aec33242b49335d8b458272a46bb09d10b744f57610021e7d0eed85f6c2d160b8b054585d6c2c360b810afe833841a461ff50bc64c9762cb60d2d063e4f1763cfa09e3041e857f470bb0c830b054a176544217230bad85a2c17d6171b0b2d827342cfa169d0bba48e7618022ded1e4e8574c752208c10b688ea7413760cfb060b831c44d3b1f3504d94ea763c0e0d171142898446ad93c9d8600825f45c3a09bb0f5d8781c16ce0d17046088a143e0626110b68834e418e2382d057d85bec112a1dbb0bdd8591c2c2e08850f21856ca5c3b0c01067d8305c57da08c10b68831c43e6a17d51142826cc120e0d0705e9876ec2f76178705a38205c3ece27ac95f6c2eec18f617bb053d8cab25bdb0935069a877542eca0c011ab68c3b413760cfb060b831c42da208c10add831ec3b760a7b0bc382d1c102e0ce713d64c3b618021ebb05c38351c16ce1fe7046085b4418e216fb0bdd8585c4f59356d8600878342ba6326d04dd87aec118216d1063887bd42df62d8105a64c9b618020cfb0b138305c18e20b4d065985b44118215ed0add834743b760c6693d6c25f4176616130f81835e43f0a081305858254c196539ad85e68a6b677721e5a98d6c2304435b1ebb05dd831ec137617bb053d8305c655b17170673898b2795b0c01053785dbc3ede0d57053b879bc19de08cf04b7858441a2208c11596c7aec17760c7b04dd85eec14f60c170b8b8339c14ba262c9096ca884173a175b17c8859f24c5b097d05d98ea444c2215d30f69856cc685b1f031216c294c2be5382d845482ecc2c261e070b4382e1c1a8e1fe7068b85ba4450a2611052a831c41b3216fb066485eec1af216170fc28f2a4136536cd843d8785a4d9b09bb060b4eb362f4a0ce5047285a3c699a1fae9666c8a1418e134cd85f882f22499b177504768582a519b1dbb0b234c3363cfa0d230f91857f42eb6168b0b2d8784c6499334d8405859f2469b0d7f06b68a0325a9b0c7d0f9e834b4179a171b0f8d8326c2d16098b0bc587f2c13b616bb1f864c9363cfa1f230afe85d6c2d16171b041e8a1362cfa0a8d1026c31f41a5a09cc97c6c7ca43f96083d063e87cf41a5a0c6904e682fa41936160b0bc585aea531b1e7d04f18784c2bfa0a83041e85f324d1b083d063e4ea363e521e7d0f9e834b418d20c2b05c58236c2bfa0a83041e82732411b091506024fc363e520c691a0683454661a167c9586c5e4c2f39330d8f3e8784c2c160833064187a8a4a1b08010f94830c4146229249086c22b47c1b0a3d063e4b8363e96084b041d8e8363cfa2a0d85898278c7a29220d8f94859f4581b1de906144d0363e521fcb051e831a2501b21251d8a85e445dea1e35049a8f7d44e32348504b885cc460f13df5860085e043f3a3495181a830042cc22dd51108825c25deb3ed506a78fdd4440a1fcb0615877442d160b8b050f8776c11b633f91fb28788c4cc93f758600822a42cba3075050f82f442fa22e75052c85ba43c0e0d0704dd85eec2c4e0bbb133a823025ceb20351d3a899d6121a30349d3ac3004115208c10f5d82eec137617bb0ffd8341c50eb377105944c1d6180208a906ac87b442ba220351f5a8da041182))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39cb0afe85dc419e21e750fc985bb272f70801060087ca43cfa1db30b8987c4c19260a930f5b82c3c3e1e15af0f9f831fc17fe1fff05bf82d3c5d820b8105f48354413d20ce50f90877142c3e16ed0b2f85c441ab20b451a3085ed46b0221ad0460878e470a126bb8f3e876cc2f3a28bb0f898224c3c652cbb8400879f4156a1eb504e64a2ee10023f3b0f94482ee1a5a0bcc9f9dcec2c16e217710fb8823c42f2e17b7067b827dc141e090f0b8785c04155220db05fb484ee3e523c3b0ed94b8ee10021f290ed9878041a022bdb1a1d8f0ee2dca1ee504ea4d0ee3e521e7d0ed98ec2c18d21f130449879443c6617cd04ba85e7257b708010f9487d5453b60c690f28820643f8217cc94edc20043cfa0b3f0afe835d42f9a1dc10fc1830cc65b71f6d0bce48b6e100209cd05e082f3269b70d170af94936e10021f29044885a44179920db900d8a66c12c63b9b1ab982c4c70e21ddb05ed85f6c2d16098b05c5822ac3c760abb0b258316c2e76179d04f18b2ac2f261e330b0582b4c12aa0b2505f182ee413f2305b8f5887f8240b7097d05b385b9c3e061e0d0b114ee6e3cfa09e3165585c8c1506179d042d8262c3e36370a94cdc258c563609e30f3e8b2ac2d060b8305898e1c43bb60bdb0bed85a2c13160b8b0f1d82aec18b6173b0b0585e7412aa1e33059282b4a56371e7d04f18b2ac2d060b830bc18c5cc16262e0d05ed8262c12961f2b0f8d82aec2f9a09cd0b0582cb42c2a091505a8828e416f215b0940dc56e43d721794900dc9cac3be609631df58d8ac67953beb85d98d3ac3c463581058982d9c3ece0bdb04dd85eec13160c170b8b825ac4c2215f30f698b3ac1aee08e51e75c2d4c2d652ceb8b0a8271269d71df304b18d5ac2eca08e50bbb835dc18ee16150adc827145956096b11b5c228c13160bdb05894d5ae435a3c4304f1830041152097d16558220c495629d3116187c0c16261e0d0ae982f6c2fb6098b05c585b6c3b960bc90bb082d342f6a1ef50fc182304172608530f59835dc182e0a1704dd876ec3e8e086718a185b1c113a0d1d0b7482b243bda22ab8b8a8f2ae198a0c249655c79f451c22dca9255c79f4150608a3102682f8c2e360bb90b45822aa4e57096319e58d8ac7a5608a3063b4f4ae6ae60b13057c85f6c1716164b0ee582f243d6208109715c2b241139362b8f3e85a0c17061783058982f6c2fb6098b05c58252c3e561f1b055d8772c2f9a160b05e485854122a3dcb051c4cf2e3cfa333116e54f72e3bc20b5096e5c2fac2e362d7292e5cdee418ed39cb8400879f4640a0c9d1d858e6cc2eb21f59066c824043efa0afd1ec58dd54173a0d9d1fa5879943d46083d1dc54fd2e107a0c7d0b9e87cf47a96168b05f585c6c6b153d4b8f9487f2c16d60ceb0f1d831a43ea60963068a8ee2c3d46344b04c582aac3dd60cf904ea8572446e5344b8f94825ac2fd61f1b051d82aec2eea160b0be68afe418a53b8b84ed8262c2fd61f1b1ac54f62e45160aa30fa74d62e2eea370a92c5c7f8419f1398b85d987aec177609bb0bdd8305c2e2e15f313088ec4a5517261111a187fea45171f4f0b5187db42f3a085b04c585fac3e3617751b85826f44d19370b84b1881324e173c0906944ec2e10021e7d1ab98adcc72162e730bac87d6466e5390b8bd2835545ce608010f3e85d643eb20cd90fe787cbc155e09af0f8082bf4701609650fa74e02e40161e650fa74c02e17c616ce9005c7ca4191e3af30654830f418fa173d1f798258c16261ddb0b4585b2c16d61e3b062487d4c15493ef38ee787d2417a622f30fa74ebce3e520c690f9e89a3245e716f9053285d84139e0a8905a9834a461e71ffb0b03826ec14f60d17048b8edce4c2216b295b9c85cc3f953373857c87d3a46e708a505f185e525ae7177510264d5ce2d56257385c585f6c52e7096305894c5ce2eb621738b458258c50212e738f948258c107a0b13063e8776c17b61f3d0b458262c3f96175b0f8d82aec18d20d150b05879f413c615fd06c1881326767080104fc82be4154235b38af082e024b67271504fc4e6ce10021f2918668d4cc6f720b23045185d6c2d160beb0b8d832ec3c263205041e831f464ba204d1d4682f3417820be912664dcce16c60be30efc820f4122a0c7d0b0283544751935338f3e8278c3c262a33122982a0c190639a30b4585c6c107a204c9519c20045442175b0b4585c6c107a2d4d192e881341782285c9019c300411520af10b78834a43b6d3bd3860a8301257a7221106384cf4e2f3a1f531b29886b445a629d31ab14e74e12a20a0494e9c25f43c0e0d070583826ec2f760a7b060b87d9c112e35a29169c200418021fd106988230419821ef505c085e241132095506aa82654180a086f0fa282ebc17a615c50b6887ebc16a609890f1c87acc2e423f91050b4d94e100217a50bb2821bc132a1f8906528226413420bb89229c79f42bfa1ea30bad85a2c3db53f938f068574c129a1f1d0af6832ca572708a904be82ecc2c261f850bc2835e417f21dfd0611822e4196616530571857cc110a1f0b04e882af42dd13c9385a687af412a615b30f598322c2c3a0d3d17894fc4e3e1615f29789c254c2fd937138b298305c2b653b138b29856ca56271ed30af94cc4e16ce3c4304dd8322c182e09b29289c225c14f60b069489c2ecc3c0e0b0704dd829ec182e08971d09cca0c19652a1385a482ca26427228504e8831c2782708010f94879f413c61e1316718596c3cb60d5b0b458262c2f160a8b0fe5834ac2eb61f1b055d85d2c3fb615fd14c6820f418a2250d0b288db74170215b106348ea3412aa0ca1044c4b38e3cfa30e30afe82a0c190633a29871c5d6c11b6168b05c5830ac5e863b0313464ad8e11da177499b1c30044e463a9d0bc08c50a6ac71e7d1c3185d6c2d160beb0b8d8596c1976083d063e881342cfa325d1d4682a0c179a0d150f288933270c71e7d1bdc857f42ede0a6f0bd782a0c1906228518d18ce8e7346168b0b8d820f4410535a38f818968e4c2234829cd1cbe34107a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23d704468c47c58ae0ce51ff74c47e3cfa3a1f0b7e87bf4156e2aef05a74e87e7fde301f165d87c6c13161e5b05ed859f416261e8d19f74c07e43de0c57141b4ffbe191e15b70fcb85e3c3c9e084f1e1b4cfbe10021e7d055a85ad459761f1b04c58286c7602166e90f7c20043e522aef04488936c626e3a069577c8fdc2f22344f17e78bebc15ca1dd7047b82bdc3bbe163f11b787f6c2f160d5b0b3e83274559e316e91b7c79f4162622dd18078348c51c1396f8bdd8341c2dd1316f9627831bc3fb6178b0af5884ec14ca086504cf8257c15121f49069487fec2c0e09bb053d8345c122e3d4e97d7c20043e522c4f05ed87f6c1316178b04a58356c2cfa0c9d1d2782dc42f2e0cf704fb8283c121e170f0f0082aa43be6212f06ac8ef3c5a5e0d4505f1825da515f097d05d98584c3fce0d1704cb857cc3da61f0b04e18284a465f379711d08a8da5a5f0bb30b0987af4520609bb068b8e0ba425f0b9305a988c1c2c2a0d769317c2ecc16ce1f6704dd85eec182e171713088a4dc2be5382f9308857cc3da616b312078585a5f9f17b70417822bc786d3bcf860087ac414220911125b82d44118215d3048a87aec1776230704dd85eec17260c170b8b8edca559f0c0105088244411821ebb05dd826ec2f760c170b8b8b13c3fb6178b0af58356c5782167d064e8f0dc7a9f093f0b9f831bc42762611053282194133e095f05a982f4c2d65264f8b51831ba749f2c4f0fed85e2c1ab62bc11e1b4b13e619a0b129a27c76cc12e60d730f5b82c3c3e1e15af0f9f831fc17fe3f0f195b83004115216130f5e82c4c7fee1ee906a88587c168a0d5905088244411821ebb05dd826ec2f760cfb0f538341c16da16e90f3885cc4411f0be3054f4fc3e10020c010b0987af411de16a305898776c59ba3ff70b45832743ca20d5105458587c17020b4506ac8a40c3e4209bb0f5d823041912172906038903e2f7616fb04d38b80a601f171b0b2d8a1327fef1f290eed87f6c2d16178b0fe58356c7f7123f78ed98c4dc6c6e097306b982c3c14e622b712bb87d54556e1ddb05ed85f6c3fb62cdd0b458262c1716178b0fe587cac3e3616ab06ad85f3418fa0c75054685a343e7a2ec10f0a828542c7209f90477495de6d6e0c7d0f9e8e9dc18ea17cd0f8d8262c17b62ab69d3bc20043e5208ef0b5182c4c3bb60bdb0bed87f6c2d16098b05c585e2c15161fcb06758332c2c5616ab0af582e0418d2081905708242414ca09d50f7c8fade137216b90bca4dade1ab6178b0fed8aade162632b78b51823ba456f0a9d0fda859f4535a17cc925bc30041766161305088244411821ebb05dd886b4137617bb04f38305c2e2e1da31308857cc12a629378f6985aca626f22dd043a82f6c777217cc9b1bcac1c740e3a37905d831f2546f0c0110d68de5c44913c37921b8ac1c73953437921382f32486f1f231c1bcf6e47395283785db85f3c2e5e1eaf1ce58356c2f161fdb058985a8c3e9d23d78400879f454ae0d810bac87d6418ae0bb70be787f3c2e5e1f2f055787abc135e09010f80878bc191e39cb0f2d8256c1ab6098b05c585e2c1576164b0b5587f6c16261e2306728d55c3e9d2d578bb682bb26aaf175d1d2b87d5410ca160b0ee782e4c6f2e0d590b888fcc274af305b067c4a95e440e1e2316938d15a78af0ce50b474b15e19ca0b4e9a2bc76cc3f6639969c2bc2d4c151237970b944815e132a09d49fcbc56cc4eba16e89bcbc7fec2c0e09bb053d8345c122e38909ecbc776477a52d979a8a856c26b2f1e1506a885812732f2d17049182a8c2e4634971583859f42d3a3a978f3e8e81c2bfa2cab0bad8981c45b534978400879f4156a17d70f7b8577c137e2cbb0b8d87c6c2d16098b0f2d859f4106639a2968bce59c57820c7d0b3e82cf42e7a0c9d17f38a05c59761f1b04c58216c65b532178b138305c112e0b4d130882474136538178bdd85bea502f37b9180bc5d6c2d161f9b196d4bf9e3cfa25e71b73884ec3dd6098b0f8d8813413c60a8312294979e3cfa177d067e8b2ec3d461f1b04c58276a6dcf2ae7051b82fdc73652ae7840087ca47ace0b710bb887dc411e20ba90bcb85edc19ee09f705078243c2e1e1e010b8082aa43eda20da9eb3c2004739616010fb68ee6a72cf1e7d0b2d8796c12b60d5b05ad85a2c13160b8b0bc58212c2d961fcb0695822ac14d60b6b0f1d8252c3e360abb0b2585d2c3fb61deb126d8b2ec42762b0705f18778c13c608a30541827342f9a08cd0b96834b46dba0955068a85854122a30a7040082d44782615b10b8083042614f08010f94828043c020bb9063485d1411321f530b92829227a4f176d0b764b49e10021e7d0bd287d54528e16010f0083404704e222706ba8228c19060c6f1e834889e3cfa3a07116d8ccc464b924279ddc82f6a704f1e7d0ed985c4c1ae61f3f05ff87ffc16fa08fd05bf82d3c730e175d0fb682004650e098b0415858ac3b561fab0f8d8b31c18fa204d0f9e82f043f82081917604b31e12b60b8b0aed87a8c14ca08650fbc82f8c2cbe1edf054f877e415121f951ce985c441ab20d450b0f8ba1c2e5129478400879f43eda328704c587a2c2fd61f1b0fad82aec49b62cbb1d4385c4c3d6e0b0f0f87856bc3e7e0c7f05ff87ffc16fa08fd05bf82d3c1702177506ae87c84530e398784b2823ba530f204d04ad82e2c2bb634869743c2c543ff63f1106034ea1e3cfa385d1d024ca1e10b61e5b0b3e828cc2f3934878f51886b414ca08651f128597c3dbe2f078600886b4640e088904604ac1e3cfa330799988596a460f2e0705ed4f41e620e09cd0f8d8262c3cb62bc11a994c41e119a39b30f2d8b81e13160abb0b054981e2d16325c9d03c79f46662171a9903c7d244e15220785898776c17b617db0fed85a2c13160b8b0bc582a2c3f96175b0b15825ac3e36179b0b6d82aec18b6173b0af58356c57820c7d0b3e82cf42e7a1f3d064e8936c13c62e3b165d8c3ec3eaa1f6d0bce830cc2c1528fb85878bb0261f7213b105d85e4410021f290f3e89aec72f6) (ReplayFast.packedGroup 6 0xbeb0b8d87b6c18760cbb05d58582c6dba330d0efc8314c2eea3d9731a053c46d6227b1138888575c166e5d10bd88c33dc141e5d10b588c7ca43cfa1db3046e8337415ba61c10fde57446d9025910b688c79f449b60c9b1d0385e2c190616bb0b0556446e22215b7067295842e2231f29063487f2c18562b730b4582e2c197608db1e2e5584610021f2905b887dc411e217970bdb827dc3c0215b723f082fdc2e22175d041e97f843c46245eb208de04444121776bc08c278c18ee37b9045187d6c48d2098b0f929ff8612761f52aff0c2c4c460e1df305c9898bc6b02232ea3f0c2234cbc2083d25f05af867a861e7ca5f0d4f84e7c316a3063b54f8618020b13118382e4c3cba21ad11979d78612220a110460597863c460b131c388f6e417b6098b04a587c6c16ba083d0fde82cf4460e1df305c9882ec2f223bcf169785cd417aa0d451457826ec3ff60c17059485acc3e9217530f9285ddaa9c308010f948c37c71fe54610f408260416e217710fb8823c4175217a90fd485e5c2f6e0cf704fb8283c121e170f0f0085c0415527960a9b0c5e9418ee083d3b30832743d3a0d9d05fb9b184560e08a31edc5e586d2c259618f32831dad2c34661186682fdc107a7661064e87a7418ee6c6104518ac1aecc31fc90b3e9998663721dcaa330c2c4c7b7217db1a9f82e2c10ba1dcb0fe48367466be083d3630c31f4167a173d106d5518610021f290f3e90f04195216a90f54826a43dd20c3d2cd0836042eb20cd9048087df473961e5b06ad8262c2f160d150fed98e84162553a18408830a2c7431fd336d087d3afb4317f105f88314adb431e650b5187db4689555a18bd282394139e0bf104e2566869d421e7d1ce58f0dc560e3db905418320c11460d151e8353a863cfa0bb3065a820dc2bee162f05ef856fc2f7e087f0bbe833f4c0022cbb1a9f8c81418fa171b0f8d8226c19360a9b064e82e741b3a0b3d0b458262c1716178b0425832fc3f9615ab0f758276c17b6163b049585aec18d60b130ef98fc341a2a1e230f7182f8c3cca160b04ea82c7c3bf20b93062985a546b2e0bf10ef782064128a17913010824d41a6a6421119f9c88413760d1704cb857cc3da61f0ab910c22a417660cfb060b831c4196617310f6985ba44a2615f2b210c2ecc3d760bbb04dd85eec182e17171589832cac0430c0110d68f4fc115247c10b7488a142e622bd319b151f063c0e29d304dd85bd42c4e15a70f338305c792543c18400879f4a50265c104fe85f5ce80155c185e98a8facb831f290f3e876cced8208dd056e85cbc578261c19edc8796c560e098b054187c6c139976c1840087ca43cfa76410bac87d6411b20c570be7824043efa39cb0b2d8796c12b60d5b05ad85a2c13160b8b0bc58212c107a1fcb06958366c12961fab0bf587c6c2f360abb0ee585aac3fb61deb06348823416261f3d21a087d3aa6830c65228058d0616a217cca1a0c76cc3cca0cf90b518778416a217cd05e685dd42e5a1e9d20a0825543fe6089904e48b55a82831f290b058275419da09190fe45d906d48209d706378799455fe30e11e7f5a90610021f290f3e876ccd9023c371ce58596c3cb6095b15838f6e42d16098b05c5835f41106168305418320c3c461723045185ecc107a0a8b0fe5834ac115615ab053582dac3c76094b0fd5825ac3e361dcb062d8f41c18d217cd0faa8245417c63c131d46857e416a20ac10ae088d9418520c9d0467879bc14de1f6f067785dbc795a0d57053b825bc2f5e0baf04a28cf4aa50308010bd291204150216813640c255c107a24db0f8d88dac740d4481af009940479fe168b0fe5834ac11560b6b0bad878ecae0267010be78abfc18dd57018bb28337ace031f29063487cf473960d5b0bc587f6c16260be30ef18278c9a0217650ee753406544237b904698d94aca03176505af5140610021f290f3e87d6419b217cf0b97831a4132a1f8905925780610021f2904729b0041b0217cf0b978273c79fe39cb0b4582d6c3f96084b0b0a831a43bd62056b600cdffc100274018aef8340411026001041e8b2ec18fa171b0f9e85a2c680160018f2d8262c107a1f1b165d4dffe3cfa3cff0b4582a2c2eb626ff05b7831bc3f5e39cb1e1b8ac1c7b72083d0b0a8214c15063d06937fc9c5445fe2aff909d8dee45b2122ff94b2893fa79ff16eb0b2d884ec49ff2bc11ce54e3fe3f661db2947fc2004187a0a1505f8877143cd60d6b0b4582e2c15160b6b0f158acfc10321e5105c04e5fe17a60855066482e9242ff0b671e21826ec19163712933fc7bd411813a7f84548781c170e15c7043385ba419920ba5044e87834121a0978903fc22a43faa0c55042a8a44c2dd13bbf8600822a412fa0bb318ef8305c142e09bb0edd8781c3e8e15c705b38345c132e16c70b74898443e160cc90af982e942b4a1653043c87ee4118a1f03046087c54167209890b124ecfe3c0e16e8959fc26e4109208a4919fc30047a7f0d110b08823026a7f0bdd14c2494fe180215c7126f82e94158a0b89056482f2411820cc106844a8fe180208a904be8c77c182e0a1704dd876ec3c0e0b670ed385ba45bbe08790fdc87c0c118209530b7a85a2414392ddf926f8816c3d120b530b7a8287263bf097d0f59826cc2ca6095313088f10c162e1f030edd8783410f21ee70b114937e3e8e15c704628269261bf083d168f4837e166e0a0f0adf8e72a6ebf26e5045449d7e7c4a0c7b151c8957a66bf0cbf05fb8ec2a7abf0bb3048b8225c6e85255f94af825f272bf0c510ed84a57e3d760c7b1cc58ea4413760a7b044585b4c182e0ce71e414897e7c4a0c7b151c886b268bf16a30b374917e12fa259f052c83524465e0b2904a98594c3ff616071e21826ec14f61f03068b8245c4b45259f8454825f4793e09530b298a74c788616e90f81879643e1215d3153485ca2793f08a9119787cd43cb23f969c4fc7d2417a60a8905a98c3cc5e3f0d5904944dc7e3f4a0c1504ea4ec7e61e60928958fcb0f4182d331f85a9835da463f0a89187985ca25a3f)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x168b04c582e2c2f160a8b0b6587f2c11560a6b06758346c2d36175b0665858ac3e561dcb0b558586c18b6173b06ad827e43df22bc10bac85764dc9256c9225499924f8521fb3040087ca43cfa340d051e85f743e320919053e994a4179217c13a54c34241702083915c2512a63e521ec927e48e3fcea520cf705078243c2e1e15a9140d909242fb208390b3b835dc3eca0b15054483564168a0b530b1282b1c2d8e09bb0edd8345c3f8e3b10ba94df0a4137a6529840087ca43cfa1db31e228d034147a17f3041e85f74172a0995058c833343e8a6a893514835f42f720ba106565a8a63cfa15fd3fb887b0c2d860b8d2c245f0a610021f29063e87c6418d23eb705c085f043b820818ac14c2844122208c10f5d82eec137617bb0ffd8341c6ee20928a7e4c7ca43b660a7d0b3e87c6450361fb30f3e8d03416e217970bdb827dc849217d90bc1820e42cee1f8d06bb82fdc162a1f6506ae835649ee171c9867d85bec137617bb0f5d8781c180e0927067288792ad9308010f94879f419021f1105cb8295c2bae1fd7059b822dc156e16b70b0082c042d521da9140d877cc2bfa08830bec8260c2f06083905c182d5c460e0cd70bee82c541a127e490fcb8356415121f6531a487e34146e175d27b858d2612fa0c9d05a9858944c5e0ac70b6387c0c13761dbb0ae9965261a2e0a171db9525261ada17110b94835c48293381706035f92617920d250b245b9262f661db2a724c25c42e9a263911425992610021f290bb887dc4179215b6a524c2ca47fe20b490460589262e220bf6a124c20043cfa1ddb0bed85a2c1716175b0b55857f42eb209f8ac24c78cc2f39684984c38291c11720884a824c22a412521ffb0403826ec3b761e070f838a9e2af1308010f3e876cc2bfa0a63061c85e0c10720b83058982e043fb609b905d085e2c760215eb04ea8282c1a2a2cdd05048f49c7efa179ca8c4c76cc13d617db04ea8302c16256e8984b1820f416262427165d59a2610021e7d0bac8d5cc13f16a8984008332c12d658f0a944c7764182a15c4a144c7cd42faa375f0f038241c1a0e09bb0edd85eec182e1dc704639222617a615a50b5982d4c1189408985e187c0afe131f19053e57c2617665df13ab883154650557098fca977c2ce1309950f9251c26180208a90b9482ca419121f0906a485d24620143098600822a416ce1f670673826ec2f760a7b0ffd8341c18f617290594835242e9260090b74504263c920cb106cc57826180208a904be8957c85e217290594832243e1208c10f2497bc2e4130c011d14822a2c413097d0ffd8581c13760a7b05b38345c122e261104d98ffa43ba61f02b404c5ca41652174925f898026161208c0a004c22a419f616fb04dd85eec3c0e0c0733f8c8a942dd147f18fa482f4c74d15bf186a987c0ad7e30c950af952fc6180208a906a485d242dd269f10460577c63e920bd336b882ca43ff609bb0fa38571cb3e308c50ad25a7c63c0e0b0714e9826ec14f609f5190b5fbc6192a28aeaf78c5ba43c0e0d070583826ec2f760a7b060b87d9c112e4af19308856cc12a616533c7850bc612fa1ffb0b038de5c13760a7b04a98594c16ce78f19eaf87c0ab1e315c50ee285f042c1170f18b4582a2aa1e30bbb0460583c63c2a09d4a078c2b846b657f718400820842c716f718aec93dc615120b530b1282b1c2d8e09bb0edd87aec100e3e250b9454dc6174a2d3d126f50dc610021ef90f6082be2dae30a8905a99d5c63e920bd31d8f595c672fe16e8a2b8c56841701797185b082302b2e317310fc25a5c62d8e336504945c5c643720800a8b8d5384173217990fcc8216418b21755066a85b54c0e20b130eed85a2c3f965271055b8a3eaa4e30801363882a042d0208b73b985b1c6c8e20bb70be785cbc4409647184009c1c43dee15df06808220468017071af98824fcee6160718f1196ec415ca1dd7057b820bc3bbe163f049f85cfca062178eadd8c20043cfa66b106c085d6411b20c5705db85cbc12021f7d110287f2c2d161e4b0bd582fac2e36165b065d8301416a2083d0b0582f342f9a0d2d0fde82a3456c566b184009f2c42fae1ef70680822046802168b0b8d820f459757cb1a658822dc156e7730a658d7cc42e261eb70f87856bc3e7e0c7f05ff87ffc169e2c57047785a8cbfa20b7eaf98ddcc4121e1eff38885dcc6b66216b70b8785cfc3bfe7110ad98d3f4415ca09d70eeb823dc15ee082f0eef858fc2f1e503105898d6643bb60bdb0bed85a2c13160b8b0bad87c6c2d56161b0672918c42e22165d33188268c44716631b1c8918c63fbe0c6f0400879f46766743105c082b842fea1ef91d80876e410ea15fcba18c20042bc20c750ee087e342f7a17ccb418c300412220a1118d6540c63c460ce5132787f7cbfa3175d31c85bf463b8209c4a7e8c7ca43b664f11064e85ef4dca21f5d056e834dc2e6e0c0f0b07822bc3c7e1dbf0b398793cfaa20b130f1182f8c13c667510672947446f720b6ea8e8c20043cfa175b0fad8236c19b60adb0b458262c1716178b04258792c2f56171b0f6d85dac12760bab0b3587e2c45b60bcd04e6877e417020b51054182a34180a1f210f51879fc2ef21dd90b8885d1410be1f53178385c9419bd67519510826742d3a17230bad8e81c2d1622db04e682fac2ee97d518f3e8776c17b6168b04c5856ac2eb6094b0fd587c6c45b60bcd04e682d4417c61df9060285e0c53816e51840090e441626317305ed8262c12961f1b055d8936ce2220b710bcb85edc19ee09f70507878042b6e0ce50ef98582c1726097d25c899e4417ee262f1d028220c10a631370f81835dc779e15c3118f59e464c5e3580a3c8c5ca41652088935c8c5d2411814b9186008957cebc2245eb1c8c5c4448bd4391840087ca43b661e2336889c4443ee208f1067b8283c3c0215b70bd9833943fa65a9123488776c2fb6168b05c585d6c18b66be10bce51a4617c609e3394856a46153a0bf70b8899042e523629139f082fdac523088d12e585d6c11b6168b05c58792c2f56) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x179d0b3e829f4f88b0a3d06348282c3e3209d4ba22c79f42f321f99202298114105e162f0457857f4462a2204b022d36148f0940458f3e832fc55826f85918a857f29f0b097d067292bc2af0b08870bdd82e9a8f0b0ce52f045ee1618020ce512af9d782970b7d19204c9a7e411ea59f924c2857dc2c5e4804a6c2c33944ebd758584e182f0c3f096585841187c0a8b0b1f0918d05e616112a1f090f1e85862930b6e8538c2c8814a30b1fcb061585a2c17161ddb2c0c5ba16180208a93a4282d0415e216f1068785c4419ca0d290ffd8281c1376087b05b38349c1ada4c859ac087d32e90b4b050b458596c3bb60b1306319ac142ec27f0524025421617660d1704cb8fc4afe0b0c0104be82b643db20b4506ac877447ba20b05146682bead60b4959372c52c161802097d0fe585d6cb00a0ad90b6c87b642d5e1f29045482d141ab21dd10b888f744aff20cfb057d85bec6fc209bb0edd85eec3c321e5506a38591c180e0c69068a82c14120a0c63041a82c4c16521fdb04a482a642f160bcf06c2857ac3d9e1e9504ea56016dff229653802520162e224ff8b802db964fff20b8b2002c5f6c74197ff98f3e85aaca2b16ff98bb093fe6168a0d5937f455fe617660b451ee89b7e419f60ce33cfc52fe612fa0bb305d185e8c3f46086305fe88d32dbf30bb305a28f744d0320cfb0b1e9e7e6137634daacfcc31cc3b6569f9adec9dae498f262f9277c98fa43f16084b297c5bbe616a630f2a77cc7f7c1afe092f0bfb9ebe28df3441911025ebe61ab20b450ee8969e419ca4708a97cc2b6c741962f98400830043bb60bdb0bed85a2c13160b8b0545829ac2eb6096b0b6d85aac18b663e90fef835fc125e17f705a2835643ba25a792cbc857643d820b810f90822848af208c10644857d42e42167b0f3d826ec3b761e07057d8e80a8af31ebb124182eeab2f308010f3e82be4e2e20b810b6082704b8f215fd0adc87d143ebe2ceb05b285e7c15121728ad3cc7fec180e09bb0bdd8781c2df60c710fe88e80ab8f30a63158687e0a98f308010f3e82ecc2d6a1eb50afb858bc2f7e0ce505a2835643ba247090ffd8201c180e09bb0edd85eec3c0e0d1704cb82a5c2df608271308831c43fa271b90eed85a2c2d360cad0ef982cf43dc60be30af982c7c3da616550f855c6e617660b13063182f8c163e4b190af9832546a0576b9840087ca411521e7d0ed99f764bc720ab50b5a8577c1a02177d065f8ec0418360a1b0b0d8246c19ca168b04c582e2c10961fcb067587cac12d6095b0bed826ac440a0b1304fc87be43dc61639065c85ecc17e60c0b04059462418fa16950f8c87a142f2a1e25063482c7c3b8a1ee904a2857c41ab217290ffd826ec3c0e0d472cb885ba2bc7329652b1c9b964d8324958ab1cc776c2fb6168b05c582a2c2d56161b04fc87be4dcb208010f3e85d0c3d861db90adc87ae417021fd904108ec04f2d2092f0faf85e7c1ab21dd105b282a242e521ffb0403826ec3b760b670b239fa62b7b308010f3e85d84fbb246d90b179d764125d7dd98400879f42bee17f73aecca594dcb249590b4582a2c2eb63a0d0bed82e2c2d56161b3c4c50766f0d21fcabf6cc776c2fb6168b05c582a2c2d56161b284c51b6610020c010f94822a43cfa1db334ac82ad42d6a15df0680822042efa0cfd065f8ec0418360a1b0b0d8246c19ca168b04c582e2c10961fcb045587cac12d6095b0bed826ac440a0b1304fc87be41816080b0b1c82f8c17e65189063e85ee43e321e251a60877143dd215f106ac960a2d2b329652b2c525663cfa0cab28acc2b0c3df161598f3e888143f960ac320b45b9663b6617b3063996962acb31db30bd9831cc13c65a59bdcc82c4c3bb60bdb0bed85a2c13160b8b054587f2c11560a6b06758346c2d360d9b0bad878ec1996162b0f9585e6c2d56161b062d85cec440a09f90f7c95e2412aa7528bdccc79f43b660a6306058202c2bfa175b0fad8236c15b6168b04c582e2c10960a2b065585bac15d60c2b0fc5827e43df2220520ccdf0a413a97e998400879f412fa1ddb0bed85a2c17160a8b0b558586c13f21ef90aec87b0c3b720b810fec820847602179f06bf82c543e0608e304425e26667661ef90f61876e4a7d23b00a84ccceccce321ef8a04cc21cc3b657f1984be87c0c496e08e30621832544a0567198400879f418721783173c82e02963308a90b98859542dd20895045a5f4663b6608733bf49f8642bee162f0bdf832fc19ca591993af8917c923335810fb390c242f760d071baf5f8663b660c733a0c90864ec331f290ed98202c14160b130fed898f42f1615eb06ad9fc2413a942198b3e8b3742cb66c198b45930662eb63a0cba0cc5e64a8332205131e9106618560b8b2c0cc236c7419681985a2835643ba20d6d1ee8878b46a860afaaff4c26ec2b4d6fe986b69c7247ba177e98ed995ba4a9d243e90639913a2b7d31f2d04c65afa63f1a178d05d094fa610420b80b1f4d03c4100143e98ed9859f414fa0c730f94876cce3d2168b04058282c681a0b130f8c8f842e3d34b690ed9547a63b667ee90b4592da2fdd31f290ed9859f414fa53691a0655ba610021e7d0ed982ad42d6a15df04c68306c2c36168b05c587f2c12b617db11029d3a6669a0b12aa74ca5942bc25d68a274c79f4440a1fcb061585a2c17160cab05f58306c3bb60d8b046d8cecc162609830afe82b0c198643710fba8263296d31ddb39b4c202c162553698f8c85fcca31225b90699575a61002165b14b285a2c8ad155698488831c2cad331d506a6515a615c22d18bcb4c7c7c128a17eeb4b4cbf846b0149698f36877443ce151698532821943d3d41698b45832ac3df15e6984be82ecc2c2616930f4985ff48cd31da30f595e9a62d160a8b1a8a5a9a618020b290510824a2a4d30d490494589a61802275f2f048d60416ce0ce704dd829ec3ff60c7b11245e1a62d160caaac34c202c3b65686985c58236a90d308293330829f2a0d30b4b0b4585a6c19597fa98400879f43b661ddb05ed85f6c3fb6) (ReplayFast.packedGroup 6 0x73350b8c82c6413aa1fad0505831f2fb6b1f29065499ad4dd6a0d150400876cc13aa5b3506859f2d410020bc9040c87a8417027e490ee0833e2dd6b1f290ef4830a4137a5b34b35ad6cd4d56a09bd359a88832d56b08010ed98345413aa0d0b3c5a9f2d63be20bf13ed082e04e96b160b1f5b8358c2c720cf8bc5ac200417920c29040c87a743b7a2d970f098582c752e0be30629877e42f2a3d9704929bf443ea15b358fd68f832d66b1f2905de8b032e66b08010f949e1543c32236512af988d4e46a169504aa8265412321f5f05e4820a417a67635371a8b65c18fa083d15b099f52dc6b0d1305de8582aec6b0b93062987b143d660cf9060b832e41376253eb91ad4b5412260c7cb11ac30043e520b3d0f8c83464117a09d505e487d4c2c2a179f0ba28342416a66709066087d7c11820bd30bd0821849fab1eb3044e8e88c182d67d5860087ca41152097d0ed9831f43bba412510bf94b5412aa0b95048c877e417921df30405820f42be216050b3f833342fde0cad0ee8820343e4208c10b108287412a61f0314e98f57c2dd22285053d82254150e1618a96ad23543b6562d5b26a9b95285ab15c70ee39735613761dbb060b82c5c692154d58496945c2c9ab08ef04ab87d3ce1aa096eb46ac21f491ab0a0b04ea5c35618da1f2306ce9195418ee6f54afaad5d54d7c16f558637859bcc8aa57558bad87d6c11b660e50b458262c171609cb05f58306c2cb61ecb0615859f42fba08010f949795419520c3d0ef4888342f920c650b24828043b421f7506c6579565f721f28b72ac29bc3ede168f04679995619ca6830a32ac26fc3cfe2bc111dc9af8294ab17990fcc9e1543e9e08ef0f94831bc16de0957063b8cc54c8ab096f0b379af82f0ab08a3059185a8c16fe0a370f1782fdc8089405584be82ecc1a060b030b8985a4c3d2616b70b878223c135e173f043f877fc9e2a4d9521cada6542efe16a306775b6562cda5b14a6cad0a543f5a6594aacac303412996595a54a85d3c9d2a619534cac7acc182e09bb0f5d88cfac32b177f06ce833bc3cca6e9594b290fa29d2b164506775da5611521ebd0f86834743e3a16990b5e5aa5611624968a54ac7acc182e09bb0f5d98452852b1e7d042c85b543daa22050ba787f2c185617110b4582e2c2efe0cef06558776c11b60c6d30ac827e4404a0b12a78ac5e941a6a4b14ab8ac20a4441a0d1906345ec562c8a5924ad8ac3034d62b08f504a652c5619ca0cb30ba78305c19de085904dd859143d766515063694452ca2b2965388a88cfc2efe0d9d21f452456cb8a2972b88ac5a8ca22b233f0bbf58456ebc20c00a08acdd7cf5c97e15860685d32bc2b097d290a87cd46ebe1e07068382c1c137617bb053d8305c3ece54e4a90ad27944c2262e53b72825f43ff60c173d72856cc1a0e0b0706a98794c2f760a7b0fb39e3c2a02b0bbb1b9498b92802b261123f25ff962b66275d1baf5bf961652172906a485d24e41167e5b272825f28fcb0bb304d9856cc3da61e530af95cf96861221ad34f287fec2c0e379704dd829ec1a2e091713089179613661ed30ae98d0b2d3cb68090600527961a2e1717044b826ec2f760a7b0ffd82eec160e7ae4bb72c26ec3c0e0b6724729eb96180208a9059485ca411121709108a58b9612fa1ebb063d826ec14f60c17067395396ce4a15b2b272c26cc2b6615d32df8563968f220c00b472c5c4412dd48e58b03829ecee4950e5b9b28914ac1cb175b046d85a2c1716165b06158cb72eecb0d0f05bb880cc3ff6160704dd829ec16ce7724b9b2c7d0c3cf9536586b282752c6cb4bf9067f50d9612de176f0fb7833bc3cde5c6530225559610021e7d0bac8236412023760b4b2c32243e122034b8b2c20043e521e7d0f40826042ee21f710afe87f2466ba175ab332c2ecc3e6a17d51baf8241c160e1dbb053d8365c112e3f12be32c358c41195c658bae85a3ad8cb175d0fcb531962eba15b6ba32c25c41ae21731069889c62f0cb175d05475619614c61f930b05521963cfa1db305898202c14c60bf30b3e857f412b608c305c59ee92cf4b0963156e82c4af74b173b0b1956e9616ba095d052752e963cba0a5d052754e9610021f290ed98202c147a0b1305ed85f6c4c7a098b05c58346419961dcb0b0d85f243f1a1fc1068450696176615c7068b8afa42b494ea597f085c5aed4b0c01045482d042e820af10b7887bc42ed21f6906878223c1082085d2652572963f1a1e83058953296924a1db729928356412521ffb04038581c13761dbb053d82d9c1b0e16c73d929949416ee772584be8de5cce4b1e5306a99e3c2f64b0a771e608299416ee732585a982892a64b0d5904948201c3b7616c7053b8299416ee0b1523e2594963f4a7124a292c77441ab24948ac92ca594cf896925a1128dd52924b1e65053b5c496c4121f76a892c7fb411ea080ea092c569c3b4e09bb0edd8345c142e5625930899896136615b304a99df12b44b165b06ad85a2c2f16175b0fed8e832844b165b04ad85a2c1716175b0b0d8d482a84b35153212c2a2c884b1f8b0b458212c3bb652f8a412c26ec158d70258f3e876cc16260cc30bc68202c2c3631b90b3e5df1612fa217f151159f16a3d2167ca3e2c2d4c18497bc58b0682cc467016bc58417858bc165e08af3ae28dee411b60b8b2962830ac440975c59c1b8adcc440965c58400879f43bb617db0b4582e2c1516175b0b558586cc7d21ef93f6c857f43b721ec305c0831d476017ac5b8b882e02b58b343705895ab16162624270ee65cb16127a1618a962cdee42eb6168b0b2d8e72ab98b1f3104b85b31610021f2912a18b65c3b62395f0b288aee2b18b1ecd062e92e143c4616a305518228c1646534506ac935129e8b1e07068382c1c137617bb053d8305c3ece089727c25cd16f70a4784a9a2c25f412060d0f049f85efc3dfe4bf8a6a2d2514180208a905a082bc42de20ce52178824a2928b744530a283394972161458f94879f43b66082f0b17822bc2bfa175b046d85a2c171616eb0fcd8596c1856))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f5d8600822a415e209f1289255d761a8a300ab3aec2a8cf79a7b14bdaec25b4fc295b5d86b68aad2d6bb0d6d047a877443e9a2e41170a8589afabb0b9d38fa5757611520bb3264e961743d6e1f0f0ad7831fc3ffe0b7f0f6f886b4467e0bd3198990bd4a85a207f060b8585c137617bb0f0387d1c2b8e0d17041385ba4450a26111cbf83324f93a15a5055e823142be61f15045a83514411d585da02e82abce13a1e650fb7541763c0e15c732b8501761802097d10bf94e7416b216d904ec8795c10ee0bcf05e99eab42b9e1665384e54e76bb3a759d0b2b936741aad5d9d8517879bc9b3b1e65384e5d676435a42f524ce9c2743cca1665053b9c1b2933b08a905d987edc3b9e1e2f05e988cfca85a207f060b826ec3c0e15c7068b85ba4450a0cc91cbf9f274c53b0abd214ec77cc2be57c9dac468e9fc130a720ca64ec22a412fa0bb30b4987a4c1b2609b7044794c3413bd709d8600822a43d7a72ad28d69d434ea3a0af104f88343c2fee0b770fbb9049416a60bd3060e820743d6608f5050b877cc3b760967069e5d476180208a9383696f344e2a29650ef9828f418fa0b3d320e832dc1afe0a5f0b6f82d4c17a61eb3060b8785c1376087b0f5d8781c2b8e0d27119f85ba4f09a0cc91cbf87bd49faa0d61046059076435a217f217a90494ffda6fed05e99df143ebe1ed723465ffb615ae738d0bcf5bfb611520bb305a987acc182e0a170b0b826ec3b7617bb0f0382e1c1a8e15c7043387f9c1a2e16c7045385bec2be651ed0faf87b5cdd1a16e90f7a8c50aa3db0c0104549b5b418aa1e9104c88364417220c410b1b9aa349eda64ed2a7690bb43c1a70cd3176c35b4d62942ed84be8584c3e060a130b7a825b4ab2954ed86a283612c9db097d0fe185a943e0609790b7a83514e19a0d6d0516879c412860a35041253db612fa0ba50b8e87f0c3e0609790b7a83514e19a0d6d0616828b43ce209ed04a19e7d2dadb08a9103f915b42f3e233f2916515b6180208a904be82ecc16a61eb3060b8285c13761dbb0f0385a1c170e15c70b6382b9c2dd20cc91cbf921b49faa0d610511823043e0609790efa8262416720a1d05a1858943c160a353546826141b31486d859e8f832e0db08a90fd7821bc3ede0d5705a982f4c40fe1eb31fae8305c2c2e09bb0bdd8781c2b8e0d1704cb8209c2dd226111cbf916b43e2a08b52ad6c3514cb5b0be30bd7516b612fa0bb30af982af43e161fc32a06546b61802097d0b6c827643cae08770b578573c179e0bd33d5651ab66a463fc4bd56c81fc16a609a5158f87acae55b0c0104be82b1417e20a15245685b6413b21e57043b85abc179e0bd3103f90b54134948ad84549f8b43ebe096f055f858dc2fee0d7f05e996f3442fe207f051e89c5452ca0c7d059e988b41152097d0f59826cc12a616350b9a87cd44c221f0314e98f4f4162e16e90edd8332472fe0c67051182272fc5b08a92be6821bc3ede0a7706ab879bc17a6484d10bf90bd4467e207f2916d50b4c45b0c1704dd8781c3e8e15c70b748231456b9542d8454825f43d6609b304a9898443e0629d3058b878342dd21dbb05a68332418ce15ed0f8e55f363be60a3d3ee69ef364e2a5bcd854587e2c2d16084b0eed82b6c879b37b91d065f736180208a914b2831f4167a51cd236685bc413e20d0f0fbb82f4cad9a171ca8e6c300412fa15b505da87efc2ebe0bd3068e95b3610ce5cd5063351b36180208a934a687a4413220cb70fc087b5c42fe4125217a82f4ca19a09bb067d8305c136617350f9a879c41ada70cd9ce5824daa19b097d05d987af43e8e15c7068b8265c118a15f313088315413661f0b126f85694142e1fc30edd87c0c3bf6096704a985bd41b120c1d050e878741a7a0d6d04a65a5361152097d39c682ff42dbe0bd3242688cfcb49a09bb0f0387d1c2b8e16e9046293432b49b098705238589c182e09b30b1a85cd4f09a08f50f7a833fc1172360116aa8f4146f71784d8fa6835b445fe0cfea426c22a43d7615bb05dd87eec13761dbb0bdd821ec182e1dc706838331c136616e9046287f5456b9738d90bf90bd4435a568d2ac6826ec182e1eb3119f90a32ab1b08a905d98781c3e8e15c7068b85ba4118a15f318a1879543dea2b5d3746c8cfc3e9a0d6d2d4655a3617a677c52346c8cfc6e025a8d917f8237ad51b1eb3060b826ec1a2e2611284250a3612fa09533be287c0c3c1a3d5f05a6829ec2bda1667068e562361152097d05e98eefc74fe09bb060b87acc1366095313088a74c3e060b170b74878343b760cc9063382272e61b660d0b1254c363d660c172186c26ec3c0e15c70b749343610aa2b5cba86c30041152097d0ada82ed4186e1df705cf85d7c16a60bd30f598305cbc1b09bb0f038219c2dd20cc90f8e59836131208c0a306c5d8c4a057a0d84be8780c12060cb72cfa5c83611521e070b43836642dd17c0d84548781c2b8e16e9042a82e92a81b08a904be825bc3ede0a770bb78355c3cde1faf04378957c78860bd305a987c0c40fe1eb3060b8285c13761dbb0f0385a1c2b8e3a7f0b6385ba4777e0cc91cbf8c50c130a0989059c83664f3eb0a350b12567d61a1e6364b4fac30f46e1549f58fa287712e3eb0a3d0b3e547d61a2a61f58f098582a83eb08010f94876cc3bd20bf10af4877c4fb420c7d04ea82e041a1674b4a57ac7eb4441972f58adb87994cc9162f58b8885a3a85eb16270693826ec10f60d170f0b95892a9eb21ad119f593d694aa62d505518228c164616a305bf828dc3fbe0cbf06bf824bc3cfe083f0f1782fdc6f72175b0fad8236c19b60adb0b458262c1716178b04258792c169608cb04e5828ac2e560cab0bd5879ac2dd6165b061d832ec3d96176b05758206c3d36093b05d582c6c2cd61f8b313a99954149d6a758fb18242a94eb0a6d0ad85c9d619f22d1504e2589d610021e6533da823942eca179f0faf901d4f0aa0bf1050a82f2413aa0849383adf92417021fd9067c501d63f12099505e4827542d8a1ff117d482c92cf6b1f290ed99f6d4f0aa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc672fae830743bba0b33063e82cf42e394fe38600822a412fa094106a087a4413220d91065b826dc3f0217570f8182d1416ce09bb067d8261c148e1e7118c29658c126a0ce3045c82d4c4c5d51e38454825f417661de50ff2830bc2fbe0d3f045f857bc147e1f0305a28774416ce09bb0523824142e0a15d90631887e2d9c70c0104be9ce8c1ada68e338d1826d42b6a4162b471c30041152097d0b08834443c9a164d20b19918c15b21ed90b5782b3c168a1dd12cb18291c2c8e094704dd876ec14f61e07059382bec194e22850b74879c43e6216cd25315658e120a3605040a8575418c6663d05895058e1802097d0eda82ed417de1dd10454901f42ebe0bd32531978343e4d4a6385168318c16261ddb0fed85a2c2f160d150af5938f42d2a09d4b231c30041152097d05d9823042b760bbb063d876ec2f760a7b06338341c19ce16e935d187a4c13260d1d0b4c87c72d747097d25fc87c0ae747097d0f5f85bfc19fe0b2f38d187c0c9b4731e1119f5d68e1ada0d4d0b138249c137617bb0f0385bec5db971a3ae119148c1ada4ea306a282d1417c60aeea751d5a8c80fa58a2ab51c30041152097d25fc87c0c16ce1f67067391c8c137617bb053d8213415ea0cfb0b138341c18f64e49112082302b14708a904be82ecc2d261e9306c98787c13be17652186833ec182e3dd10f9a85aca8e470c0105b387d9c19ce09bb0bdd829ec19f616270683831ec1a9a22850486835c43da208c0a291c22a412fa39cb0b7f833fc3e06407d05b385d9c3ece08e7046f826ec3b7617bb043d85d94f4470c170ee38341c2e2e0cc70b748984484470855066492222b8470c0104be82b642db21ed90567901f4168a0bcf0bb29df0c13760cfb052397f0cff873837059757f0e3ba23dd1051a82412ef87505d045455f0ea3fa08a8b3e1d140c2f4a1e35049a834d4106a78430bb087f4c11ca1765042e9730c3e9e096f0477833bc3ede08cf0f37829dc1aae233f068887aec18f609bb053d857ec2c4e15a7060b8339c1b1257fd256198bb4dbf94ac384be87834189a1f0304a99f30e53720cb2ae61c20043cfa1db335a187bf43e26089305498597c3dbe0bf1050a877143cd6096b0b458262c151616cb05b58572c15561eeb159f9c1d413a96b43aec18a5948d5a5bcd32a182afc12fe16370bfb85dfcc9ea6a7d0faf5950e2c220d1124a19450c80fa6082a4a1d01f415bd7143b22188cfaa2870c0104be901f4b51a175f384187ddc13be0bcf0f6b835b411ea08c10f5d831ec13760a7b0b138325c19ce094d0f0687c0c12a6460d32105910e181a096d2cbe5e10ed0861f9d3bc15a10e16fe1e2f2afe85d9412de1f5f235696f344e2a2965203e5de0e3fa640833ec185dbc14de1f4f2bfe8233c3cde0a7706ab9b40cdbf97d83a9419760e10021e7d0bac87d6419b20afd047285d94139e1dcf050a956843cd6096b0b458262c16d61e3b055587bac3cb60cf904ea83654681a1f530b3e8572411495283a35696f344e2a29653a4185d9480fa175eba41d01f4c10650830bb287ddc179e1ed7368196a32e10717650b6f5420e2eca0adeb041c5d941abd40838f3e876cc3dfa1f13044982a4c3d6e1f0f0ad787cfc18fe0bff047285d9411de165f0f6f8a3fc15fe6d03adae823d41ada34950f688b9028a075cbd06328e3fc820569038464824349faa0b4d0b7a9df128207085d05d9973f43e9e5a030f79827ccf41a57fd1a998ec2ab4071e6f3e019880c12fe083f26fe5880e2ede0a6f326e5f00e14de176f3401876bc125e627d2dae82cbc706e57fd1cd95a00e9ffa177f213e95ff43c2e087b069396d74dffb39cb0b7f53ff6affa7dfd04b755ff62cb61e5b06ad85a2c1316178b055d87f6c681a0d151b6e8ac1afbfb42f52dae9b7f673960d6ea6fed937412dd75fd9a06831f2abfb0b9d3eae8596c2d16340d131e85d6c425a4864a8fec589c124e09bb0bdd8781c2df616e9114297312adfb6d7d337ed6d741ada16270493826ec2f761e070b7d88a141ae21ed11a4a573f610021e7d26be82d642eb21f590b2b87edc3f9e0a2f0f9782abc135e1e2f25be85d84fafa095b05c585aac15f242f53dae96d741a5e6b7d8f099518296fb0cf90b5582e2c12b654f53ebed0bd4b6ba6d7d9ce5834ba9afb46ad2de689c5452ca407d05ce99d72b2fb08a90f5d856ec177609bb0edd85eec2c4e16a7068385c9c129a16e9047a832f43e620acd0ed65a9f68d7a4a7d85898778c13c67b98b13ed31f41765427d84be82ecc2d261e930f59531f62c4e0d2704dd821ec1a2e1e171308826cc2b661ed31941541f6129a49dd060e501f610021f293b5e85a2c1396172b0655879ac2dd61ddb061d832ecfd7a37b9045187d6c19b6098b0bc582bac2cd641f505e482124170271bd24de87fa4a3e949bd851e987d2e37b0c53068a87f64e4ea09d4bf5ec76cc92b20b130bd99ee62ed7b175b1bdc8e8348d7b08010bed82e2c2d561ef912d9856e413724249061c82e02b97b08a905d982174e9ba6cdd3e6e87994b79a2715316e940f4baba0be50bf282f5c2dee0c2f0bef8357c17a67a3d119f954f42c4e453d04dd8272c179615c70b4585e2c134a175b0f55832e46f721ef8aa9ed6d7445fe0a3ea29ec589c1a4e09bb043d8571c3c2e15a50f5982e2416a60bc905f88567a9c7b175b1bdc8e834cc7b1fdb3fd48b842f47b1ebb0add826ec3b760c170ee387acc2b4a0b9305a982e242b3e0bf1050a82f24139615cb0b458262c14d6096b24fa540f61152097d05d985b743dba09dd0aee87cdc3c1e0caf05df827fc2ffe0b690fb982b7c17a671dd119f87aec2b760c7b04dd876ec14f60c1706338339c3d660d1d24eec254c6b8571dd917f947762c2608ff06b696d7411ea16270f13826ec3b761e0704538769c2fce0c2d04168bc4c73ba16e2b16ec25fc107e5d5cbe6ec5dbc14de5d5cb66ec7f3c3e5e5d5cba6ec7cfc17fe5d5cb26ec33bc3ede58dcbc6ec598ca1c958dd8467879bc14ee0d572a7a543761ade08cf0f3790bd4b6b9) (ReplayFast.packedGroup 6 0x213b0b75827ac2d160b8b0545972cac1570a6504328267cb8e6095eb795d6d2ce656178f0f32884ec2dd609eb0b4582e2c151664b2b995d34ac3cca0a6506a78215c1b1e0b532a95534ae52ca752bbb0c859f2aa57702b0b2d8256c1ab6296519c285a2c1716178b0532821943d1e175b0b5587f6c1b1e0b8f058a82f4c3dc6682b05279102ce2160c17050b87a2413761dbb05b385b1c6b0216250aec824e42df20cb9102d5a0ae3cfa4db32bb95c0ae2cfa0a7d0eee82cf4ec320a65043295b2c1b1e0b8f052782f4c816617db1b7c87ca43bb617db0b4582e2c3f96161b063499e943f1a1e190b2785ed4839617150f44825642ba20a1d2bc285862839708a90b7499c2cada6538b209282872ad970c0104548299410ca0d8f05c782f4c88160c17050b8785c13761dbb043d87aec3c0e086705b38769c1a4e358137a5828743d1209890b749df0c11821fa134815bd2e1802097d0b7a87bd43e0608c10b868b8aab6971e4f15e08799452c9734b8f749a6cc2f4a1e65053282194ed4a085d3d399a02c171e0d8f05478353c3f1e174f06278253c10ae6e4aa0a5c2d9c1a2e35811c485b92e180208a904be82f4c16a6710b338594e2cc09609bb0f0385a1c170e0a2704338345cef86588b0b7485e0410aa0cc93205822741b320a230f8682ac412f1604b845482b1c182e16b30f5987f542c6a17352b698f4f42c4a16e90aec8e5fc197216f8a9c5c30041152097d04c49622c13760a47060b85acc3d661fd50b1a85cd4191626112b698f4f44c5e0b170b8b87c5c2dd21dbb0bdd821ec1992397f0f4382eec188e15a505e1823042f8a1f030fdc82984108617f906cc83414167a1e8f1932829f2b1170c01045487aec3c0e1687068b9df0c118216e904648298410aa640b06cc59c2e180208a90f9a828d42d660c17050b826ec3b761ebb0f038219cef8616c70b74832e419920c990b7c822742bb20d6139865c42e180208a922058305c142e09bb0edd87aec3c0e086705b38345cef8616c70b748d60419720855066485be42bb2640b044e9f274121a0a3539865902ec53a0bb2a205c5acc3d660c8b33c85a02e11520bb32df985b743dba09dd056f8317c17a61f490b8e82d4c151208672ff482072b7e7097d05d996bcc1a060b030b4987a4c13260d930b79826dc3cbe09df2779967ca8be708070edd8769ab3e766f30fa485dfce3e70a89049487fec6e7209bb04868219c3e394ef38f9a8dd7c4eba16b2b379d43cc3cf946f3912f92464bc295af3845482ecca8e668f30ef282f942fca7cf386af973ce2b3e0b53054483094158e09bb0ae39e3ce17a61f490ad25a3ce3cfa67732639943cee3ea165b06ad936cc2d16178b0bad87f6caee770250afe59dce12fa1e03065b82ff4180616df39b9c297c16a60a8921b9c22a42c260bd30fa490a2412521ffb05038581c1376087b053d8781c3e8e15c73e068779c122e16e9065c87acc8aa616f90ed1858d4dee17a738b5582e2c12b671f4a539d64642f3e5c730faf589ce186e175f05cf971ce3e92428936b8531cec76673b33ed9551ce180208a904be82b6413b21e57061782f3c2b9e0b53054482894158e16c727d9c26ec3b761e07040398aca8f671fdb0bc58356c6c056bb38f7992ece13e67a0cb9d9c5d7c713e0b9eb1d9c7b5c713e0ad6bed9d64642f3e389f0faf536ce3cfa095b06ad82e2c2f16161b0fed97292d367296538fa526ce6b0217111ed0546ce17a656d2b0d9d845414221ebb3904826ec3ff60928bb59c5a5412aa7fa9205951ace6ebe4308bd59d1614c4d15ab386b6823d499094ab38f9e831f2e5671ee9369954ace86123580b159cdd7c2dd209490494572ce2d56161b2659c27e43df26be90400592ce10021dcb0b55830a4105209f90f7c85f048ae160b38b3e902ceb0d20b12bf99c22a43dd20c3d0b74831f41a920a550b9882cf41b315b338f7499f0ad66715b304d987b4c485a29d2b199c5c6414f94333a52483002fa670c550af9574ce61220800b699c76cccf861e230fd9994cef2a6092f04bf858dc2fee0d7f041f878bc2efe55fd2319859fc12de1e653ec95d8ce14aa1e55060982eb28c67096f0454879948d5a5bcd138a8b55410ba29650bf782d143ba2407d0faf85d9417a640d32b6985ba4199208552de9826ec3e8e15c7068b856944c2208c5244482c542c2e08b50bdd8209ab7a7097d0b098291c13ce0c173ae985acc2c6a3d3d1cbf82f0ceaa575d384be82ecc2c260c430b298768c17861dc31cbf8771c178e1dbb053d82c5c2cce15f3055e82272ada7097d05d98584c3c0e0907068382c1c13761dbb0bdd829ec13ce0c170ee38231c112e26110b5982d4c1886165304628768c2be60bc3062a8269281a7097d0b0987cd42faa22850f038241c1a0e09bb0edd85eec13ce0c170ee38231c2d660b530621823143b460bc304d25d54e3b4616430421822128aa7176521115e54e10021e7d262982d642eb21f590b2b87edc3f9e0a2f0f9782abc135e6a5306978d5ccf4a71f4f0f3282be2d4a70d6d0fce823d46b020ce7053d831ec467e575d23915314eabfa085d0454825f48b2617a50f32831942ede0d57053b8268c2b46086f0537833bc3ede08cf0f3787c0c16ce17670fb38239c13761dbb0bdd821ecf44543939c1b835bafb275bcd138a8a5945ce54d93867d8d21413760b270b665164e180208a904be82ecc2c2609a30ad194c4c14de0cef0fb78233c3cde0a7706ab85dbc3e060b670fb38339c137617bb053d833ec2c4e1f2705f38341c2e4e0c7b0b7488a14467e571306b6823d48e260d4d0606824342d9a08c10f688dc14185a1e0b0b7155c4e1ade3db9173951c4e18020b4506b8825c42da20931046054c4e8d5a5bcd138a8a5945aaa2e7328f19e44c11fe093704079ce8af22708a904be82ecc1ada4a13350985b742bba0caf05df827fc2ffe0c1f0f81823d43ba20b671f0a830b2d4274fe336715284e180208a904be82d042e820af10b78827c41a1e088f0f81823d416ce176704dd876ec2b4e))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x784786719fceab08f473b299d9011c3e6a16b3170a8305a808f0c010454825f4f50e618704dd82b1c182e16b30f5987f542e6a0c8b130895b4c7a7a262f0b8b85ba472fe17bb05e182eec3e0609390421858941a0a09890bfc87ee41181618784548781c1a2e16e91308821542d6616170bdd8209ce90d7a87845493cec182e161704dd85eec3c0e0d17041385ba44c2208553a43c2d141169548784be82eccb60e16930f498364c136e17fd05018797c3c3e4ef3058a82a24184a50070b63826ec3b76080735fd56c1e860e63072583c2d4c2ca60a5f34bd58c1e16a60ad6a183d74ec17a671070b778297c61e64ef335fd905ec137671bb060b9241e2e6a16b2b883c30041152097d37fd82ff418060a1f277982a24162a500704dd87aec3c0e6bfb0b748201c10aa09490edd9f0342d8e0cb90b12857643c7216f9046085aac14c20b8b39068256c90d950078b0987fec13ce0c173fbd919a2dff74ef318799afec13760c170b59858d43e92577ab5fdc300411521ebb0f038571c866616e9042a82524174a6a692cbd557ee180208a904be82ecc2dba09dd0f9b8783c195e0bbf04ff85ffc129e0c5f056f8307c16a60b150544820742b4e1da70fd3826ec3b760a7b0f5d8571c16ce0a1704e38589412721e390f81823043ba60b49053c96eaae1f71de505f285f94f9e61f8ebfbdc22a41252172904a4884047c49577b86008c3cc9de60b293534995ec13760c170b5987f542e6a26111e9e85c5c174a17bb0fd0943c2caf70c010f5d9df0cb2f71fa104605a5eebcf6417b1baf8341cd2d24f44a0bdd81147c7255baaf3dc22a417a61f4921449d1ec2dd208552ef8949ecd4f709bb0fa3823148349527b8ffd8279c182e6a693ae9951ec2c6a09b2ba3dd5b4c9e89547b86009d74c10aa484d04d9823042e6a1fa129b8541ee11521eef0f4f82c54151253bb04dd87fec158e0c2506628231c2f760d070b748dd7ca4d153bb84548781c3e8e16e91baf833141a9269710612556ee9b0a2a133134516ee1802097d05da82e7c15120c1cb8ddc22a461e64ef33e5d8305c2c2e09bb0bdd8781c3e8e15c7068b8209c2dd22611042a82524116a15a5058a82312f97708a90f5985accada61fd50b1a898442dd23d3d0b8b825242f7609290ad28231c151208c4bf9dc2ecc4c2225030af953cee2d661eb3130893a946b01473b8fc38311c1376087b060b87c5c76e5533b85238591c13761dbb2ca4574ee115208e9229d534ee11520bb30bf285f7cb275453b865b826dcc765593b8acf8357c16a60bd30fa482a241ab237390494578ee12fa0c0339b9538ee19ce3461053d831ecc229463b94b29f0eaf4770c01045482bc4101e1e770bfb83394168a4524be1dc76ccf7b60b8b06c585aac11b609f90f7c91f6c16261ddb05ed87f6c2d16098b0bc587f2c19d6162b0af5828f42f660d1520cc51f6e604a1e7cbdedc5f6c94f95bdb840087ca43cfa0b590bac87d6419b216570fdb87f3c145e172f0f9782abc135e09010fbe85be419560aab0b5587aac1356168b04c582e2c2f16084b0fe5825ac2fd6095b0bed8296c12360b1322ad9136c191e1e6506ce9d36c99b70ca939595d36e3e521db327ad831a289b71f290f64833948eb60c6906ac9bd6c14ca086504e79b5c43b9d6f5b8ed993d6eaeb6080b063e55d6e3e521f1928c451d6e3e520ca93ead82a743c5e46f304e78299418122ceabeadd956c3c5e35730fba82e343e5a75fcb2adc22342f39455b84b282e74133a0c8f0f179856ccd120d2eb0adc23d4900a0d6306675796e10021e7d312d85d643eb24bab0b7c5196e2fa27984bd2dc7f2c1856168b05c58776c11b67eaab12ddcd2c98b617a5067296d2cdd294c5bbdb582174ec36705b0fae822bc3c7e1dbf0eff9d5aae0b76f9b0572820bc3bbe163f0b9f9baaadf3708a904be82ecc9a560a65043295a6c3dba09dd065782efc13fe17ff062f82b7c17a61f490b8e8219c18ce166704dd876ec14f61ffb060b85d9c178e26250f9a85f542d6667e505d28354c8111569b8600825f42c26409b0fa085b6413b20c2f0b57876bc100616030ae782f3cd8360bd30fa4876942b8e1dc704dd876ec13ce0c17058b9826e3b464014a04dc22a417667d1b25b582f942fca159f06af9e3cc17a61f490ae3826ec3ff60c17131287cd479d57d1b84be82ecc1a0616930f4985bcc136e0a030f2f8277cd8364ef30fa489894c2370a070b03821ec14f61de7048b979a2ec375b4b210d9486c94364b6b0b9f9706c2e9d4a1b84179706c151d521b85729706c3f1d421b8b1f8253cb8371e6526955b06e11520bb32bf587d743dba09dd0f9b832bc2c7e09ff0bff934ac10ca0adf05e987d242e3a086720758319aafd7097d05d99e7ac160616930f498264c1b2616f304db85cfc3bfe4ef326958299410ca1e5f04ef87d24e3e579eb8600825f4c5d616d904ec8795c105e0c2f045785abc9a560a6504328573c179e0bd30fa4876943b8e1dbb04838dd7cdae162eb845482eccead60ae505f285f9417ae1e3f069f934ac10ca0d5f05e987d24f1e615c70ee3903ae13761dbb0ffd8305c2b7617671f128d6044d3a0b28bdb5c2bdc2c1e76a5269552daeead61ddf0edf87efc9a561e65053282194c4e60c4ebab5dbcacb4d617370f7f8af042cb6095b14b285a2c17160a65043285d6c2d56161b042f8337ced561e7f0fc6976ac2f195a6bb755934ac14ca08653ed592eacb8d663b32c8c571ae12fa0cb705fe8300c2dbe0a5f05a982a2417a61f4921b993bcc2e2a092927b887fec2c0e15d904dd829ec2df215c7048b832e4b75716b30fea82e9297571db30b5594eae1716095b0bed9d3a2fb5747b33cd5576ae10021e7d15508330c174215fd0bc185be2f3571db30589986ac2eb6168b0b2d8cd32c3577eab06bf97aaafd57682b305957aae2c6e4a72b755c775c127e54aabb55d0aac7c4a5e151ac082d9c3ece09bb0bdd87fec1a0e375f219950aae18f62a39280a572ae1ab21711111c8268cbc2954abac8c87f7cc156) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e9305018277c3cbe611b277987d24c3666fe4a8bbc223484ee0d590b889e9dcf41a5677237985bbaacef0b4523799ed5c3f3d7a778b7f8787c3cbe1dd106b682d1480120d70a13bc300412fa09b50ada922dc17dd747786a785d3c189e08570b2782e3c1b1e1e8f058a9fedc1ada0b452c5b5fede149e0bd305a994cec3ba20b450ef9898bc976e0b1321db8ffda976f1db304059b2dc47720c7ca1dbc79f43b660b130eed82f6c2fb6168b04c582e2c2fe60a8b068d85a6c2eb616db0b558586c199a29c10400879f4b56e1783061c82e342fea0b80ad5bc20042df21f830b3a83234170209a106565f2de3d1235b8ae5bd034c7eb96cb78f3e825f418c60a630442857f4127254d6ac5bd2d5cd16f42ab119f522def66e1ebeb85bc7efc14fe6272b05bc237c3f3e1f4930d957cde19fe6d70b79bc301c86654f378f948a594982e0c69289b92acaf66f0b450b889d68ad66f08010f94879f43d3a5137063e834643e327457368b9462413f21ef905e482e2c2f820d8b05658236ce9515137a09b876cac26f0ce5112f504de10160a0b3b598f84416254e37b13e82d32ec6f097d21848d604435a69e50ffd8281c2c0e379704dd821ec14f60d1706938245c4c220b4d04d98350c54454437869c85c82f06f0c0104be87aec16ce0d17046087c0c4c221689069c8254c2e421e7b06bd876ec10f60a170bd39f30ad7af08a9266b85ba43dea1e0704dd9935afbaf097d0b88858441a22233f266b87aec2b760bbb063d82744112a09bb0edd85eec14f6162705f38305c192e17fb063385c5c19ce26111ac0953d411ca17650b649c95c7f261653049e9a9d43e054cd786008c404115154d78ba187c0ac9af0c010454833ec2c4e0d7106a6827442da2090d18805035e18021ebb0433823042e921f1cbbabc25f485ea217f2092941f2f6af0d6d25ab56d5e115275972f0452d5eaaae3dd111428781c1a0e09bb0bdd8589c17761f6738ab5555e19f616fb04dd85eec3d760b6704939c55e6b023922a8abc7744d6ba0d6d222b8d604450a0b671108835c2acaf08f506b6878f4185a1e7104a6826b42d99725784be8584cc84209530f819a1247f260d6d05715d15e9a2e16aaaa2bd1c8c6b0266fca22bc781c1a0e09bb0bdd8589c3ece5ab2a82bc24d4166a228504ac8341c2f760bbb0fb388cfc6b0266fd23e05ee5e2d160b8b0bad90012972f0c010b0987af418e20d3104588230416da15f50b905d65e6b0249b30fb387c2472dd79978600825f43e820ad90b6c87b6413b21e57043b830bc2d5e1daf0b208200c2c0655170bd2878d4126a083514b29325c159e2d55208b82a3c3eca15cea64bc7ca411521ff9260b831a43c327517054785d94179e1f8904ca9b45c179215f1398b85ba43c0e09bb05238341418c60b130eed9c3c48d797317bcf3827443c8e087b06439179c2c316d178ee59345e17165188ba8bc7b24a22d5517af738573c14ca29652f0b87b24822e0acf288bc7db4b18a6bc4a08bc7764d18e09f8af0bc7ca4151e2d55056782d14982e0c690f0c9285cc42e2284a50bc22a4c82e16e9310bc781c13760a472cb187744b1cd4c178fe585a2c3bb67ebcb20bc22a417660a69044a82744f3ce0a470b238791c13761dbb043d82fec2b8e0867068b87f1c190e1e9713089679c116a16c922f385864abce165305f6857cc3da6170b0b8e5579e176664e7299d5179e3c7a58e6bcf3c2d14d1cd59e785d982f4c134a0bd5062a857cc2ca6533b347357b9e176648e70547879945aaa2965056782d4c162a0825056385b1c3d8e09bb0edd85eec1a2e0a170b4b898442d6664e78f69857ccf08e58e79ce582cbad1cf09d104825239e2c264767054482d4c144a0ac70b63826ec3b760d170af38285cc1354767b8b38352496ce0a293cb352d9e11520a8932b3826ec3c0e16e90b8a87f142d8e1dbb04039159acacf1ffb22b3c5c442e517967851a8dd7c3f8a48250f035c59e1ab27e67054482d4c763d7e6785d987b4cacce09bb068b90a72accf1ffb0b8882ca28ccf1ee9231d85e9412ca1e650532821943eda7866a133d4acc8fe17c678bea8dd7c120e0d070edd85eec3b8e08c72cf85e19e11520bb32fa39a31c9f8e73a70b6e827743e6e1e0f065782efc129e0c5f05a982a241ab2081d0ad394a9c3b4d73a7b1d3821dcc48d63a784549969c2ed20d0f044782ddc3eee389f0edb5969ec34e49a73be3822fca34e159ea4d3c5d3c1b1e51a785a99fa9ac34f17df3be38313afd4f08a905d99b29c3bca17e505eb87e3c2b3e0a8906ac83094158e16c72953c26ec3b761ebb04039729ec22a1728b653ddf1c1a9e085706c782e3c894f5e2704c482004180208a905e999c2c2f3a088d2a93826ec182e16b30f5987f542c6a17351308946cc7a7a17170b748e5fc2f760cb905dd85be411820bd90f909849aaa4f0801060087aecef8608c1065c87c842df20bd93093ccfe4170270f10eed5789e180208a904be82ecc17a6670b0bce82234c09609bb0f038289c10ce0d1704cb9df0c2dd22611065c82154199216b30b7c8285c2bb21dbb0b63858943e2a15f3055e87c2ce41a44c7044e53f1e918e0c5abbe3c22a412fa0bb334e38340c2d261e9306c9826dc2ffa0a030f2f8277c9de60a892803826ec3c0e15c70b7482154129215a4b4e3d431ca38e1fbf31395471eba7608a9266385b7c3d3e0a8906ac92b1c13761ffb049491c241a922101308a52b1e17661ebb068b94eecc22a58e50f8a8ac4c61e54cc784be9931c17fa5e3ab263c2f4cdff544c78511835842b5a1f0cb463c5aac918f0b8b0bed8cfe2a18f630705a9945a4173e4b06afa3d57ec968e62472ca382e3c1abe09df0f6b87a7c16a6507aa5a3c300411520af10b7887bc416ee1db70f3b82c5416a60c250b63876ec100e2f1eaca3c22a4176662472f238779417ca17e52e7987e3abc8f0c010454825f4848e09b5061b82e7c189e0b530544916ec2b4e4fb30ed35891ea8e60a8ea123d521c2e9e0d4f042b87a3c1b1e0b53058a82f4cb08d) (ReplayFast.packedGroup 6 0x16fb1142835c412e215d13b0f85ba2cebf0c2b23afda1a46f717b5fb37e878dc15fe16bf0697835bc187e1ff70fbf85914d8be1fad212f8957cc4be164f0f329f67c17160c2b04f58256cc2bf1f290ed9963bc18d21e190f9e831f43bba0a0b05f182754113e1ee30b4a82654ab8208deb12fc3564c089425f85cc82164c08a164eb62fc5e943f5a645f042c9117ac8bf585f222fc33942c9d785f86a49335ab0bf1ec9342fc5d9411ca08df2bcf87e7ac0bf711f3de28589c124e57c304dd85eeca4dd579fba0f85a2c2dd67d9f05c5830acf55e739f8f94831a4132a161504ea5f67e1b1608db320f5b67e180208a904be82ecc2e820af10b78827c43f6e15f70f87829041ad20a770407859141ada08f52dae8589c3c4e09270693826ec3b7617bb043d823ec170e0b670b738345c132e1da70b7d8281cbeba0c1d0eee858f42be64d1f049a834d43baa09711ee8878a43cee1db7042c8254c2e6617650f8190c7c2d621fad0ff18ce1472061f0aa18fcd7442fc60a0d0b3c8588a9a3f095311615d47e180208a90f4882644126e0d6d2dae8f6042ce1711f8600825f43e9a174d0f7a85bd4141a160d1cf05d87e13320a99058e5987e12fa0d03044799bf42dfd6a1f8f9487994e83e168b0b758776c13aa0b1305ca8cc546f71741f854585d6cc83f37b92ef75107e180208a90f4882e44126e0d6d047a89494522a0c2cbff7c7994dcde7619138a88ea46f7157ef8f328dee42eb6168b0b7594b52d7df0d9d397752fbed7660bb2b9f7cd60419ce0a7b063d88cfcdbdd5def938a97cbadbdf0a7706ab829bc19de0baf0467879bc168a515721c9527be13161e5ab8f7d2ecc176551ef8bb2821bac3df08a905d9827742bba1e0f04ff82da43ee6097f04ae94772f5df1f3d044c56bbe18021ebb05bd9e5c2e5df7faf35f088ea4ba6542ef8f949f1143b655cef8f6695182d9df0a453e32533be2d16165b1902553be10021e7d055a85ad4131958ef8f94832a4b66548ef86b6823d4a8ad50ef8fc482124f2dd40ef860085d343e9a090d133f53dbe10021e7d0bac87d643e9e1645067c56dbe195616ab0f5585a2c1716178b0fe590ebafadf094d0454825f4e28616f5053487c0c2d923f92bcb7c20043e52165b04ad85a2c17160a8b0fe58772c4d0a0b80b737db1bcc1ca164536378a5942eb608db0b4582e2c13960c2b3f97549be3d7616fb046082b441ae15c6f9510824cad8df16451bdc97cbae8df1f8d0bc687f043b420b80bc37c5914c35d586f8b9889782d0df1e7d3fd787e342f1a0cc30f9697ebaff5f1f232faa57ebe10021e7d053e9839490d2165b0afe876842d161675168c52ebe2c361e1b05c585e2c875f095b05e5906babb5f63e928d75b6be12ba255ea6d7d25a43ba26a950f9885fe499ae2eb9044a9e79c11c608b8a8d7c31b4c35f16a32f97506befe5e0a7cbf57c77742c315eaf8fe5830ac2d160b8b04e58362c4e2a0c28bd57d336c3e515aaf84ae9455ad55f0ac1066852abe3cfa09bf15e088ee42bf942af86558306c99655caf8b4582e2c151674af938a992caa95f1f8b31f4592be18b2213b2f979e9a42dd568af909d97cbc2dd670f131f4582befe5e166529d25fcbeae2a1f28af97d796c193a59f92ded954bc3eba17370b07822bc3c7e1eff0eff8af04b696296506728299410ca085f2e398337aaa5f08a905d99199cad9e16dd0f6e827743e6e1e0f065782efc13fe17ff3f678253c19ca1f2934178317c14ca2965260b831a410021f29289b831f43e32745704fc87be4dcb251890fec876e417160d8b05c05a0be8b9e0adf0fa482d4c1802097d0544820742b4e1da70fd3826ec3b760a7b0f5d8219c16ce080704e382c742e3a092906948208c146a08610f8185894167208c0a2e7c7ca410ca2965260b831a4132a6e590adc9d15c3df17ecf8f948799452ca4c17359b831a2ad9f7997279b85e9412ca1e65053282194706e714ea967c7fec100e09bb0edd87d1c2d8e3caaa667d233c3ff6080704dd876ec3e8e4ac70b6388aaa919f09290b94835242e92611504889335c3d761fbb0b8a826ec10f60ac706638f2aab69f09bb06a385e12969f0bb33ab8824a42ca61ffb0b039882413760a7b045987d1c2b8e0d17048b9f4cc9111694f8fa482f4c3e39714f8f94822a417664df70ffc8c994d18e4fc71a02831a43c327a0f3a2782f942fca0bd70b7b8357c1ab24d3b0fa49e3cc14222efd05945d13eba760c01045496e3c2e820af10b7887bc41a1e088f042087ddc16ee0d5904948201cc4121dbb06c385b1c79827324adc7c22a41ab2408f385b9b5dc831e1e9f0fcf8297c3e920bd33a3d85ba42ba21f090f1e9d5c4125250490b2987fec2baa6a7aa0c7db5dcdd1e5f37046f5ba3e1152428f0b6f82a2416a64c8f0b7492b1c1a0e09bb0bdd87fec17765ca6a147c25f4dae20bfd3447978ea991f15d10b8a878f4687a35b9308a8e8842e0d688f8fa4857442e2a17090f1e94122811f088d0b889743c180208a904be826d42b6a1ebf05cf835b41a9a16270693826ec10f61e07050399fc2ba1f097d05d99583c2d261e930b7f8277c3cbe32b906b69002416920b290ffd8581c13760a7b0f038245c920e2640ab07de8348de642670f4f5e83e1a9e1db70ba78313c3f1e08570b2782e3c1b1e640f044685e743e7a17dd063e5903e149e0a9d05e982d4cb96e500f0f1e9129aa01f08a935fb87acc2d6651b30b1a898442dd20d170ae887a24137617070b0c5afde11520c17050b826ec3b761e070f8385ba42ba27cb6a6fbc7ca4cbee51850634597de11520bb30f0c87cf4e1f651f6a4fbcf7441ada5556a8fbd2d1ce8ee5d3b28bb9c2dcdaee46f7050f85bbc713e1eeea37bc25f417660d5905a2993dc17460863067f8297c3ba20b152dbb85c14dfca33650b23593de11526f770f4f87e7c17a61dd10fa49d1ec2dd208950f1e87c24a0916f7785d996ddc93ca1df30af99bf943da66ef8adbbd82dc12220a11308a8774499ae1ebb04dd85c1cf3096d7784be82ecc2d26))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xce55ec09689563820acf05a28f74363831f291a0293f1c2f3a71f51aee70706180208a904bea8b041a821e9104c882e44196e09b70b1b83565c5820d6d0538833ec15f616fb04dd876ec2f760b6704538249d258208f506a6828b43c1a3fe0c960fcc0412f9e2c19c1b824db45830c010454b23042e820af10b788343c111e17f706ac878a43ff60a0704dd821ec16ce0d272d598e0dc101df8c184be926cc4c22174d1b80996141365c8c1845482ecd9a8216dd0f6e827742bba0bbf04ff87dcc12fe0d591c1b823fc1ada0ce504be8584c11ea7ebf0644bcd05d68209bb0b1387c9c17ce1f4d04168210c2dc5eb41860087aec10ce3b6504607cd06168a3dd10ee882bec6a860c2cd1a0c9d0478822594c1a0c7fec140ebd4184dd821ec3d760b6706939c55b9a8384410bef834fc117e083f06ac83395f2820d6d1c1b828fbf283d141059487fec140e09bb043d87aec16ce0d271ac0903bba28317490fa48357d2c820b4506a2829bc2bde0d1f04329a31c157233f9057c8776c2fb2168b1448659061802097d6e2087834181a3837051fb890411821ebb063d826ec14f61627067387c0c6b023700f120c25f44e8299810f688210c55c20d70ee20c3005a88209bb0f5d8230419121ef532b485ca3a8830c010b13a14042e9a3a39046061106180208a904be835656f0209b50ada82ed4157e8f8106a68589c124ed48104dd85eec3c6a1e07043385bec12e216e904ccb3e061a920b1cc7c0c35b4706e1ebedbc0e9c05eb02177f06bf8e0dc2cfe0ce52d1291c243ff609bb0f94822a43c0e16e90f0c835241652ab011a0293f1c18d271f50fe98cb6b7b0308a9067d85bec137617bb0f038301c50e9f581e3808e0dd4b020d6f06779e4fb4b035f2f574082934121aa981067294acb33031ed126c9835c3530316ff5f4087b4419ca0be30b4f835141ae249490b7d9f4fc2f763f82df40c3005540208c15b8087aeb5d030c010454825f41766b4810bd290c25a902f48106b68353414860af5550082ca43ff60c0704dd85eec3d760b7b0f0382e1c10ce16fb046085ba44c82093106a282d8417861f030f3c8264cd29df4818b7f94acb6903d8815c4075206115216270693826ec10f61e0705038a1d371030ce53b1b762061002097d05d987a4c132616ff06b6a3c0419820af56b8083534f66e0aa106938787c10f6d20105038797c19ca6fe4c780ea80481aeb701867289243ae03080105c08fd843fc1a701c380b1c06706e4beec380dcd142efe38370b7f99bf4c27e5b5cd580c5fbc168a1dd12d3c7cc066e0235c30ba674c06d6660bb2c980e6804ae7de30184008776c2fb6168b05c582a2c2d567ac4ce80c25f415a20c710b56b14043e0615d37b008c3cc1a3a1eed0b0c71407d202097cc280c300419f6162706b8824841a99e9018b218290c2e41c9018600822a42c261ebb0f0385a1c164e0aa70ff3823042dd20acd058682cc4197a7633208473807a40215b945007d80617660c350b1a85754152a556906b8857cc2d5a1ead0be987c2b340317612f979a393540317493c2f728062da24436c500da31c3bb27171710074806d18e1dd9057c7880610023f0105b187764182a332905ed82b047371ec018600825b4c0bdcc0184b69c47b18031ec93c7f832741b3ac400ca00c22a41ae2471311ae7100750021f6f74007e006176615f30b299e11b3003217305457a006bafe8800d400dd07c884a5deec400c7ca414de0cef0bb78355c3cde0a770467825bca0ae59ff1a02831a4dbfe43ff0bd2823942eca1faf043783054132a09d531ffc89942bd543ffac6e9437416c66a40b6ffcd60419ce0a7b063d88cfcab5a48ef21c9567fe175e0b4539f7822a4b44a6dfd06b687744d6ba7dd7310188cfc1a220d35041a823943d7615bb063d826ec3b760a7b067d8589c17ce0c1706338339c3be61e71054c9c95af1ff4bab23bf8c994680a167d053e89754eefe5d333492902cce2fe567ebbbfc7ca43e7a5d7f063451dfea6fe557f06ab82ebc14ee08cf31bf54dfeaafe1e6eb1bfc2d14a8fe7c7f275f575fe3e520ca90f74994ccb1dd557fba0f85a2c2cb67fef0b3e565fe12de0cef2d57835bae2ff4db33d2d859f414fa40b330578d9942fb54e7f8b2d8776cc165567f84008776c2fb63d5d0b4582e2c140209e10bad8586c5541427fae9985e32f8ff08010f3e85d643eb27a530647551fe10021e7d275f85d643eb21fcf0f9782abc135e65bf0fa79796c15f21761053282194139e1dcf058a96efaf77f175d3b5556efe1ab2300b0fca8797493ca2611045a85f1c104e09bb0bdd87aec3c0e6f36b2dfc5e9466e545bfacdf87ca2f37f52cf0b94566fee17e6abf0bf4962fccd7e09b0b0dfc3564168a49f6bf5fc5ca48be61fecb75fc35b4a27d4ebf8ed9968948f6674e8b35fcd4543f16084b056d8ee0ad57f1f290ed98202c16260bdb0fed820ec4c7a098b0bc58212c12960d5b0fa598ccca17d58bf8ba585e2c1ab671f4b85fd68942cf950bfaf9f82002c17f174f0f4793cfc2c9d5f3f84d89aabc2b614f3f85a29ed5cae7f17612f9785a3a8e7f1db305cd8776c162617dd05f982bb2a67f0d5b0bc587f6c52e57d3f8600822a41ae23681067d8230413760b091d9f5e4fe111a0d6d25f783394a566763ea89fc2d1496ad613f8f1a8349c43aa5adeaf1fc5a8c97de7a3f39a25d8fe861221ad1c918c754d3c97a3f8bbf8787c1ada0b4510725c8fe2ec21711308a87aec2b760bbb063d826ec3b7617bb053d87fec2e0e0c17064b8319c1a0e1717067393f7cbe5e786f0bbf9c77a9fbf08a9067787dbc175e465b0b7483524d7bf097d0672898449f0a09293f8c8770c2b861f1d05f685acaebbf17a5049482a243f5e1fa504378984410aa4888b8efc788cc9e951df85cc888143f960c2b0b4582e2c3bb608db236f8788c741946df9d069af84d5bd5adfb4b285ca2d5bf3a0d1bdc90d942d1d52df8600822a412fa751f330f9b67cf6be09b50ada82ed43d7e0b4d06b68589c124e09bb0bdd8781c10ce) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8c0105b885e5c2f6e0cf704fb8283c121e170f05fbbfa4543220b63049695383432316774f4882d159d21fe918bb09cbd418edde9192b98772b3d231e7d18b98f884a9c1ce9184b6abf846b020b670fb38339c137617bb053d833ec1a0e0c7b1142a5003352308a90bcb859a52602ddc0c548c293c10ae15b70edb82a3c189e9301479070a4612c6083d2d627f2463cb29a20de48c20043e5208910648826c3592315fd0f3185f6464c1f491ca488881369230a450b2282ebb29231fcb0b458776d4c21c49185ae971cb09230d3706078af042cb6095b05ad85a2c1716084b0545823ac3bd65daf29b2782463cfa15e30f4285a142bfa17d906028b3c415f1ef11864e9b5c35e2349ef0b1573c46974afb20c788c7765d022b9c0db88c78d411ca17650672a60441a9e0d8f05c78313c2e9ea3110b27a744419f609bb0f5dab444149e233f06b6a14434623086d2f9785d84922a0a4f2dd2b64833a23cd110527ab44618dab2a0e688c22352a221e8f1ee887eb5260195118eecba0443f5a95c119fc6144614ba5556fc88c584499adb91184ca8dc7bb2230d1949f066446132a1f89044c6a4461802097d056c87b642f6e082f0b17822bc2b5eee1105ae82a3c10b2d011052e824bbdc23f61105cc8356530220a8efb08c7ac5c4220a8f6908b1843cc231e6d16e86984610da2972e308c7eb4c84a71850454be044bb5e092f6ee0829a43dd2a2114d1082b3ba4230d4505f187b3bc42308594c086884613a237e106b88f7442f5a7fc2ee08c20043bb20af938b8827e4170216c10560b7b84100a1f45055c877e388230c6d12ea976bbf02317610b88946bc125d98118fd6a3003d0231e95055c8d9e3902317356cf0620461ab27344f808c33ec45c2e010e808c31b417c2786ef008c25f419f616fb04fd826ec2f760a7b068b8585c95e1afe1e6008589c1a4e09bb043d8781c1a2e1e17114289845d8021e355df0ea7842b65dbe185e983324eba616b2d5f0c25f42e6a1e3579f0c26cc2b6615d3164164f863e52ede1048c831a418565eaf05c5827241b1664b2f6f0e9784b95ed5e0e6f0c22dc155e093f0fd69c7bbabc31db304f58256cd1a9a5e18ed985bac2cb668d4fcf0c258ca9c1b9e1a3e085ba3b3c325c30659667863c621f3d06566a7862ca64d1ee4f0c2c54a59d89e1ff7087cd46ebe1e070583826ec14f60c17044bb4c03fdc3097d39f282ecbbdc31dd904e267b861152f4e105ef85efc10fe47090ffd8201c180e09bb0edd85eec3d761e070fc38351c3e8e0d170f3d8361c2df60bf923c2bb385b9c20c710ae885ba43dc60be31a9282c7bb9c30d3105f182c7bd9c30c0104be823043da2c760fa70c20043cfabd610bac87d6411b21fcf0557826bc8e121ffb04038301c2c0e09bb0edd85eec14f61ebb0f0387d1c2b8e0d170f3d8361c2df6091777b067d86b7d20a7cf7b0c300412fa4785130887d3c3c46b3610638bcd841182c7618afa832258a0217212f8487c0c2e720cc50ae182d4c6e71f36186988c02b66c308a90bc8857442dd245530ee782194122a22f0deb0fd584116e090f25f78a8144baa5daf0fb77d58792c21e235cb0b1584107ea5618b51829bb8ac30c012dae835b54681b961a3848581c14f60917213e8917b92c3097d05d987af4680a25d531ff8c995a4c2ec610f498264c2de6170f0501823cc8e128f210ffd8301c137617bb05138219c1ace16fb14509da5467f217490eed85c742d160b3d0b5e831f43c32340ce930c20043e52089105488cfe417b6098b0fd5b71861ac609150b027b18610021f296030833dc3c020aa923848cfe43ff60bdb04dd8262c1a2e094b0fd585d4418ee0bb30ef98358c122a15f30f0287b4c3bb2331f1879701871e4295a12ed7829bc180208a905d991c243ff608070603826ec3b7617bb19fc87aec3c0e1687068b879ec152e16fb0eed85a2d9b4215d10f6885ba5540208c10f0c824c44c821fcd56d0836642baa1e5519419fceb5b430b3d3afe7368618020c7162d0823041a6265accad0c7ca58382c4211942716862bea0c890b908576417c695c0ccd0ea68565420d6ed4d0c22a41766f2a10f36b2a843bca0be50bf287f942bde1dd106b8833ec15f616fb04dd876ec2f760a6f0f5d8571c2c8e0c072f9785784f1e609050b82963942bb20c6328b4b8c041625caa19980905248e11f2a1e950aca86c84a5daee950c22a414de0baf122f91c243ba21ffb04038301c13761dbb0bdd8781c1a2e1f070b7d8209c4c22465b063885ba43d32173104cc9fbc4116998a184bf99094bb5e176ee450c300416ce0ce704dd829ec3ff60c7b0b9482ca419126b90ff90c2f4c3e920b290b8e8e88c3ff5af218f9487c644d198f218454822354e42fb2104b4b0704129da7218454879a583821f8efd90e78842e9e0d4f419088a143c0e0d0704dd85eec2c4e0bbb0fb38e0dc2c9e0d6d38ab60c87b242dd20fe90c7ca538420c68ee90c7f4c706e60bf193293f1c2d1e1f6d0bce859f414fa1ddd3b0c82cf414ca56cb05a98363bb24317a50f1a85d9411ca0b8f0b478363cbe5ee1211c1b982fbc243ce0169008593c15720d6d2aab9d194131d9e2184548356545820a690f74a6884706e4bef0672a18857442f4210ff7618861adacc20fd10c2d152801ba2185a28274564419a218f948d01418d263ff5de083395f841b22186b885bec2f760c070b9482ca42e927d3efe10f1084706e4bef561067086172aec21848a827535843f4216610c7afc2dfe5b56fa10c57443e121e3d24a485ca4186a283ce210c2afc3e1217290ffd8201c180e09bb0edd85eec3d761e7b0f8385bec134e38370b3fbbf042ba21e3d1adc85e7c14ca096ef7e0c59fc2ba21e3d0b0c82054186a09d506b882e543e3e33f925cb857652b81bbc184978339537831f090b948201c180e1dbb0bdd87c1c2df638370597835b42ba21e3d06b8830d42c31ddc1e0e08795c10ee0c2f0657824bc1ab27fc36ae0c7db5b38195c18eed82f6c2d16098b0ad587ead73831df93677767063fa6) (ReplayFast.packedGroup 6 0x61150508824443d7615bb05dd831ec9c7609bb0edd85eec14f61ffb0b838305c192e0c670b8baa0241ade9809b5ef9196d5401a809843a87e342c360b8b04ad8c813a013097d05d990c243e0615d30f71a20448e120bc30ffd8301c61e609bb0bdd822cc2ca61e0706a38345c2df608270af992c6479c1bbf18f94ab3c42d160c1b0b2d859f414fa1f2d051e87cf44402427ef1f8c77cde9e209570496b47c54be20ce50f3787dbc19de0d570bb7829dc119e0d6f06ac87975a541a5f18b47bf3c413c2bcf15678974cc2d161f8b14ca82fac1836084b056dab343a3e317610537825f417661e6f0fb7833bc1aae176f053b8233d692217af4178833943cba611506ac886b43d7615bb05dd826ec3b7617bb0be38279c182e0b47068385c5c4c2215f30f6992c642d660c431cc160bc62d1efcf1ee78af3c613c67164ee78c79f529a209e337c26b3c615161fcb2e99a5343e9e31e7d041e8cc1c2cf994f1841e8258c735a167ce278c20043e52c7b10ba9b0dc419021f11044882a442d220b97052b8575c166e08b70b5b85804160216a97bb8879f43b6617b30461857f526e21f5afbb8f8dc414c60b1305ed87f6c1316178b055d8356d4d6287b153e882e6410b20c590fcb8339416bae431731864dc613167fe0f1b8c598c10ea6ac4e1b8c20043e52afb105b885dc43ee208f1067885e5c19ee0a0f048785c3c3c02ec7105cc821642eaa15b70672876cc2f66afd145388776c17b617db0b458262c17160b6b0bad878ec12d616ab0f3ea69c41afa08d3059282d75ace217617d38831dbace30c777d3882de459d60d7705a988c7bf4e31e7d0fc685e0c13f19a718f3e857f42d860b250669629c63cfa1db305898258c10160a630461857f42eb6168b0b2d91cfdefa21fbcf638c79f528e20b1304618298c2bfa30e1273f651c617b617db0fed8262c1716178b04b58772c2bd60d5b5a68b934419caa6b104ea8771416ba169506bb82a2416a630f3277985ca42ec27fa9063b6bec69d7e1e7d0bcc88814185608c305c5898f411b6edd0e3d8c7db5c76187b18bee96193f7630c0104be856d43b6a0bb5061b82efc3f7e0a7f0ffeb1d44189d93b186a285ebbc76308010f94876cc3be6e73105b885dc43ee208f10bcb85edc19ee09f705078243c2e1e1e0157e8ae2c416261ddb05ed85f6c3fb6168b04c582e2c2f160b6b0bad825ac3b9616ab06ad8e8141106a6b1465885fcc3b8a0d770472b9ac414fa0b99042c821756f2215b6f358c2cf5f561a6b18ed9833541416167cfd58c79f43b668cb10bf9856f43b8ae4d106bb8339416ba0b53415887e342f0609f9063b60ac62ec25e1504be898bc3e0615d304e1999956f218cb18b3e88c1c10b217550429856dc3e4a0d770672b12442eedb8b185318258c3cfa1db36858aa4c42cfa080b159882c4ba1631db305cc8216419aa15b7067282d751fa2d9310ed982f6c3fb6098b0bc5825ac1ab61fbd0bf9bf343ce63a7d105cc85e643f320859062c85d5419aa5419040087ca43b661f11044882a442d220b97052b8575c166e08b70b5b8580416021f97067282d758522e4317318be4c42c360b8b04ad85f6ce6d21fbcfc98c76cd2262d93185898202c3f7aa9318b2d8796c2d16098b0bad85fad59a191318f3e8776c17b6168b04c585b2c16d6175b0bf5857f43eea15e304c687e343eae1ec30bb0b4b43cc631e7d0ed98298c16260bdb0bed87f6c13160b8b0bc58332c3f56096b0b2585aac2c360d5b0b04858143f7a0b570bf9b30c43f1a178304fc8255b986317610bf0acb4419ae0a8905a9b7f43c8631e7d0adebbf4414c60b1305ed85f6c460e098b05c582e4c10a60d8305c187eac2c360cd7367787e3415120b570bb0b7f462e52c49164f07bf471fa2afd1860d9ee5c2c358fd1f3e8bdf469832168b05f587dd4b7d1e7d19598879f34fa34ebf040087ca43e220b97052b8575c3fae0b37045b85adc2c020b010b54876a43cfaadd10b2d8356c2d16178b0bad87f6c5419edd19e8a82c4b5ba31e7d0ed9859f4101617f3050582c4c3bb60bdb0bed87f6c1076168b04c582e2c2f16084b0b6585d6c1996096b0b258772c2c3615eb0fa582755792209e30afe821750da21f970b04833941ab2b791066b82f14107217830bf087e330da3bad105f08255b75a31e7d0fc6830a410521783068485924124a15c4d968c20e41789d2d18fcb8312419ca0d592b84832942dadfcd18ee2ade441aeddcd18af983255f001ecd1ba378200359a31e7d0afe87dd41986098cda68c76cc2fe6167cca68d2ebcd0dde4d1840087ca42ee21f710fe4856db71a3175b056d85a2c10961f8b21577234610021ec105608201361a30c0104be832d4136a15b50eda82ed42e061fd704fb828bc3f7e0a7f0ffeb1d442c8a1e6edba8c7dac1a761f53065279d46f5de0c68d3a8c30f41031c7518672879741ab21fad45a88788c9c6e0abf0b51879bb16a375c50f5f9c614b44a9a510eed82f6c3fb6168b04c585e2c2eb6162b0af5b65443bba7ebf054482e7c3b660a0b1a0682f8c2e3e57090baf87e9440add9518b09831f47fee0b3d0f74bfc843be60d155b28ab94413761ffb05f385ca5c0a216e30af8a31442f220818d728c22a43c0e086767c085ba36ca31e7d04f1857f414c6230705c98214c173e0a89058a9e6fb34a30bb305898cfe418c60bef2c34831f4167a1dd14628b81443ff6080704dd876ec10ce0d170ed383475d0a22b12c628c2ecc3c0e09070583826ec3b760a7b0f938319c112e162d068e858f45625e85184548594c2fda1ddd049e831f42dd20b3d67c0781465b8208a8d028c300412fa08c1058682cc42e925aef190982f0d9201cf918496a7a431f230d77060ab7b836f230a8905a9971cc999de7918432829942eee6d7106bb7ee462ec261150f5d831dc13761ffb59c8835dc3ecad390d9c8c2994822dd391854482d4cb8e648ced1c8f16443d929a916ec8989252601dd919c1b82dc42f6e0cf704fb8283c121e170f05fb835653d220c0d5c40716471522)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd5c8ec34fdea43b3ee7a95434cd60416ce08e704dd821ec130e0ac7060b8331c16a64f3b0600898bc17a61f15066282094184a0d211e607dea6182a1dd943d48788dcf53a3892daebfe242d7d87a99c0285a2c3f9615ab05358cfe417b61fdb04c585e2c3f56096b0af5827541ac62804e1d4e74a59b52084f5ed4c5d75bb53491944f0676a63c4689e0f6d4d3d146ebe5e08e6d4cce157a5293295e54b16a42b6e4c657f94b82a38b53bea925d2a66a43f2eff29066b666a6440a89a90f11b1725635189a992eaa42a44489b1a985918dee42eb608db0b4582e2c2e360bab70146faa6182a1dd9515488814974ab0a94e548788c6f7208db066d82e2c2f160bab0b35a3c443e8a0b8f294482e4d25521e17043d8349d65535b5d1cd98593b25530bd30f5978aa66a2a37c4d154c20043e520891054882013795317ab519487eab3953b72958548788c6f72175b046d8336c2d160b8b0bc585eac1756166b478887d15bdc252890af882e4c6f2e17290f9a9ff93615325d5208ba42a66a2af388f054c20043e5217710478a3e43fe535e1521558d60416ce1f6704dd85eec3ff60d07208a6dca610021f2905cc83354440a17710478b7b841aee521521558d60416ce1f6704dd85eec3ff60d0763e464ca63cd6096b5194c5a2c1316175b05ed8e6137a530c2b23af8d0133a5308010f94876cc2dca09e50af28275c11ee15df0f5485e3c2eba862905cc83164b956223904cf85d0c3bb2de291bdc85d6c2d161e4b0bd5879ac180a08056f7082d8c56c1de298f3ea112464c20c3f0f31835b5068215fd0b9485d6c2be2168b0f35b7b830c53213b0b7587bac2bd6168b04c585e2c2eb61fab0fed8dee4d8dec8d11f80bc32413c62b10c114c5b543cca08650532a7f25005294296a148257c2f1e7bbf04cf750a6670a8428ca14db1943f2e16d73b558335b08531eb167888788c164637b90bad8236c2d160b8b0bd585c6c1756c5c97014cdccc2c9ec02986b6bc723005315b706bb85ddc98ca76aacfe4c213c3b3e7bbf05af73f263d6222855de4b1f259e22084f0ecf85d751e91c7c98adb835dc98ca8f48dde4db1943f2e8f49066b7af27e792175b0b4585eadb8c1f3c99bdcb8f2412aa0d63704878f263cfa15e30afeabd243f56098b0f75bb0833b9316eb04f585a2c1716175b1bdca2d236b9330e11bdc757261ac67c650b0282f642ea1c5c98bae83565fdc1f9c985d98781c160e09bb053d8305c112e261155c47c72612baa3891292747266df209eac8e4c76cc16e60d37060785cbc137e15ff05b785915f59235810fb385eec1a0ee6c90f2785d748d65e6c9842c87eb4e83e2f9115e07eb263f5aeac8dd64fa32410fa23b91bdc7ab2765920b99042c8793c2ebafee0d964caf042cb61e5b04ad85a2c13160b8b0545856ac14d6175b3a0f87eac12d616ab1bdc8793c2eba5e15042f82995b192081f30df8f6e43efdd8c9860ab7043319378dd2e777a32610b28b4918dc821f311933cdd04007c32614da64aed864c5d6c11b60adb0b4582e2c10960b4b061587e2cd989df49af97a60046a29ef49ac62877bb5e9317d90f31828131e931f653d727dd2612c654d4dba4d2bd5f6922714cba4c272c2f96168b042585d6d9691fb49854587e2c2d16084b059d82b6d6f11cb49845dade2316930d8b3a577cd2619561eab0b4585e2c2eb6d848d1a4c2d15cc21c3498f66821b42c8a0aa32f97b7a453002351551c8735263e521fcb0695b9d436a930bb3059e87c2c8539e549bac2825f34a93097d063c82d842ef61f7b0bdd821ec2e8e0a670fc285f0c3e39f14986b8825c413a2173106989af5b4293be4919028256ca1de2e64df24c20043e5232050b2d8796c12b6168b04c582e2c15161fcb0695858ac3b96ca490fc48272419420c6943c4879454ea1ca49840087ca43f9216c105f882e0418d208a13d77709263f960b6b29a07f12761a20c4ede24c7f2c1856168b05c582cec11b6b788c624c596c12b6168b05c585d6c2e76b788d224c7b34125af9e0c224c2d8c64c1f84984be82f0d5091d8498f9dade2330931e953078bf48350931dc305b0721263d760bbb04dd85eec3ff60d071baf91c2340930c6d76c470127b9a20bb2c024c36757f11ff8985b1953537f13a98935f085d6c11b6168b05c58596c1856cd88dbc4d71bc54420d330f3e85e4c118615fcc3c4c200417020a8b0b458292c139653a0d5c4cafa41565cb8984b1824b4b9ddf3898454a2a4591820a690f74bf243471316270693826ec10f60d170f0b8984577c1ed8984ce8328d5311cd89eac485e643f32c588dac4f96243e51d5898b3ebe62414f9e5898feb827dc18d1c5898f948255dd311f98984ab828f43e7a1f2974c4c31dc18d1a989c84485e9415aa16d55b4487c44172e0a570aeb87f5c166e08b70b5b8217412ae1e65053287e5c19ae0d595bc86da27e5120b710bcb85edc19ee0a0f048785c3d351259610adb66a2618ee0865053285ddd89220d76f944eb225251209e3255764a263b660c73275f68a26180208a904f8876dc3cba1f7706acbfc83d913c41105376b22789121ddb0fed85a2c2f160a8b06ad976bc5782c888e244c79f416261e834c446e22610ca0a65424866227511288892ed76a22616dec889863793afb11130a8b0b458306c2cb69f60c844c7ca43b661fd347848237419ba0d37060787ef59e12164505b773c26a9d20b6ec784c7ca43b66ee09057285b943dca15e504eb8775c11ee1ddf0b1f85cfd3a120a450637879f5a21283095648879f419860ac3508485e3306131e7d0af088fe42fb229c0ce84c27bd6212a5090bc7831bda212950932e2886832a130c3f0fb6963134a13085904ea85bac13d6168b05c582a2c3b96161b2e99830a5d9a20828d884c591418ddd109856dae344109654aed084c306c1236168b042582a2c135663e90f7c7b82789e208450622829142c8a1ed571f88220c14de0957063b879bc3ede0cef06ab85dbc14ee08cf5a4885ebda412bbf10b477482619ca0d590f2eb40242ec2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dcb0414830a5d2720a5d2a7a7a4e611ca17650ecf82d7c17e21f891a00744e62cfa1ddd04ae8957c11cabe39041e85afb7c7308a906b6823d4db2a094d0b6692b0c185a0c1906c4758e619ca175d112f798e70db21db2d31cea8e4111aa9890f119afbc2d46168f0f2ea2043547390390422831142c8a1e4505aa8235415aab4910bd7825bc3fa68fd9119f98bd43d760bbb063d826ec2f760a7b067d8341c19ce22851ac082574db5e08e50bb287ebc10dea14906b7877441ada1e710b989f75b20731fd3701cf1f651fb2096f2abf8293c19ca4ebf0f1192e95db51afd9f1f48d7548b7d8fd9f8cc85e943c6a09350472833942ecaf658e3ecc5d8543b2096f55eca300410ba61370b476af663cfa097d05d98788d23b21ee30fa18914c1106233f0f5d856ec17760c7b04dd876ec2f760a7b060b8365c2e2e0ce7130887c0cdb5e17a50eea85d9410de1f9d0ae9832cc2ca615f30f8582cf414fa50ef2434647662d1e5c6526c268766be5e37b92abf8788c2eb608db307285a2c171616eb0b2d830ac2cfa4ba538ef953d42f4a42eee36cc22357f1186d99a2f953bca756161aed6cc20043cfa0d8105ac85d643eb20cd90b2b82edc3f6e1fcf051787cbc155e09af4e6c859143e9d9cd9eeac832743e9ec8d90bb097cbcf0de1e2338ef984dc191e1e652c7793dbc1956168b61248773c2eca54f4e46cc7f4daeb20c8f06ce879943c5ebf6978cc8788c11ca17652c778273c3b9ec2490b45832ac3cd64f6f0ee48b3abaeb30ce553acb54643c5da7598ed985a8c1ab2b79104e78299415f20cab055585aac2d16098b05c587f2c12d6095b0bed82c4ce9b60a1505f985713bab31f4f0b2287eb592b20c8f42ac85e9410ca0a650ee78273c1ab21e5d36b861567c2d20aa3067285a8c3c5e175d309bbc66392b31ec96808879943c5ee1690f11a05642ec25b6f27b7605671a321e350bb28773c14ba58ef612485a2c2cb656fcfb2ce49643c9e168f06c78b15c171e178f0adb8213c3f2e16450fd6ba9663d62b7111bdc85d6d6b32168b56f487a3b24b31f290ed9a316588b208dd066e834dc181e09bf0aff82dbc2c8abac8c62cc275c11ee15df059f831bc2c8a9dc9109d7116671fe08010f94b7e642d020891054885a4412ae0cd70b22829743f5a805905ab9bafd29e21e36c02cc30543bb2bca9040277e67f73216450f2282d5411aab4910b37831dc3f5e086f052e87eb4dd7ea14906b77ee661002ad9904c0831dc1aeee4d10bbb82974139615cb0b458262c2b56175b0fd5a3c446f721677375f87fdc10dade90d6cce36642cde9998c6cce16643f5a557edaccc5d6c11b6168b05c585eac17568f10c2ccc29743f5a48ef522485afb3333095d0fd69e3fc3c46ed19296f7c66723928d190b3787d3c12ae0c770637823bc14babe99cf4c821657a319e998fd6a4c64108a0c455a4885ebcdd7e0c01045482ecca0ae98991ac082d9c2ece1f670673826ec3b7617bb053d833ec2e0e17c70f438341c2e2e0c7b1308ad26411820d31190985ba414aa08c9045a961bcd7e1b499845482ecc2da20c710b9892c642dd215f3044a85a24e58998998600825f442fef01151c49b6bdce3217810486834c49c6e0c710b7a827443e0677c55a8c831e414aa08c952a496bbc2bda09bb060b93cebce330c0104be823043dea16d105a6831c43c1a17310f81ad464f06e168904dd859ed94019319c18caf46518021e23601460c661adedd195e8cf76a42d1ddd19c6008788dda33afe14c646b466182ebd410f0b634662c8a38ff6a8c6d46773c208a8ea8cc7eb536d2ace9670c821657232bda90bc76e466b74ae9196ed487e5bd233e1190f7b877bc109e9da91102986fc56e616bef08cff8650432220533afbd243fc33ee1928ef859dcc37e1ff6f70cc7a3cdd7e164ee70cc20043e52e1e94af4ad064130217710fb8823c417521e010b8082aa42cee0a5d450c9bafc3fed8a198f66bf065bd22a391610c856dc3bc26648e10cfa06411518219eed4856dbf8331e2376d4a8e242b6e7b5d7a0c9a5839833165b5ae494cfbe8331e134f486d06788320b57052e9bafdee921e36e20cf20643bde0a5d4c0c9bafc2d7d98198f66bdd23d033eda96fb48d60390331f2949f487b24aafe741f3ecfa3004193a168b05c58788c114637b906258792c119616eb05f58596c18560b1b04cd963bc15b60c69042587e2d39d2cb89066687cf464460cad05faa8e24db5e204330af64fa739d2c3e8f1f4f7d25619237b8e1f4ed7a43d1ecf1105a28dee42eb6168b56f4c596c974a7b571ce58593b6bd3175d4ed4b3c432bd309d7047b8577c13de213b0b75857ac2d16178b0bad9d07c3fb637b90bc785974c37e21a1061f787a63cca08650532a7f2528528029577485e3d91d2099ed774eeba43c46358105b387d9c19ce09bb0bdd829ec3ff60d07063db3f2375d3e2e90f58b17243d1e4ba545488dee4168a7b570bad933bc2c9de2e9864ea278547129ce945488dee44772b2a8ce74ce70ca84a5f2ed674c20043cfa0d810bac87d6418ae0bb70be7824043e020ccf4bb4a23a43cca0a6506478273d91d3175d7f94623a71ad21ec95fb48788c168a095d35aeabf84a5be1e1328b86fda78ad21f28efb4c2d9c3ece09bb0bdd87fec1a0e375f0b949eacc16519769842c831642daa22050fe585a2c14960cab12c566da610021e7d0ffca85a41b0217590fac8315c176e17cf66b487e6418b20cd5110287f2c2d161e4b0bd5955939ad3f56946b4ef6a4191df5698f9487b243cca0a5d58b48788d8ad30af9065585aac2d160b8b2ebf87f2c12b617db06349bd6c1625b169d1c496d75ff120d2ef0b4d2eac15f1a169c114b0ea43d92085947348275c11ee15df109d881e4e83d8e69852e8200574d209814994b82a550d2a3892daebfe243fedba69840087ca5e4d21681044882a457952dc60f934c7ca5b0d233855e94af2a4e83e7d9f460085a2c17161e231bdc8792c2dd60bab056d963bc10960c690fc5b8aa4122a09d5579082e543bf2) (ReplayFast.packedGroup 6 0x166f0fa7833bc18ee095705b785ebc175e0d570477829dc2ede0c6f531c832741b3a168f06728356510220a11308a938ec3d7615bb05dd826ec3b7617bb0be38305c192e0b47068385c5c4c22b7450ae985acc2ca615f30b2a92c65ca91b7458454825f5e88a1f03125b8254c10860c950485822d4127a38e0f5a2c25f4176616137a228270c10261773125b64d17e88a9808f1a2c23bc3cde166f0fa78233c19de0a6f063b8255c16de096f0bd782ebc1aae0a770bb7831bc2e221611068888cfc3d7615bb05dd831ec13761dbb0bdd829ec2bf6098705238589c3e4e15a705f38305c2f0e0b47040b8365c1a0e08470b9385c5c19cee6450fd6ba6e3cc8b0bb37a22832746b0221ad130887754106a08e50bb2a9414125aac4515c9a89142ba61fe31d096891612fa0bb30b09bd1143e06081304a985dccc841ac45fa2285cc43f627dd6fa22c25f417661e03048187bcc116e090f0557824fc2f7e1eff0fff87eb450f2e1055822a4113e08bd01140246c116540ab2a10fb7641179bc2d8790fb768116149e167f0bf7833943eda4b850532821942f3ec4910faf63e161b3a99b8fbc2c26bd39b1b785f3c8821946ebe177728d993d138f0b0b8b3ecf61e1611521faf0fd2821bc17a61f4928d99f19d170b16e90f8492d3b670b088d51c297cbd7b0a8d18d1c2fc6649b0a168f4600af6163c4654f4eec2d53d5e3319d858f94a92143c320ca9454285afde90a5057119f858441a221ebb063d9335c13760a7b0b838339c6b0254f5041a823942eca1d9f05af826543f1209d50b7587bac13d6168b04c582e2c2b56094b0fd587c6c3b9616ab05e4857c5b50a1def05a882744fd5e15cced42c2d8c3bb23d97067c82a143bf18a85ca429415c467e16110688953d44e321ebb05dd9335c3c6adc8584dd85eec19f616270f9385c9cacadf4858f9e828c4a0d24a74ca42d368c6b01e4858b66830b3490bf8850ecf82394d16df885856288cfc2c220d110f5d856ec17760c7b04dd876ec2f760a7b0afd8261c148e16270f938569c17ce0c170bc382d1c1b2e0d07042385c9c2e2e0ce713088d604a9eaabe10eea820d42eca0b5f528285afdda0a09d50f4a82c7c107abd050f748d0042d16171b04b18b2eb7a0b4cd70b9887b8c5725ed058b7587bac3bd6168b04c58212c68021f1b05ad9a7d34a0b08f506b6af8e4129a1e3d06c492b0b320b1f030ff1857cb520b8d190f1a923bc2d7e6e890f11abf84d6f9e1058400879f4173217990fcc8216418b20cd50b6ab9014156a16b50f5a820dc3dee15f705ef856fc2f7e087f068082204109e34010b458792c1836171b0eed833942cdeec054a0285afc68be098d1d808fc042f7a88c90ae67b01619ca94051a2f8263416260a9d6a02c358dde919405dbfc832fbc80b9af97c02ae01419eec804fc02c283d9009b805d402826dc2e1e088f28ef6a017800ac805910287f2c1856168b05c58776c11b637b9237c7001610021f2905b885dc411e217970487856dc19cad7f90446adfe62e228d18ebfcc2fdcf0aaa1b9064eade441aeeb5f90bb08284412226115208b87aec2b760bbb063d859dc13761dbb0bdd829ec168a4e3b0ffd85c1c182e0c97063385c5d303298090ffb6d7e68e121ffb04038301c13761dbb0bdd8781c1a2e0a970b7d8209c4c22fef968fc8262c17b62972e8fcc2ecc12d61dc505c98c3cc3be62b12ff7cc79f43feee6f90eed82f6c2d16098b0bad825ac13c615fd041c82713cdf333f905f1859dc12ee0b45602492c6445059af9863b829bc14ee0d5728ef62be61802097d065a826d42b6a0c3704fb877dc2fbe0bbf0fdf829fdc9f222050fe5830ac2d160b8b0eed8236c879a1e6ef27ce2de4193a1e6f6c7cb61e591f21ebeec7cc3674f0de0c4f0bb0ac34391f30abf06b6b43e596f20c4ee87cc7b2518027d9f0f329d07c3c4637b90451963bc1716168b04a687d6c15b6627d0615827ac1396098b0425823942ecab5890bb587e2c173e175f138a901d396f317117e2462de63fa6ed790f37955fd43720c4f0b8882afb86f3097d05d985a4c3d26099378dc675e6125a98c8f6bcd3afc3c46ca792abfa86e46f72175b046d983942d160b8b059e85eac2cb60bab0b3e92e94640a1ddd25f7a45e59cf2441f0b1b645e6180208a90ba087da4111e1db73d1d83394eecaa2890532a3c439cf30c0104beb59e4136afbb0eb3ce99e42e9e094f485c699e612fa0bb30672aa9e42d261e9304c982bcd2371aa79b0f7a42e394f3c6d906ab833bc3cde1f6f053b85dbdc071a279845482ba417ae16f70bef834fc117e1e690537955fc3f1e0ce5583ca86e4107e175d7c3c8788de0f2cd40fc3cc5d7530f2d879e60c8e72b30f30a3f06ac96d758ac21735703c7c1e75fb25e5ad83cc5d84a35e1711041f781e612fa16270693826ec10f60b670f0bbcf833f730c0104be82b643db21e57043b830bc195e16af0ed7a36e4119e557f05478356419caa9110f1185a8c125e175d49dc821948fe20bcec9dcc5d75ec2237b90bad8236cc1ca168b05c585bac2cb60c2b2177859f31b7317610467955fca35e0a8f0b88824bb4b7316450467be6e30b736bef4cdc7e6e614de1e6f06abba6e33373088d54c47a6e619de1f6f053b85dbd4c71f1b98672ba2e419de91b9f95ca06e54373088d0b51aa6230373177f275f85d743c4637b9047c87acc9de6175b060b8245c2d1609bb053d8596c3d761e070b038c8151e9243330b7f978fc3cbeb59904ef7cae61802786f2f979b1bc2efe1e230bad983942eba427d0b4582cf49de60c170f0b8245c2cb609bb043d829ec640a0d270b0385bfc2e52eb4106b682c843e99e8b98bb0833bcf0de5f2f0bbf8788c2eba4394c85cc20054c720d010440859bc2c8ae639065f87f4d1fb217616b1c8213c3ccaf3393a958596c12b6168b05c58772c10520c29749c88cfc18f60a7b06738d604db5df3398f1188cfc1a221ebb05dd831ec137617bb053d857ec2c4e1f270ad38305c2e4e1717067389845a272165b04ad85a2c1716))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb6cf7cafd1153d32096ee7cac22a415d20bd70b7b85f7c117e1f8f0672b8994193afb95cdcab2e55b0f20a6ecdcaef654107e8b9565cac591414dd8b95d2b0a4e542ec251af053764e561ab2ec897a22857bc168a99a0fecac7fe53dc1bd958446829bc2c8aa2790b88bd6539b2b0a654788b5653eb2b9ce9140ba9c83ab2b1f456f70656563e5208a905d9bd1143d92bce50b2287995412a0be50ff282f5c2dee0c2f05ef85f7c117e0cf3513cb4044fb3e8c01064e820fc17161e2306a5830ac1756086b058d8266cb1de0c690f58b2e24199a0a3f06b6823d5592a233f2dae9555d5a32162704dd82d9d57c2bc950af78f7443e6a0935703c6f256122ad5c906b19a87c3bf1ac958b09bd1143d7615bb063d826ec3b760a7b0b138305c168e081706739b654129aabe105fa878343e7a0cad4cf08204c3fa21785068f682563e52f44561e2b0794aafe7d9f46008dee4193a0b8b0f1182b6c1a960c2b05d5821ac13d60b1b04cd8256cb1de084b063487e2c3c3227150f58b2e24199a1df3628a832bc3b5e092f0597835b411ead515313e8253417ea1f3d0656831f4163257eeea8ac23942eca15cf39cf82f3b8a2b08a905d9a2be5b02af415648a85b743e6e61eee48afd115a42a16370bfb859fd942af011770a82d141a8a17ef0f8f824541ac66a1ef70ac7ca43b66f4450f9e831f417c657ef0505877e4132a0b196ae487d7c2fde1dd11d018a74c12a6f9c8e50ac23942eca179f39cf87d7ba42bf445410a824dc1adaec153a8f60857e88aac150407835b4db3eec158f1abc723582bf4456ec2878d4a5bdf41584be82ecc2d261e930579826dc2efe16ff330fb2044b6b9d815f40a826dc80a9e8158600822a5e88aefe50578827c43ed217f70407835b411ea7757047285d9416ee739f0fbb7bf971fca163704bf993d31fcb08a905d98584de88a16110688a0f942dba09dd0aee87cdc11fe233f047a835b43d7609bb0f938569c17ce0c2d04168bc4c3ba216e2c1f2c30041152e9e50f48826441b220b91049b823d41ada1f3d063e82f8c3dc61ddd2bf78235c185a169506a296d3c3e4de9e5fa22b7614467e4cd70f1a824d4d0be1ebb05dd89c65b909c1e58400879f5e88a0cb5055a85ad43d6a08370afb858bc2b7e087f068082204197edbc5064eaa4142ec29d85119f87aec17760c7b04dd85eec14f60c170b8b8339c4c2235813312823942c2a1d9ede72f29942cdef4450537b4994193a08cf06778355c14ee176f0f37825bdb4ca17a50f1a824d41a6a1dd50472947bc3f5e96650f58923bc1ade092d4652a8994188a0a4505aa8235569221ee9061e82fc42f5ee1650400ac2942b92d3650b2d8796c12b6168b04c582e2c1516162b53a88794417020aa104f18778d6ea1d365863ebd294167a17910454825f41766f4450ef9ba5942dd21e0704838341c160e09bb0edd85eec14f6722106cb87d9c112e173304a9a64156a91e9658600bd1142e620c7111ce833ec2f0209bb18a1785961152f4451ac082d9c3ece09bb0bdd833ec1a0e16e90b98831c42f22f4a55788820632ccbe1a546008788d2b4a9d7906b77e996181a096d3eb776997e88abe990bb0b86956709ca65e1e283675f38a0bdf7132749973c4aa5b94fdc789974b72a278d132c20043e52f44505378233c19de0d57053b85dbc3cde166f61e2acf1412de0c9d6ed2a7a657d4a17a50f1a824d41a6a1dd5047285d94a3de1eb10bc8923bc3f5e0d6f465283114148a0b55046aad2442f5ec7a50ae4a232415821e4b0b4582a2c3f96cd4905c0858c418d1c7a5fa22a5295614a35810f9982d9c2ece09bb0edd833ec2ff60c6778a4831c4149a1731069885b24113a0b3d134677697e88a176170d2a3005670a1e23069a82395234a95a5fa2283444467e1ebb05dd831ec137617bb053d857ec2c4e1f270ad38305c2e4e0ce7528264697434a0d6ef0d2c21150349a1a58f1aa3295034b0c450522b8d137d4bf4454f4c85e943c6a08e528f787ebc91de0d6f46528311411aa86a504dead2930d4b08010f94820f418fa165b0f2d8256c2d16098b05c582a2c3f960d2b0f8d8772c18d299110fc4858c417021ff105e48270412c617ccc652e63251801f4a5863ead2962e7a09634992652963e52165b0f2d8256c2d16098b05c587f2c12961dcb063482d443f121ff105e46c29610021db30bd9877cc12c6083d499285e452e4a09e36b9285a2c3c96171b0b2d82d441782204ceb92fd4943e5197258400879f43dd21e516c9285a2c1516175b05c082124759a15cb04c582aec2c16085314e064c97da4a0bf153a8858ac1256098b0bc58796c19363a36f692c7ca413c6f9250b45bd4963f960d2b045582dac3c760c690fa987cf46ca5f9258b8d8596c746dd925845482ecde88a09cb065d8eb342c160b8905c99c88413761e070b438345c2dd2586f0af97789618aedad8cf12c20043e52a0250b4087c4411220a9105cb87f5c166e16b70fcb828ddb44a164504ab7689612ae1e657a2287f4d1fb2176114b2859f43bbaf4450b0883444467e1ebb05dd831ec137617bb053d833ec130e0a470f938341c108e1727067388a146b02e0250f1a8239419ae805905aba2094107a1e36c412fd1141ada4daf0ee8823d5c909e025fa228acb3404bf3c50b22a2be5b78a97c50adb87995c9a209cb0ee5a3f162d160b8b0bad85f6c879997c5fa22955fc3fa608570ba7876dc129ee038ede2fd114106e1ef70afb856fc10fe90b8f9e2c59bd678b93c5063ba96e3278b8af906aba8f1618eee9b8e1e2c22351b8983c5842c87b543f2e0c4f064785e3c3c9e0a8f708263717b58ad6c54ce285a3c2cde1f4f063b8255c18de85b8fce2c2d64105e162f636c667162c8a91c505ac8295c2f6e082f0b17955fc151d91c5f31cb871610021e7d7a22a86e42eb21f59066c8315c2cae0bb70fdb85f3c145eb6c58f97bde13ad8b0d9d0fcb856dc191e084f0b47859142d46ad10ed62c5cbc137e465547c28793b958be3450446831b414de08cf05d9bd1143cde) (ReplayFast.packedGroup 6 0x178705a38319c102e0d07042385c5c19ce1faf1308affd51f6a086f21c9824b5268a723f75a282fe4680a63ff4c248dc7c2f5e93b10b4a82e13021b1e7d7a22859155fea17990fcc833542daa78554306827f42fae15df04dfa501418dae104c306c20043cfa4099690685d643eb20c5705db85f3c15f241d911027483610021f297a22b003411220a910b48828dc18da9089064ea20456f220cd7402c82d5c168a8c35048882844c22a4e3b0f5d856ec17760c7b04dd876ec2f760a7b0ffd85c1c182e0c97063385c5d0de9c00d8fd6876cc18e6e404dffac22a5e88adbe10fa4a2e135febc7f5069b85cbc137e1e7f793a831b41aaa1f555c4471fd7e88aca755afa8219414cab3f54a028767c16be0c6d7788a471367eb9df564bab28d4c22a83f505fba2bd307eb0c6d0b51a86e4193aa774cefafd114146e16d7066b831b5de22a1b8dafac20043e52f4455d7a85a0411221691043485aa43b520a37651a9e15418daa1b90bb082444c22a0c9d0f5d856ec17760c7b5bc8826ec3b7617bb053d8335c3ff61707060b8325c18ce17170673ace4416ae86f5c9a2b0a443c6dbaf5d17a87f7c197e0bf7651a9845515eb1fad7a22b80e526020c9d0f11886b345eb08010f3ebd11418da16a348e283274153a9775055a85ad43dee15df5bc88767d3eeac8a1238487fec13761f470ae38231591ea6e890b5f723d63d9aef490eecbf65417aa0d453c7982c7c16be1e95055c8dc7da3920af8cfbac5d847602161b05c585f6cdd120b136a0285afb2eeba775047b9a2bb4eebf445651a85d841222611528d787aec2b760bbb063dbee4413761dbb0bdd829edbdaa16770ffd85c1c182e0c97063385c5c19ce9344d6bac31b412ae0b6f653a831bc2cdef445063ba8f152e6a0c9d308aa20443d7615bb05ddbf9d43f75c975fa2283565d8ea0c6f0fef8299418dae1c504cf832756f21fe7584dd876ec2f76087b5bc8a1e143ff60c170ee385c5c198e0d493aef799d6168a0d4505abbaf243eadfa75849a825642cb2ff350688be44354eb0c6d61e2729d63c5e0c6d4faa7c9d63e521db3046e83374181e172f04df877fdd8ea1e7f0636b3c2418f9ec758b88bfcd358eb0c0104be832d4136a15b50feb827dc145e1ddf0edf831fc14fec875042c87b54189ecb794f6a721d7e88adcb50fd6b93e360eb0aa3703a741d62e220ce5446a781d610020b9d4ba4bcd24185208290f7c827e42f8215a17da482e031f6b097d05e1835e36f6b0c0104be82d6415b21ed9052b8795c2f6e08770417858bc195e1daf0467b4ad5e56a088d5cda82a8c12cacdb54c0882a3c1ab2165d61a482cbc3f5a9bc16ae0736d63e5217617c0882a3c173abc494ba4a31241052b7496c88831a3736ba9110f118dee42eb608db066d85a2c1716178b0bd5879ac2cb60bab0b3587eb53f729595064e82a3de88af81106aca1ad5f96a39cb0597823d470ae39d54eaa8573b0d6b0acf05a2a6ad4a58a0b2ecd5ac22a43ba23dd15ec0829a46fc1f2b5849785a8d5221d2b58bd287eb53f720ce5054782e754129fcb586b6bfe24165ddcb5842283114148a16450467829dc18de94b50fd6b7893296b166f06ab8255d958af4450fe9a42d419ca176f1e2b831dc175e1e6f5e72821b418da597ec85ac33bc3cde176f7f9a831ddbe69ff35fa2282235e331df3584b7831b57f129595064ea895564a9f735cf6aa68d412de97358636bc1157f12d6c5064e8355c2ede1f297a2287ac41ab2a935449a833bd102247095bc88788c3ff61faf12ea8d01464ca63ff04dd830543c0e16870fa38571c13aa08c50b4a9e3cc10deb9110f4a831a5276217af3f99bb1841adda93586aab04d5126b0cef7a2282ebd10220b450f118e0dd3341c135fa22833bd102247095bc8a1e143c461ffb05038581c3f5e63ff04dd821ec14f6371f068b8779c122e086f1308b6f83346b083f536a831b5e089ca358b228217410021f297a22a4f543e22089105488575c3fae0b370b5b828dc18da8dc576d4a30d7909208a90b0987af5e88a0d595bc891c2591420cd70ffd8201c180e805904dd876ec2f760b570f038219c1a2e09970f3d87c1c152e16fb04138269c168afa211308a1f5416daa0510b6883224aad20aad0f98a74042dd187d5845482ecde88aa34911419196d80924b190b7485dcc157a1e99145764f5610021f297a22a7b555daa1771047885e5c19ee0a0f0b8782aa42b520bf73c2a831b51b8ab78506acade448e120d770ffd8201c180e09bb0edd85eec3c0e0d17054b85bec104e26116f6ab9be417b6098b0b0ab47e3bdabcf910ffb67b56157e0c6d457c6bb57edaa1fd3476ac7eb52b29f6d5d36abeb5412fe0c6d0b51a62834dab083f0636a81259f29fad58f58a0b5515aa0c6d28d7a47143d1ac410c56afd1142c6e177f0527835643f5af3890f119cd1305abf445666a87b3531aa16370bbfad354149dccd58fd6a6355b0f2167eda6ae20443f5a1e2350227935616e20b970fdb857dc14ee17f70b22a635618da51af48e287a355a2188d58446bfd55c1aa1fad66aaa0353c1abf4450fae8583d239180d5cfaaabd53feabf4450afb856fde3319f55862b85f3db5b1af558454bd1150eaa0b710fb482e5c15ee959510198aa2ddca987558454bd115e3320b370507858fc12d2176f4aca85914129e1eb164608788c6f720d590bad85a2c2cb6c56156aa67556182a15f166ca6b55641be08fee6aac22a41766f445042285cd5dcaaf1990fae85b7413ba15dd059b8283c3e5e163f0adf825a416d21f734aca8253c3d62c8c10f1182d14183ede557fc4823fbbcabf4450f6694773dcab08a904be82ecde88a0b710fb482e5c3f6e0af70b07a565440661ffb0b03826ec14f60b67068b8245c6b0245e520a56c957e88a0d570bb7a20442d1da2558677829dc1aae0c010b0987af5e88ab4910bd785dbc2d1e0d5977ca822348e12c8490ffd8201c180e09bb0edd85eec16f61e07068b87c1c2df6082704d3a50044c22b499046085d241a62f849190988a0d9202)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xa6f72e6833943f1e1fad59e67a0b7cb9a0ae50aeb833dc3f9e0c2f05ef878fc3e7e9dcd4d1a87ac5cb9a1fad0537b9735679a1f8f0b8885d741152e5cd057482b942bae0bd7067b85bdc3f9e0c2f05ef85f7c3c7e1f3f045fa3c841546fb94d9e6f973415ca15d7067b87f3c17be1e3f0f9fa300415469594cee6f973415ca15d70fe7830bc2fbe1e3f0f9f87eb5c209e5cd8600825f5cd9a0b59056c87b6414ae1e570bdb821dc105e162f0457832bc2b5ea08d5bda82164440a1fcb061585a2c17161ddb046da5b3418da092f3c328233c6f72ee10cb66d0f34119de6cd8600822a5c19a1e4106a087c4419d217970b2b8775c106e17370f5b826dd411a1eb15a6685d85599a1711042b8355c10b21e65583aa3b53599b16370636b8414a35e0d56da66c7f4c3f5ae1054aca8215c19cab0cd68668788c1aae37b90bad85a2c2cb670cd7a22b00a3619bca357b9a74336111a175d4d4878337019a1df705dfab1d3019b38ff59c6a7d342c8a9f0ccfa6c7eb5078aaa7547c6a1d341a6e0c0f04df8af043c9e095b63c282dbb0e9b08010f94bd115cc9a0c810b40822441522086905cb82cdc2d6e1f97051ba7894193a0b9d04ab87995cceae54d7f9a923bc11ca1e37066ba016416aece916b2679537e88a233f0688858443d7615bb05dd831ec13761dbb0bdd829ec2bf616270f938569c182e17fb063385c9c2e2e0ce713088d604cc4a08e50bb2a94143c6e964d6b26c258ca8c1964dfa22be993cc9b1fd375c6ae9343dee15df4dc66e937649a08f70bc7831bce83e1e650b4585bac4275b24dcf1283275989af44d0bb0a7135fd2209cb0ee5a3f1418ed9c4dcaca85a3c602e6c6ee626c5c3d2b2a174efa26c20043e52f445682685dc43ee208f10507878042e020aa90adb82fddfe6a1e35247787fdde88a5360e826fd1152b2a0a4f04a785a3dfe6afa750bd2878d411ca176506c7ba964171d8f8d8400879f5e88a0d810bac87d6419b20c5705db87edc2f9e172f5b6266e372b2a084ef5c6c2dc4172e0af70b07a56543b6db38d8600822a43d92818d057885bc43ed20b970fdb82bdc2c1e088f5046bd1141ab2e18d0bd6821b418da080f0bfb85c4419ca175d0b1487fec140e160704dd821ec14f60b67068b8349c122ef8c0f0c6f84143fa6b08d726a6063617661fd30672a523415e616b70b87826bc2e7e087f0effa82343d620d590fd6b841586f20c9d0677baa35211a177ef546c22342e22cf110f118dee484fa175b060b8245c2d1609bb053d8596c3d761e070b039eb9486661e5f04ef945a56b327a3f37fe652363d620d59604687d74166e0a0f0f97858fc2b7ea08d0bb787eb5c20ad08d5846c5d75a0e9d08d84bfa4237946a17613c37682363daadcb4e046fb1d5021a096f0636abc353e1b1ed505b7b72d35e1b1f4f7a22859bc18ee0957063782dbdc20a9735636cab5d42ec20911050898454193a1ebb0add82eec18f671df4408826ec3b7617bb053dade443ff6170704f38305c192e) (ReplayFast.packedGroup 0 0x39735972ae5cd7416b10b410b20ce50fc7710b7cb9a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 55 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 55 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [57, 63, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 1 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 61 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 55 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| neg 124)) (b32 : f 32 = true) (b39 : f 39 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b55 : f 55 = true) (b56 : f 56 = true) (b62 : f 62 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b106 : f 106 = true) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 79, 86, 97, 106, 111, 113, 125, 128, 145, 168, 193, 213, 215, 249] := by
    by_contra hno
    have : (neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 55 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 79 ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 111 ||| 2 ^ 113 ||| 2 ^ 125 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 213 ||| 2 ^ 215 ||| 2 ^ 249).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h111 : (2 ^ 111 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h125 : (2 ^ 125 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h79, h86, h97, h106, h111, h113, h125, h128, h145, h168, h193, h213, h215, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 111/2=55 by decide, show 111%2=1 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 125/2=62 by decide, show 125%2=1 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b55 : CertH5.Sinz.extAssign p w 55 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (54, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 54 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b62 : CertH5.Sinz.extAssign p w 62 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (61, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 61 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b39 b43 b48 b53 b55 b56 b62 b64 b72 b84 b96 b106 b107 b124
