import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 13087318147) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 77524764762243))))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 110511187370119)))))) (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 118482109776547054372307076)) (.fork (leaf 118482109776551452888604806) (.fork (leaf 118482109776551452888604804) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 1155085))))) (.fork (.fork (.fork (leaf 15944059559941) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 81000834017453136196747268) (leaf 95118293049477)))) (.fork (.fork (leaf 112710479093893) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 119691183188128672001376388) (leaf 1171471)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))) (.fork (.fork (leaf 43433863553039) (leaf 43432789794823)) (.fork (leaf 43433863667727) (.fork (leaf 96217938911367) (leaf 120295719821861886777966726))))) (.fork (.fork (.fork (leaf 120295719893927177464438922) (leaf 82209907429028706310520840)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))))) (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 29139004497941)))) (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801187861) (leaf 46732801122309))))) (.fork (.fork (.fork (leaf 83418980732527781374738436) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 99516339626117) (.fork (leaf 117108525670533) (leaf 117110136348821))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117110136283269) (leaf 122108149311589196837830788)) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))))) (.fork (.fork (.fork (leaf 47830836371463) (leaf 47832447049751)) (.fork (leaf 47832446984199) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))))) (.fork (.fork (.fork (.fork (leaf 118209782145159) (leaf 122713866609000723063652486)) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 48929945346069)))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)) (.fork (leaf 101715094462601) (.fork (leaf 101715094446217) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1946378259) (leaf 3959660571)) (.fork (leaf 2080595987) (.fork (leaf 3959676955) (leaf 1812094987)))) (.fork (.fork (leaf 3959644179) (leaf 3959644171)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389)))) (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))))) (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 18144022454295)) (.fork (leaf 18144022454287) (.fork (leaf 52229017165851) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (leaf 34636696870927)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))))) (.fork (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (leaf 35736342749209)) (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35736342700049) (leaf 106113677910169)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 123708011454621)))) (.fork (.fork (leaf 123708011454617) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))))) (.fork (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))))) (.fork (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 55528357404677) (.fork (leaf 88255274414894044026257412) (leaf 99517413499013)))) (.fork (.fork (leaf 125906229436549) (leaf 126945623549545180858433668)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 1368103) (leaf 30239724216359))))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 56628540203047) (.fork (leaf 88859811120685952352403462) (leaf 127005875364007))) (.fork (leaf 127005338427527) (.fork (leaf 127005875298439) (leaf 127550160255335989672951942)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127550160291364786691915910) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))))) (.fork (.fork (.fork (leaf 1417261) (leaf 59926403964965)) (.fork (leaf 59926403964941) (.fork (leaf 59926403915789) (leaf 59927477723149)))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))))) (.fork (.fork (.fork (.fork (leaf 130304812884139) (leaf 130304007577765)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))) (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 61026049810471))))) (.fork (.fork (.fork (leaf 61027123585039) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (leaf 131403519221927)) (.fork (leaf 131404458745999) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 129968307114531869905174670) (leaf 1450033)))) (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085))))) (.fork (.fork (.fork (leaf 130572843752768134553338000) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (leaf 33538661720085)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))))) (.fork (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)) (.fork (leaf 134702859460787) (.fork (leaf 134702322573477) (leaf 134702322573461)))) (.fork (.fork (leaf 134702859460757) (leaf 134702322458773)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))))) (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 34638307680295) (.fork (leaf 65425170161715) (leaf 34638307581975)))) (.fork (.fork (leaf 65425170161703) (.fork (leaf 65425170161687) (leaf 93694038668630720082395158))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 135802505322675) (.fork (leaf 135802505322663) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577))))) (.fork (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 35737953542169)))) (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719513)))))) (.fork (.fork (.fork (.fork (leaf 136902151184567) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))))) (.fork (.fork (.fork (leaf 138001528610971) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 106115557138605) (leaf 106115557138589))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)))) (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 96114251522628260181950494)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317)))))) (.fork (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592289)) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575905)))) (.fork (.fork (leaf 8657575997) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601))))) (.fork (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))) (.fork (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))) (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))))) (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (leaf 1613893)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013)))))) (.fork (.fork (.fork (.fork (leaf 55531042021381) (leaf 97926681115943859833552900)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 136617030286625992909299906) (.fork (leaf 136617030250594996665729156) (leaf 136617030286623793684693124))))) (.fork (.fork (.fork (leaf 136617030286625992707948676) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))) (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 56630687948871) (.fork (leaf 47834057990151) (leaf 127008023060679))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127007083520135) (leaf 127008023044231)) (.fork (leaf 137221566956385805480247430) (.fork (leaf 137221566992417901034094726) (leaf 1646665)))) (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 114912455614661))))) (.fork (.fork (.fork (leaf 128107132035271) (leaf 128107132035269)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352)))) (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403999518663131274) (leaf 130306155323589)))))) (.fork (.fork (.fork (.fork (leaf 114912724033677) (leaf 130306960662733)) (.fork (leaf 130306155323533) (.fork (leaf 130305886822541) (leaf 139035177109791426989342916)))) (.fork (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452)) (.fork (leaf 139035177109791426989293708) (.fork (leaf 61028197523471) (leaf 61029271330831))))) (.fork (.fork (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)))) (.fork (.fork (leaf 100949364644899552838074382) (.fork (leaf 1712209) (leaf 62127843434569))) (.fork (leaf 62127843434513) (.fork (leaf 62127843385361) (leaf 123709085556937))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140244250453817950360633488) (leaf 140244250521373594172850320)) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)))) (.fork (.fork (leaf 1744981) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164))))) (.fork (.fork (.fork (leaf 134705007206611) (leaf 117112149942421)) (.fork (leaf 134704470319253) (.fork (leaf 134705007206549) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 1761367)))))) (.fork (.fork (.fork (.fork (leaf 65427317923927) (leaf 65426915254343)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)))) (.fork (.fork (leaf 103367511432038389123694614) (leaf 122609976631495)) (.fork (leaf 135804653068499) (.fork (leaf 122609976631447) (leaf 135804116164759))))) (.fork (.fork (.fork (leaf 135804653068487) (leaf 122609976533143)) (.fork (leaf 135804653068439) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 48934106603593))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426865737)))) (.fork (.fork (leaf 48933972287513) (leaf 66526426767385)) (.fork (leaf 103972048137830297584173080) (.fork (leaf 136904298930391) (leaf 123709622509721))))) (.fork (.fork (.fork (leaf 136903762043033) (leaf 136904298930389)) (.fork (leaf 123709622493337) (.fork (leaf 136903762026649) (leaf 136904298930377)))) (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))))) (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 105181121531399715726983244)) (.fork (leaf 105181121531399715726917660) (.fork (leaf 123709890928845) (leaf 139103322218709)))) (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 121510330736797))))) (.fork (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 69825364418639)))) (.fork (.fork (leaf 52232641437727) (.fork (leaf 69825364418591) (leaf 105785658228184424664186910))) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 144474900589715786290544798) (leaf 144476007398866557538517150)) (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212113) (leaf 123710025113761)))) (.fork (.fork (leaf 123709890896033) (leaf 145080544100153216969933008)) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))))) (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 6778806307) (leaf 7181492323)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 7718396003)))))) (.fork (.fork (.fork (.fork (leaf 7181459523) (leaf 7181459491)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435)))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15772459235) (.fork (leaf 15369789635) (leaf 15369789603))))) (.fork (.fork (.fork (leaf 15772475619) (leaf 15504007363)) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442787)))) (.fork (.fork (leaf 16309313699) (leaf 15235309731)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328745918563))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))))) (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 1892455)))) (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))))) (.fork (.fork (.fork (.fork (leaf 56631493189671) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239)))) (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))))) (.fork (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 62129454243913) (leaf 62129454243881)))) (.fork (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313))) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 136904835915977))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 147497805479605312215908520)) (.fork (leaf 147498100659037338227769512) (.fork (leaf 1925227) (leaf 61030211084387)))) (.fork (.fork (leaf 67627280851043) (leaf 67627415068771)) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003))))) (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662957)))) (.fork (.fork (leaf 68727060930605) (leaf 110016824868412175078228012)) (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 139104127393965)))))) (.fork (.fork (.fork (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732)) (.fork (leaf 148706731317236538923385004) (.fork (leaf 148707174052606756504830124) (leaf 1957999)))) (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767))))) (.fork (.fork (.fork (leaf 62129856700463) (leaf 140203773452463)) (.fork (leaf 149311710749391465442230478) (.fork (leaf 1974385) (leaf 111225898279995991999184944)))) (.fork (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))))) (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300533)))) (.fork (.fork (leaf 64328208916533) (leaf 112434676557187077582389332)) (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)))))) (.fork (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664461525) (leaf 139104664461493)) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785076))))) (.fork (.fork (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975162423)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826975031351) (leaf 65427854778423)) (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519593014) (leaf 113039213249465437307715638)))) (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055))))) (.fork (.fork (.fork (leaf 136905775308983) (leaf 140204310323415)) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790)))) (.fork (.fork (leaf 151729562420147570182111414) (leaf 2039929)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643491687329514818043960)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 136905775554793) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)))) (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))))) (.fork (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8389615723) (.fork (leaf 8389615675) (leaf 8523833451)))) (.fork (.fork (leaf 8523833403) (leaf 8255332459)) (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17114833147) (leaf 16980599019)) (.fork (leaf 16980599003) (.fork (leaf 17114816747) (leaf 16846315739)))) (.fork (.fork (leaf 16846250203) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732019293))))) (.fork (.fork (.fork (leaf 68727732019261) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757)))) (.fork (.fork (leaf 139105067180253) (leaf 139105067180221)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))))) (.fork (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423)))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 141304358985951)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919))))) (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041)))) (.fork (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358969537))) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141303956119745) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4210951) (leaf 4227341)) (.fork (leaf 4243725) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4243733) (leaf 4210967)))))) (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4342043) (.fork (leaf 4243741) (leaf 4210975))))) (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4276519) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358441) (leaf 4210987)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (leaf 4210995)) (.fork (leaf 4276531) (.fork (leaf 4227381) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4276533) (leaf 4358453)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535)))) (.fork (.fork (leaf 4211007) (leaf 4227393)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397)))))) (.fork (.fork (.fork (.fork (leaf 4243781) (leaf 4276549)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4211023))))) (.fork (.fork (.fork (leaf 4260175) (leaf 4211027)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4342101)))) (.fork (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227417))) (.fork (leaf 4276569) (.fork (leaf 4325721) (leaf 4227421)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243805) (leaf 4292957)) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4227437))))) (.fork (.fork (.fork (leaf 4243821) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4358513) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215)))))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4358523) (leaf 4243837))))) (.fork (.fork (.fork (leaf 4211071) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4407687)))) (.fork (.fork (leaf 4424073) (leaf 4473225)) (.fork (leaf 4440461) (.fork (leaf 4407695) (leaf 4456847))))) (.fork (.fork (.fork (leaf 4489615) (leaf 4424085)) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4473239) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))))) (.fork (.fork (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4522397))))) (.fork (.fork (.fork (leaf 4538781) (leaf 4407711)) (.fork (leaf 4489631) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4473255) (.fork (leaf 4407723) (leaf 4489643)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4506029)))) (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4489647) (.fork (leaf 4489649) (leaf 4407731))))) (.fork (.fork (.fork (leaf 4473267) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (leaf 4473271)) (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4489661)))))) (.fork (.fork (.fork (.fork (leaf 4555197) (leaf 4407743)) (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517))))) (.fork (.fork (.fork (leaf 4473285) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137)))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4424145)))) (.fork (.fork (leaf 4489681) (leaf 4506065)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451))))) (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4473303) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4538845)))))) (.fork (.fork (.fork (.fork (leaf 4407775) (leaf 4456927)) (.fork (leaf 4489695) (.fork (leaf 4424161) (leaf 4456929)))) (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547))))) (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4407783) (leaf 4424169)))) (.fork (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 4424173))) (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4407791)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456943) (leaf 4489711)) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333)))) (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953))))) (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))))) (.fork (.fork (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4555261) (.fork (leaf 4407807) (leaf 4456959)))) (.fork (.fork (leaf 4489727) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 286731))))) (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 11677319179) (.fork (leaf 12080021515) (leaf 12214255627)))) (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 548875) (leaf 1597451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138755) (leaf 13690830859)) (.fork (leaf 14227767307) (.fork (leaf 14362001419) (leaf 1794059)))) (.fork (.fork (leaf 1794187) (leaf 15033171979)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))))) (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323)))) (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))))) (.fork (.fork (.fork (.fork (leaf 11543085075) (leaf 11677319187)) (.fork (leaf 12080021523) (.fork (leaf 12214255635) (leaf 483347)))) (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))))) (.fork (.fork (.fork (leaf 13690830867) (leaf 14227767315)) (.fork (leaf 14228283476) (.fork (leaf 14362001427) (leaf 1794067)))) (.fork (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 876563))) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 942099))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 16643981331) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 10201030680) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 112160387203096) (leaf 10201423896))))) (.fork (.fork (.fork (leaf 10201489432) (leaf 136349643374616)) (.fork (leaf 11543085091) (.fork (leaf 11677319203) (leaf 11678277678)))) (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363)))))) (.fork (.fork (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13690830883)))) (.fork (.fork (leaf 13691543628) (leaf 14227767331)) (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 1794083))))) (.fork (.fork (.fork (leaf 1794211) (leaf 15033172003)) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155)))) (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 95669054717996) (.fork (leaf 11543207980) (leaf 11543273516)))) (.fork (.fork (leaf 112161729380396) (leaf 117659287601196)) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108))))) (.fork (.fork (.fork (leaf 11543666732) (leaf 136350985551916)) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677425710)))) (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 112161863598126) (.fork (leaf 116559910174766) (leaf 117659421818926)))))) (.fork (.fork (.fork (.fork (leaf 14698266670) (leaf 123156980039726)) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 11677884462)))) (.fork (.fork (leaf 16308879406) (leaf 136351119769646)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12080144436))))) (.fork (.fork (.fork (leaf 112162266251316) (leaf 116560312827956)) (.fork (leaf 117659824472116) (.fork (leaf 14698315828) (leaf 123157382692916)))) (.fork (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 12080537652))) (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12214362166)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112162400469046) (leaf 116560447045686)) (.fork (leaf 117659958689846) (.fork (leaf 14698332214) (leaf 123157516910646)))) (.fork (.fork (leaf 12214689846) (leaf 15772074038)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566))))) (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 13690830907) (leaf 14227767355)))) (.fork (.fork (leaf 14362001467) (leaf 1794107)) (.fork (leaf 15033172027) (.fork (leaf 876603) (leaf 1925179)))))) (.fork (.fork (.fork (.fork (leaf 1532011) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 16643981371)))) (.fork (.fork (leaf 16644530296) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 14227767363) (leaf 14228676692))))) (.fork (.fork (.fork (leaf 14362001475) (leaf 14362894422)) (.fork (leaf 1794115) (.fork (leaf 15033172035) (leaf 876611)))) (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990851) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 116561923440716) (leaf 117661435084876)))) (.fork (.fork (leaf 123158993305676) (leaf 15772254284)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596))))) (.fork (.fork (.fork (leaf 117661971955796) (leaf 123159530176596)) (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 14228021332)))) (.fork (.fork (leaf 136353669906516) (leaf 14698594390)) (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214)))))) (.fork (.fork (.fork (.fork (leaf 14362239062) (leaf 16309207126)) (.fork (leaf 136353804124246) (.fork (leaf 15034179680) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1ffe5cab425281d641dbe0f1f03cca3cdc1e7d6f8608fc8fff2e50a113009080756076f03be90efc0780b7c3047e465723ffcb80c8a27028a014540a2c075c03af01dd40f2207c803e481f340f9c8f9e07cf81f440fa404810483032d80cb80ac72c2e83e9d0d0004e605ff171c9141e050d0284828580f088f7e47b7212900b5a439c457f16b40a1fa5957080ab614d6575706d0a725c51453d029fc0a840a870252041a9250807844378a1bc91bcc8afe219221b681b6e06dd059f01690168c0df6039403a380e180e57036e01c201c9c0f9743e63709a9b45703d14fc0541057f10c91167c5c3803c236b40b2ae510907cbab2b9167e46d057cc01b7481ac8dde2bdb811b411bc08fb47bf358f2d68c23980b480b4607cba1f31b1d85a656deba71140dba06fc0384038580e1a0e4e039501cb00e9052f007bf2275cb2b852a947b722d9818ce440a209596b4c4f757044b81e8541057f113e00f0885ad21ce318e9b5a143f6094844f80f09439c459f165a90a240a26028803db90f08da6b1efd5be82e00a30180fb807fcb16b5bff43cc5bdfadfe23c981e7f67d2b7f08eef077f01e06df043ffcb7e60fef03fc83edac5ad6fb8b7d25be1461f03fdec5ac1d800ed40ed604e702bfadec43efadf0c3ffc10ce075503ac01d951d9c076902735bd682735b3283fa013981ffe076403be03f990fed6f5ab58f6d7a7f196b5eb79e8ec7077b83cbc0fb40fe703fad8b5820036f3108196b8e195cdb5e42e9030fc0c40062203b403bfc1f4c0fbf0563961740ffc86802dd581e21094805ad051302becb2ae5ab205ff10e715964c6d0436e95edc0f8c8509288010580a027405e17fc050d2dc302bf887388b3e02d202d181fae87f06dc9a127020d484a22d3236dc4b5a4c430437921b741b6e072a03a403a9ed73558e0b4b2da65429e01b740e903da703e3305801ece89cf02500670c3d4414400a2407c647bdb4b440988c0c24340a34190d088682068381a140d200d4e06ab01a54b4cc11e02207213b6d31c32bd14f40542083522e1cb4c886f1437921bd1b58c86da06db81b800c6406300329167cd1d4e074e8d2904006dad210280ecd6cca195cdb3642e8018100c0a0efb03e801f740b9405cd2d9c03c3d09480ac72c2e83fe90d0005ad051302bec17fc439c430e344290d9286ca46cb21b31b0a40682068381a141a1e59aa8da10afe02505046ad9a162eed9941001102e0bfe2d7216cb108980755076fd8b5ad7196ca11d9c077eb16b0fff2d9201d941df55936b6428ec7077bd8b58200211f9b5ce844d022702278120e0774077701e00100e080e024001208b62258b80f05064d034016c35167d6b8a158e0afe2d83b67c00ed884a4b59359f003b622898094858572cfe30e7158f2853c053f144248da0af98235313ea50dba40d644e781c200e1a0e4e03961442c08da08de03b823b9933f6050903b931a19095b676eac8362d6a70456a0a0690759b5bb0ac7b0c10400423f21134089c58568253086703ab01d781d9e076a0273564d8657a1cd00e98418222b540b30b91054481bb514b1edd0784451301290b2ae5852165702ffa1b8c1d58b4d50e721d9f6162195c85d2061f818800c44065d03b401da81dfe078105cb01964b5325a904299014e4b5525ab103c42289817fd6a5617fc5a954288014480f8c8f7b69689696a061432bd14fe054202520171020d487884378a1bc91bcc86f4436d036dc0dba06e005ff5a7e850782ff8b52a84a482e3585221ce21fc1b4d80b460f110bfe0657b69cd09380a7f02a1012900b88106a43c421bc50de48de6437a21b681b6e06dd037003a381d3c0ea708aba1d38a04eac4205a3110c10ccad3820fe1439c6d3601e2109400b4603f831196b1c4289ad1841692cae41db1abee0a262c292c7982322cc7a06eba4982a15085823f2277d114e04550243243e90d288d0706ab4401a95a420e8657363610c9a5a2e42e902e98187e0620031101da01dfe0ac7057f169080f10d95705ff10e715964d8522c9a8be609f73035a09400bfe21ce21434168c05a4221821fc11faed85220d4a1b740e9043ff1ea7a1f19338652e10f5159572c292cb2820036894b3fa8a8e054783af80eec07c807dbd895820021294094c094e025403abc0edc0f1f03c916239139c0f27457f90815ac8659e420d4a65fc74340f0643cb21b7473f8050d071b107094442d9ea0260b06c80f2a869d469fa1e390d0406860e16a233c0d24045478f104e62cb5167dd1d7e0eee03eed8b5aced21d601dbc079cb16b0c36073b83a393674143478f0869043410361c317161720b90863205b3015480bbc8bee970b0aff1d0d0e8a08352b9fc036e81d208384d8e24443585e09890ac7057d96690b3784f580200211f9b0b0844d022701de5b396076c6ce50b1e6c9b41692c2b423f9b0a4593527aeabe6081ac85fa046f811b46c0e090f5cd4229d8b16868920ecc0efb02e51667d17fc439c677cab2810d9286ca46cb21b31b0a40682068381a141a1e41a9469381a641a7c068e036e95ede9da5655cb2f2599143b303bec1e1e8bfe21ce22d181fbcd8520e22906a50dba07080386839380e580748a5cf4f582cc701db2c2c4100108fcd97d422681138113c080704070120009040bfe028690e718d0c85390988ae8b023a42ff88738850d2971c4f2acba165c90ecc4a026a899136858f958e2ca842ff88738d96d078781db27d642d181fbc0ef6b0b1047e4657214540a2c075c077381e440f920f9e024082418196c065c0563d95ba94c0400857f164cdb29ed9564473585783c2212800a1a58eb45a3163b07fc506a608008f976c9c01e11094005a421ce363ad0bf81854450b8361d0d8c86820687834580d740d7f036683438a6de8897431718a3ac9a8b2b817fd0e72163e5638a2010bfe21ce364881f2eacae42d202cfcac7007845b038be6081aca5cb046f83db955fc514b1efd0caf42c2163b511cc04a005a3014340f98d8ec20d4a71140dba06ea038401c341c9c072c03a40f53da5e00f7e6954a2d98171e8e664733a1b681b6e0e96075301c841d3e58fa4318019480ccac6cd69c102318824e3d5e08028caf48abb1aed7c28910702aa019140aec8665441b161690a40b10a9e981e12ac701f328738985446c3a1b190d040d0f068b01a401a1d073e0b90bd66464703a590bbc86da05eb039980ad48598171d58d543e4161747d3d63380fc207a0076b81e081ff407feb16b0400467d1632908196176b19085d2b0bb58bf42e801d981df605ca02e6827380a1c05feac9958b82c5d1617509cc0afeb16d04004205585d82002205ec2ec2e5e00442bfac2c5617d11fc864d2c4616238b11e589a057f16281163e2f982b1c103597350846d053b0243d4db286f142cd22b8827313d60b0ae0bfe21ce2b1e67d641001151c0a8f075f01dd8080a080f05cb82e7815fc09ce7f9b0bfe6c0f040042065851847f2fe2979bc586c2c4322439a1ac23f9b0d4ba766c3b023ed11f4d874446b8243d1bcc86f4436e81b800e7041c243a73d5c8376b593a7784100508b80411436cafdf80db406ed1b4f88fa96f58e7f27aed14250dba06dc06ef01ce087de88fb447d2e7f0a108898ab0bb614617fcfb5a2c484c46158f5c620d20beae8d0108fe448b046184e74fac82d54f5a84730853d314b59c20dbb1b42163f58e208008fff025281298129c04a8075781d640edc0edf03c801e481e5e0799479b03cdc0f3c0f3e03d021a0017fc04e62c1aa29b8262286d4434101a75fb255da4afd457e9453f15ff01e0c85ad2c03a14d80a120a1603c721e3115f64f5a03caa32bd186c0986469f21a810d0a0d0f0346036580d6a0896430ea1879184e060a2bd922cfc0f2cd7b7436e81c900e98075003aa11b41afd6beca0332a16010b6a60ea7ec8869d469f22bf80d040685069381a300d5c0d960958d7f082868fd910d3a8d3e434101a141a4e068c03570365823c00afe044ba225980d0078a44e78478878b4283dfab42bf8130c869d434f234f91a7e86a043410341c0d0a068606878349c0da8068a034601ab81b2c0692035a84ac4112e8896430ea187910de087f030515e4c1e0c85ad27ad01e55af62850903c735ec9167e0796446f95edd0dba0de6037d01c500e68074c20b8214a820d63c5a0e10070d072701cb00e91442e15dc159a11fcc0682bbf81e29af0c565e42a2a1b741c4c8e27436e01ba81bbc06fe074381d180e9006da06db81bc41bfc0704074b01c080e5c04d444c7b59686c0e39f9121f047e4286901a00f14d77f2bc315e2cae327196167c0b4602d201e59aef41e5608fc8519051f0dad10a748489024a84868657214900a7486681e9d0cbf861b015151c4c8e27438aa1c590db40db706df01b800de20e96074f81c940e6c40ee5f7e058082e42127014f40a7f02a102a1c0948106a478321bc50de48de646f3a1bd115fc06da06db81b741b7c06e0038083a381bf60705039c01c000e9c572e459f02d180b48501f43cb21e550a1a0987469f21a140d1806ae06cb14dbd112e861d430f221fc10de40680613818280f1484d4426b2263d179e44f9027121779097c72ba08fc850d04c3a71950d3a869e469f234fd0d040d07034281a181a4e068a034601ab81b2c069229b7a225d80d00489a043040047ff8193419f40bfb2b7c21294094c094e075781d641dbe0f1f03c903cbc0f328f3603cf03cf8ae0284a4078322bfab3c55bf01e0c8a1e02d282bedfb1c239809cc0afb2b3bd640865723ffcadae8c3e061f818800cbc076803b503bfc0f020f3f07df81fd40ff2d6e403c421290139c0afeace90a1e02d28bbfd0da086d246d3a1a080d0a0d0f034081a301a4c0afea10f0cae47ff95af9197c0766076783bec1dfc079c03ee83f9c1fee05ca02e681968196e0fef6b6083c3d143c05a504e7412382520273815fd59aead6056b32b5b15ae51d8f5a8a1ffe56a703b2d6a287ff81f34ad4e1f3a1ffe0ef72b538efa8473028780b4a09ce057f01280ac7c3aab0e505049ab50a12901d5c076c03c20273a8444139ab4e423f9195e8b6702da128bab4c03ab80ed80784a11156932b48a11300eaa0775a111086703ab508aab3e158fcad188eee03e4c50aab4023b9c0f220afe2b4290e719eb4bbaa167c05aa05a783e5da0f61f328a148ede057f159b21cec1da40f0007d2057dcfab82d2bf5a859f0bbb5168f3d5eacc4064e436833ca83694100108fc844d022741aa859f509182e8017449ff08bfb217d21610167c05a527ab8f0f859f016945dd8cf5a0f110de6038a01d30a02d053e112c8897443f821bc0802861e430ea1828184e04d64271210669aac86d9cfe415fa1c9c4a8d890206c9436621a081a1e0681069381a3a1e4c12907fc0e8a60afd280a0a1c700e15fd280a94048bfb1daf0401447f222dc08b448320800847e4326954c9102e044c022681138113c0907024201dd01df60eff04038203809000482027302ff88738d61347332399d0e6886da06db81b740db20e0f070b81c981cac0e6e071783a181bbd57e2aad85602474b23a5d0e9886da06db81b740dda0e2e03a103a380e180e57036e01c201c9d57daabc886dd036e037780e10070d038c039380e580e8703a455f6a7ad076caaec81db19eb4510b058303b99827a546a0284957948d0cbbf3029904c4533f886d644bb1cafa098d1db8374037981bdc06fa038a038f80e44072403a801d50abaa850d2340af1e17d5c1a420ed8cf5a061b156d514fc05804657b55d00ee289cf03b8357050db40e8e29c1019950b6a2c4229bda189aadbc32bd0db20719039303958a9108b060313151c80cca86312a9e0772847f21721195eac496acba3a390e9486da037001b640e320726072b01bc0a9108b060313151c8a8d406654487a18c418be077242ef228587bea548e43b82898a1714f599080288fe42e4232bdaae8077169c1019950b6a05c645bf0243d37c0360742a2ab1080a54537b42ef23b990c4c066a03188f58017cc050903b92f7d40ee0c2e268df210608262935a5c0311b820c2a111022520539029b011258ec621da11fc8caf4737239bd0e708739439d21b681b6e06dd06df01b800dda0e2e03900391c0e840e8e074f0395c1d4e0de6071f01d301c9e0dbf29ca02c180ef285a403b6351a85bd6890f609886f80aa7685be05c3019955884537b4313019a80c6251be03b921dc1142cf7d60b8cbc1a45b70191465928654432aa3198a21d4dcea6c686dd0374037981bdc06fa038a038f80e440724039a01d300ea007542a3223a391d1e874a436d036dc0dc006d9038c81c981cac0e6e06fb81c280e5206f005ff55118c2a246b868b52808aa1687ca03e80fce1138f489e09cc5468023f232b9a9a48514028b01f201f3c07d102408241887388caf47cb353cc160c0f9742d201e11a8e454884332a189aa26c100511fc8caf45b31522c7df805c66a4403d1916fc05be1ffa21e11121e86654336815c80a1a04a0048fa64d4114c08be045f90428a0b6841147b72f1e10d04042020e68347c46b41001a99c8a8e0547cb5c820030e71a97085ca277ca1b250d948d96436621a081a0e068506878349c0d320d3e034704ac42fec0896515a2108a1c0432b987268c3f2a5101e210b48050d07ebb3075195ed48b05b30fbf00b8ccdc742df0ffd182560665433681838096b0f1611fc85c84657a23989eb40b062a350243d5892d4886a390199518be063102ef23deda91c8a16113110b8a6c4c10058294aaa836cf0caf45b3018c0dee4100511fc85c84657a23989eb40b062a39019950b6a05c645bf0243d37c01c974307015c80bbc891f422c88988555010460c8a05be29b722cd90b3885c6488121586382542c408da23ea0eea0eef077f01e069b253d60a8ba8775077783bf80f020bfea6c9047e46573507d144e0514028b01f201f3c07d129ca0139817fc0f9761ce21690a87c1e1211fc8caf466b833580c6205c647b722df8142c3df51a7e2243d1e8c88a61797091f847f232bda81688fe4657a18985892d42a0332a33580c6205c647b722df8142c3df51a7e2243d1e8c88a685c508fe42e4219140b7c5382032aa1719220485e60224212669c1d50690f9407d0027302ffa913d4e5017fc08fe4657232bd09cc53db29d921748187e0fd761ce216900f10d401032a34ded0c8a11070332a725c121e8b7e02e3216d5624c100511fc85c84657a30d8a7c00665462f819a819ae0cd60318817191ef68b7e050b02b78121ecd8957970247d08b2058060a6a38b90db406d90393039581cdc22620208aaab02ef417210c8a065542f314de69b9c32b9195e85d00302818180b944ef94364a1b291b2c86cc43410341c0d0a0d0f03408349c1ade0699069f01a38a76cd3c20332b4e0a7b3c1001195e8cd60318817190f788b76050b0131115ec857844afbf18832a219200f8885095e0108fe4657b0e4da748065469bda1914220e06654e4b8243d16fc05c642da87d5847f21721195ed3960332a19140b7c065542e321798a6e6919a429706434487c32bd0cc126260b908caf69c5819957f1e86301ffa2ffe10bcb4dee0b90864502df019550ca8ccbd42f3014b823354dce0b9086451f65219550ca885f102f35373832b2ad2e9b9c23f90b7c119a42e3214b85894243e0b908c3602ef271b8300c27388d5410050c8a05be059b21671085a158a0caa86564647019160014273a1c9c1b700dca0dde038401c340e300e4e039501cb00e700e8703a40139817fd4d520850104694040401447f21721a67a84500228811480eea0eef077f01e048294076d428694cfc0ef4bd4f65da81779191d3f0a0b4840fd7db30400692d0ff40a5ce524506573489c8738d322461f818800c44065e03c42143489fe85a4025003f5d8860bd4f627c81f19a58419c307bdb10283d454c7d0a1a078487270400423f232b98d26d2e6467b814c80a680539028b01204120c078442d203e5d7a9ed2f007bf2f460a60e8682068b01a743271416e1ffe0681035501ad81ade06c206c3836789ebe0b7b1e7cb41e95e58504d034f264d40c840d0707a3227f91a9e440a0473ac778200b05ad89f2047007aba1045082419a34341505b83e8527aa91390e718d268cf7033e48e0a20503deda58452d102622261d81848681434101a401a9c06c9030ea1879184e060a88510400434ea1a791a7e8682068381a180d020d2703550353c0d2411e0220731005e95414c80a7252b4206121a750d3c8d3f43410341c0d0c0d2703550353c0d254aaa0d028d06434221a081a0e06850348035381aac06950c76440e8200211f9195cd28143e030b84a5148514028a81458196c078442d203e5d7a9ec40a07b7303988300869d434f21a081a0e06aa06a781b389e9c8455047381035097427ee8918131120cf912440988898747872169023c1133e1f2c448c03e030b84262244911ef887a482e803c3d9df2c39c4286816900d928d9643f521a080d0a3d4f4340834f809888987693301f11a4be3df11e9d040160b5a11c089f2041143d9210488e3410010f88c40a025d071f83de432b911cc524742e8032f80fa005ca277cb442c0d9286ca46cb21b310f888682068381a141a1e05096d990400692122a38151e07c896b704016912023e911f6b858046f02c180822c13d020f020d8186c5227188408989a44c86f146f3a1b681b7c0720073d838fc0b0085b50c1ca307e096c289e5b6432bd5f301996a3c68fa626bd1442c82620b0603e3342c4827a050920b003d9d0fcc88fe68f9216d4a41c090f684234584a2f285229b8f040142e434458148c4dc744e78307c087c51fa02ef232380caa8be602cea213c08f24bc9616fa1064a3e837be0b908c5f1621219590ea28bcf06df0381c26b423f9195e8665474b21d350e9c86da06df01b800e400e66071f81bd0121ed116a3814f5a209882c18a162413d28ee2289e1c9d442c0800847e447f230d8a2c0844e044f03b990a1251b2474b21d350e9c86da06df01b800e400e47073303a781c7e06f40487b44580ee4d1b902c0216d8a228171a186c0580456f0bcb80b6c15d60b908b6e05230b1080bbc8c8e28d186558657af5990cca866628b081dc9a3468522066b81dc10ca884ad031d01311243b0ed611fcd1790487a2db80ef088fe42e4346350baa05e51621286f51d3c8e9f43a8a1b681b6e0dbe038f0399c1c8c51110b8d05c84657a177922ae8c8e05f3018980cd4059d5efa811e40ee0c2e2421f01bd51bde86da06df01c781c8c60e6080285c84657a30d80de28de7436d036f80e400e47074f038fc0b0085b516210177922ae8c8e05f3019a80b3a98394427820be5e4d45342e4411f90b908cae4657b0e4d0a280516024082418196c065c07bf23e5d0a1251371eb321995a2960f6e431881482203c3ffc8300869d434f21a081a0e06b606b781ae40d840d8703600160816f60fff27af816c85e58507a454f5077847f21721186c0e9643a6a1d390db40dbe037001c801c8e0e66074f038fc0de805804487a16d80b8cd11607b73445183008a46162101a750d3c85de48aba1a081a0e0bd7031340c6822d028fe720c23f9349632c94c1ca1668122d052a0b908c8e05f30b36846fc16ba7ad2ca0a84a1425d0d00510028812161015f7333258f22ca0a1fb46d066bd143e2877c2bf89eb450f1687831b4111be06dd038401c341c9c072c03a4416ba8778b2ba1c9c10050b908caf461b11b41388a06dd0375037780e100e16072701cb00e70073c074381d2013ae0b06209e942c4a178bd3e2862239991cce86da06db83a580dec0e9f1eb32199516dc2c420300a455d191c0be62366ab80508f2082f123f08fe45c7a2e3916dc048c023e339040b34cb2611fc8caf684f0243d7acc86654378a1b681ccc0b8f433750ab8200a2df808da414a459ba10620b0c10050b908caf45c7a2e3919ac1157432a22f3c0b3409ee20a521060231423f91d2c874e436d01b801ccc06f42523508f03c103e9e84441934a11e508d457f13d69de0cbb5d15fd3d6a15fc4f5a177540a283af03b3c15fd0e4e139c04a0839f106a4378a37990de886da036e81b801d1c073803a73d6682871a92820021a041adef86e080085d4494fa1a791a7c86a0468381a141a1e0d760346036580d6a0565683122bb80c3a861c429c82efc8a3e225e080088964224a14e4104c061e45df8b0e820021a241a2c069d036482259112e89874262221d9084409962093217b830e42ad8088411aa49310579867d02fec83d70ea69ece850d05ff026b89df286c94365236590d988682068381a141a1e0d27069b01a641a7c068e81630caf4378a1bc90de886da06db81b801ccc0ea703a70171582844d000ccb41b920cb22b390d0412500340c30382003406c23f419550cacbd661eae18d28243221d9124e082678f10ac79f5308fe425082518487d3fd10b9405cd05ff010019df286c94365236590d988682068381a141a1e06810693834d80d320d3e034704ac4456888966145010880988850912f50ffa576b833e817f6a97a195ccfac4310018880fea4f5a27f581ff95dd92eda0b908caf461b01a0017fc42dd56592be605bd64f5d67dc9035911f486ed4377237790de086da06db81b740dc006f1037c81c640e4c0e56074f81c900e68074a0583016019f829be002db017190b7c06655621017790be40be60b3b08fe4487a964516fc052c0d4a032380ac42cde118c08df03e3214248b468532029c827f91aac8d57468381a141a0d0ab6971d0e4e187c0ff797554fa3461f01e001f7c0ff70c2f87b4820033e65151c0a8f07db81f780f588bfe0cb9a1861007d3e399f1e4f73477b83bec1dfe078267ad02fec34930e720d013e261ffe0fef03fc83be830be1ec60800847e47ff93dcd089a044e044f03bdc1df48efb077f8201c101c0480024101dc517fc3ab648dc041ad0a7205368cc74f6727b803d9e5d542ff81ffe4f6208dda1fe585bac430429c814da349c32b9173e06040302861a03d943f9c0fea11bb0f610cae4303056e97cc0b7ac7a0cf59a0b084f5745ff4a02a7a8a289c0ee8079003e803e9a5d552ec89d4c43bd9e993abe0316b4fc865723ffc9da04ee94326828987978bf8805ff10e719e4e8c3f0310018880cba065e077f82e580b9c0659279601699163e4bab263a823ed08ba0f7b450b12c211a9ccf2a0d510d7b435f21a080d0a06818aa70fff277c22c7c5f3046aa42d321bb50ddc8dde46bda1af91afc86da06db81b740d040685034301bc41d3e0681036a01a301b2c0d3f277c93c2119ee067c0537040fa77ec18750c3c8c2703050ffd00b8cbc97665ea2d9c0c8a39133893469342622261d0a730a2a812432ba97564c75061b023e911f688b6022e0b21a34f41bb50de086da0370039b81d2c074a7ac94ee2477d83fe919f40bfb21ce2143a31d42ff88738ced3065733b5d187e0620077f81ff919f4050e8a874ed503c14393867d0143a435c3e9d19f4050e8d270400425302538129e0f1f079b01e7899aa8bfe2758228987f102f98235521bb50ddc86da06db81bc41d3e0f2744c322d980d3a8d3e42e321a080d0a3ff4436a036580c144eae0f4090194793a1a7916cc4dc40683936ed0f148d4638030400666c22c7c9af44e5b467b029ec0a800a860806a3a591d2e874c436d036dc0dba06ed038601b700e100bfe272f068f013ac4e5d2741a129809500f3603d02fd910f18cdbb434f26cf0d99432b99cee4e7b432f03bfc172c0659249007fe8200211f99cde4e6387270cae45cf832f81df605ca02e681ef19ca41f12089a044e044f01210100e080e024001e090ee48ee661df8f9fe33a411f9195c8514028a8145a2d9c1176720c237c9c85088208008bfe272822d989b884e3666fc8283c0a233876890e448181850f270657338e9173e06040302832f81df605ca02e683fe90c388cfa02874904822e047c8200a377808f8884f046f92f25083240320ef007e607cb102887e7c2d989b88040045ff137c40b8c8e664733a1cd10e6a86da06db81b741b7c06d9037881c980dec0729039f037780e4a4df92709868f09b8e4e15425401e819b76878a43c6218a1efad0e7194e73826080288fe422e90bd508f8846d04278243d97928a3f2bf70cae670293725196d29d608fc8cae47ff929d5120c065c07d3a3db91e8c8b7b425687180361432b90ba206040302832f81df60f4e6046861c8200a23f9195c8caf45bb02df80b7c4da6436e81b701bbc072a26de222d808b8045d0487a1045347806f4421001b800e9c066543331371c9b9285d1030201814181c0cbe077d865210f788f4e430e2299c093c04ad35bf4dbb26e2c39c8657230fe6c4d29ce6e1c13224e0d362994ea8fa747b723d1919f4062a7c8d4d5a08030400425301db81e3e079e03d02406519f4050e034ea34f99236868203428349c0d1806ae06cb04ac4112cc068112f08fe4657a37981bdc073403a601d407f34c7c50487a199537c00666236da21bc0ae421364313018d808008bfe0d1e136109b124d8a44a781e318227246e9b0b0e72195c862207bdaf7d43d4529ce6c0432b9181c07bc60898f4e823f232b991c4851607b72f7d47a3432bd0d000a26269822d989aac8b7e02df135a10dba0de606f701d300ea046d05ffa219950ae51b6e080288fe4657a37780e5407481ea7b34000cca874e437001bd0121e88b6023e22cb8109e1d5097930caf42e3239991cce8734436d036dc0dba06f1037c83a580e52073e074f81d207a9ec7c52096935040cca864599e90401447f217210c60213648aba195193b29c97053b02f38165e090f449bafcd1109c045c97930401447f21721195eccf9260ea1b740db8072a03a40f53d9a1a4d0e0332a2d9c0c6005c648aba39991cce8bce036d036dc7e6886f1037c83a7c116c045c11310b109121ecbc9453b3bfb861b4c87847f232bd186c0b7e2680019951d2c874e436d01b801c8e06f402c0410b82e422d9c0c601157432a22f380b2c2c5e195e86600322816f898e80401447f217210e5807481ea7b04f5437a865442f882f980b14058802cf2171908da084f07332399d979286da06db820bc0de21c49437b0243d14ec247e99a4ccd4434012eac793c1e8119f52ea6999c8a86051312eae5dc533310d012e5e11fc8caf461b12eac9770cc55264b932ad0cc04cbd436e932e9116c090f663406f1847f237980e691b72080286ec06ef039380e540748023e22c1c109e4c1f65da92f252bbe0a57020d4c1c8200b2f5d7f1e8479042781b74979286ec072701ca808344bc7660fa2c1c7e684002464781631983885b4251f0401447f232bd186c4c77423c8213c125e4bc9420d132187f1e86dd03950fcd00ccacc681d2d0c362634017210e4c0e6e074b03a98160e4c1d436e81ca80e903c1c65da8f570b60531cc82948dde436ecc1d8200a30d808b8045d25e4a10a0109c4c644297024dd0df286da0723839980b002e3a195ebf8f436e81c200e1a074603a40275885c84c56431802c580cca91150b8d2b4b39f10401447f232bd186c4c3a45bf824d809304c1d436e837780e10070d03a301d2008f8845c022e92f2513ac04280503875210c600b160332b308874b423f90b908caf461b130550cf20cee260ea1b740dd80dde03a4086f50caa865445f38319c384a4c1f023e222d8162c090f4378a1b681c8e0e66227d040144278472861b3f1c82e421bb00e903c1c50dea11c97b38195608028caf65f692ff08294884f25e4a1068978e86300332a3a591d2e874c43a721b681b6e06dd037001ca01bae0e4e037a011c9160f2eb6195e86ed4377237790db40db7036e81c981d2c07291d24a2c1c0cca8b860318058d847f21721116c045c022e8243d0de28de6437a21b680dba06e00374838b80e500e8e072701d387ff08b071e88a2f38557423f9195ecbcd0487a1bc50de886da0370039980e9c6bba0b6808b602e32739c23e4100581d610c6080288fe4657a20bc08343c1c436e837981bdc074c1d24afe3d121e866545c3410e87e3b2e447e7c2fee1ce417210c6433240b1d0c0603bf03cdc1f3e07fc975508fe423cc6d385b34b8f85ff4393820032e74972e84a604a703c7c1e6c079e03cb21e8117f605a27eb107de03ec21f8517f605a20287385085ff10e7194284b302597129da1c9c2fec0b450e7217fd2e0630a88d874362a1a080d0a0d16034a84ac49706225a15fe14730ad517f602214017a50112de51dee0f2f03e681f681fce07f587274b7243ab01d640ebc0760076781daa1c9d2dad144e077403c801f280fa00fa687270ac725b1a30180efc0f3707cf81f700ff90e4e94e4040065ab22a38151e077603e403edc0fbc0405040782e5c173cff2a968e439c65a812d391e7e0fbf9663079c03eecb31a5a492d2896628ede87270eee8727079103e4cb2d82e4232bd187c0c46031201e000fa40ff703f8b2ccc1ffc8a260ea6a3a3d1b6e0729058ba15340ab2204f0acb05a2028742f6a596c39c877b216883c14e1683ff4100108028cae6582a30fc0c400622032e819781dfe0b9602e70196470b407fe451312a7c1ef68a161efa81ea1939849d8436e81b701bbc0e4e039502c1c939a041142100b6809610884f20a52229a4fad162111f6853487290400423f32b0895d2844d02270227809080efb04038203809000ef642d101564409e07824cb9a2898953e0772450b11a4d77e6131142a8a1b510d04357e95004ae4255ab2a15144d285295b84a14205104749139e437d1f6b2283e2d1c11f9195c8a26254f9273093b086dd06ef039380e541d41047da2c1c4bfa88a6022e1276519be102003130abf88d26867c029a014e491c90ca694f64a81255aa3bd90ee085a203c132a7c0ee48a16025681468749a716208fc8cae654012a150a2805160517012041e8cca14654f83db9142c04ad2089a13110872069e4683834781a9e045809dd0caf422e8f86118ce4a84436e837b80e64073403a601d400b8cca8a1fce21995147e091f4677015c00ca891124f0105202003884d982948adf782749d484070e4e039502c1c2c6c1322531432b90c0806050303032fa52d4283c144c4a142539929d570b23fea91c4867c8efb0efb91d90400420601298129c040402e601e59130c8559034f21a811a0e0d0f035801ad40aa265ce87388cae6527a18100c0a0606065f03bec1fbc861c42ac81b250d9886820687835bc0d1c22091a2cc3808200211f90b90ca32422681210101c0ef642d101564409e07824cb9b27300a9a49d8436e839380e540738058382c5d0c4c0c67031901dc90bbc8a1605ebca00a51221b650db886da036e83a7893b08666029112730233cca14031b068f2471528590a6c0a6e050b1285d939849d864eb21b741edc8e4e03950319e4e1d285234ad284893ac8fa742d107cc8200b273093b086dd06ef039380e540b0724e6927650822862606338213c93b888a608f9076603b43ed48200232b993e08622032e819781dfe0b96032c83ded5b4009df4278214d012be4551081b0400423f32791113c0484077d8201c74a8464c467b819f00a68d10e195cc9dc430201814197c1948430e2583c958c11f9195cc8e593ad3fe822af0dee2389bf9c88de927490a6c0a6e8d2b1992204e04ac480b813118a01045c3aa105220318046791d3c8750436d01b740e4c072a08aba2c1dff442c7c8fa248dc4378a37990de886da036e81b800dc80728073303a381d3c06dc039c01d38171e85c6457d02bfc0b7c4959027312518195c8caf64c91264d0ba40c3e061f818800cbc0768077f83efc0ccab85845ff01488233c863005079086d92c41ffa93132616195e8792079f0e1610cca8bfe0507828980ccd246e195e8fbe0332a199a48a410050b908caf64baa15280a980ebf077701f240fba07e0058ba199517fc0630205107e28657232bd70b08a0f029f028980a22485a05ff019950ccc119e431312585197c0766077d83fe985f48cfa8b473ed42435a33dc19f40534029c8d10c1f4f0ca60b908caf646f81398928c4939461f03118188e076903c003cf80fa40fbe07fb876658d5208f62051413487ff830181d9c077e079b83e7c0fb807fc05ff10d758144437d19b605a682e4232b9195e8665433301488233c86300313018d00c6c0bfe02ef268f017ae491b248e217480cba065e03b403bfc172c07fe467d0bbfd8aa206d24342c553a48a490f879b017307ec887a0434f234f919f508ce08008a8e054781f201f6efe52195cc8fa430201814197c0766077d817281ff4861c467d01b250d98c48103410343c130e84c443408349c0d1d14827da843966476011f9195cc8e86471222980a280515028b03e9d8e028cfa8b6d047e424201e0919f51df608fc8cae6471214500a2c34fc1edd477d467b814e6194c1005103c041008630401447f217218fa886da036c81be41bfc071e072b039b81d2c0ea62458a15180a940a9602a603afc1ddc079203e481f741f7e48b7645d816310e52872a46db81b741cce0dee8f8f08fe423c822d825202cde139c48b2451301f8917fd142a43f823fa080288fe42e4232bd90a03fd81c2c2283c0a820a77029f02898143e485a2434817191cce873446db81b740dec0df7038101c841d3e47130487a11b4126e88f7634d2229808b80857044701398166e858902c504678614c48834607818240bac04b6134d05c84657b217015bc066545ff0ca1870e811d242ef233e8183c0ae7457d121c56d688f164533c1ed8657321ad0c080605065f01d9993c4fb508d270e5a080288fe45bf0243d116c4713447ba37b911bc0b2e036e810450e54754215fe3a2881710c3e03b481e001e7c07d207df03fdc1ffc84e602ff43aa827311f9d0a820a77029f028980a220a1f047b011e817fc480e241da30f80ed20780079f01f481f7c0ff722850ffe8200a23f9195ec80b641122df80b7c090f4332a10f88e268c1f06f7237bd0df086dd06df01b800df8072a070381d4809acaf31020c84b68200a23f9195e85c663710399d22360db70487a1c840e520e860d4a010450aaa0ade02baa2c790cd40c1e18df0f3703ee11fb07fdc4749650c4807479bc7ec8200a23f9131e47f802e32399d1b6e06f6038111c4c121e8937442701045105e45c611fc8caf45bf016f8121e8665421f11c4d183e04d446f7a36f8703c30181d9c077e07cf81ff228551e808fb847c5460303b380efc0f3707cf81f700ff811be1ecd0c3e03b481e001e7c07d207df03fdc237c1ed211fc86f5073347c7847f21bb50ddc8dde436d036dc0dba06f1037b01cd08e2612900b8d0401447f31ed88f7c05c645bf11e68487c23f91cce873446db81b740dec0dde2389c6d18200a23f908300479045b0243d16fc05c647332399d0db40db7036c839581d3e0411421482138166ec7120890216288cf4100511fcc78f45bf0243d116c4713437aa1bd91bdc86da06db81b740db206ee039511bd823e4100511fc85c647332399d0e6886da06db81b740db206f9037b037788e26090f4236814b03528f7560800847e4cc911401089a044e044f0201c101c048003c121688168e0ef643bca2d988ecec76042888287c0ee4c6751dcd0771489491d880ee0bd767ced04c8043b3abf8200b1d390de48de66380a36dc0dba0418022e81c300db8070803b922758877e46740773214aa110423f98e748b7605bf0243d116c473b44e78148485c4c6f4037b21dc91b6e43bf0377119d008f888df1dcd451a0ee105c842e3239991cce8734439b21b681b6e06dd037001b641b9c0e6e037b01c281bbc0716238d229f8139e07705ebb0f9d48c9884c445eb812b0095a05de43b92117418dc13e211fcc7082388b1c480a8a852c0487a22da1714148636ec1dc17aec464c5f3a8261d12dc09762086a14a877341005109c0411422e47038236888f8447a11b423e410050de28de6436d01b740dda0728073301b7008f885c6446f02cba0a4c23f9195e8b7e02df0243d4efe86f5437b237b90db40db7036e8383c1d2c0e27070b019950c6d072a080288fe421f010f4352a243e0a4444822532171a11fc8caf433002d9c7f1e8b7e0487a291a09bc11b02532163243f211f21bcc073403a640ee82e4232bd186c0e4e039601cf00e90065542f3018050bb00be602cea1679160c85be031801620949d1add0ca88b7e10df0748847f219511d1c8748436d01b740de20e96039a0243d81dc8b8f42da0fd69101b85882fd017f8194c3ffa11fc874843a52752d0dba06e0039a01bc0e76c100511fc86d90378ba658200a1b701bbc0411422e08f79f60439088cd06658200211f98c74844d02270227809080efb077f8201c101c0480024102bf83324468103b63149233f4f1e10d209f250d2308e62331a2898143e051103c123b990ee48b4721df8813c7d8e466402ea312041b0e84c44341012b40d1206c9030eb145010ec05654577044990eca1c386572efcc409e464c430a815680c3a85654364a1b290d040d07035b01b080da806b01ed7a19601ffe056e02a8b1479167e2dee195c85d462408361d0d8a84c4434101a140d300d4e036481b580c3cbdaf4667019a00c181c7412cd047e4657313fc8b468514028a81458145c0f9e03e881204120c0cb6032e01e118a4845b6057f118998a3918467dac8fa75775216880f98a2031c2c237790dba0724039a0e925186c433342c02273c16cc0f4642e32f5d816ecf91a1ffe064d22ff21a080d3a0d5f03590363c0d9204c462ea218790bc206c44683836188bfe0b7b8a334576080106b903610361c8ba8869e469f234fd0d408d07034281a181a1e068a06bb01b000d90068c06cb035f80d6a061e430ea10011ffe45d7458f816990b040b7b030a816c88a32c48f1ebb01780177e044945872209843b41f310c2a055932b50caf59cf0f3e4130e84c44c5f03db91efc896e025603d5d0a541015436e837980e983ad1047d21bb50ddc86da06db8385c0e140a0e432401918595c8665422ec10f85130287c0a220fa747bf23db981cc41805ea481a750d0406aa057f018758b4a4481431540cc90ec817b827f432b98a6a8c3f0310018880cba0b9602e7019640f10c524057d810018b108a26050f814440ffc87c647bda32790da08da6434101a180d020d3f82a345434326810018aa24553434281a701a7c06b106b381af80d8a098742623157d135c457303f822cfc0ab244af0acb08fe47ff82c7c0b4c858422b0214f014fc09cf03d42f7d47be20f7b43e3225e982f88420048701220c1c4d81e2acc10011ece91c6487c01110104e1126872a07c65ef8812e80f50c518590906950958c2ad8340a1a110d040685068b01a741b1e06c9034a813110c3c92b1044ba2658306c1ff9193c86d04369236990d040685034301a041a4e068c069f8261d8a4013128a0085ca02e684a8d890206c9436521b310d040d07068781a041a4e0d36034c81a3815f714860d0043be21deb245884c40b28958c28a84130b0e830a8d82179641a05747f03027aecf96a7cb41836147c3d075e6081915e79c10010c3c861d60e8217800c2a068222408357c895e131215f7028a11fc8de606ff81c180e280e5e039a01d046c1e243e0afd027a88f4047e4657313c90a28051589f1052a82ab0afe0250014e90d5a86ae61d90d5e82bf0169089beba0b2275247817a5ac4891a4f40c008f02349d0d2a9970434101a140d3a06c504c3b12ac2ea513490b9405cd0951b12040d9286cc42622261d0d040d0f034081a3a14551244098889874200232b9893240c02253312ac0ba88d87436221b150d040d07034281a400d5a0d5f035901b241a6e06d6030f312c00aca8425225721035082a0c2e023a232fd13ef065e0800882e0aa304004212818604bd410010bc20bc7025886355fcb410017a60061d500781b2582f00682069b0361c12f485d4421282f1c2b2c10010bdc05f004bb880e8401e05654417040d834ea7c9469f512050bc00aee0acb0681501d265590d0405ee252b0681434101a740d9209874951c036834ea34f90d04068506c38365825461752195c8c3f0310018880cba065e05cb017380cb205a502d202d180ffc8fd743f821a0015fc04a02218226b888ba8512028803ded0f8cbdf5222c10ab5253d030a885c07a844e79113588aec23b0d0342ad4342834f86dda8d1743472341c1a1e06c80366422f8200310e8855a8685034d01a701a7c04c444c3af31112dc097a468b21a3508040682034301ab01abd0fe20d028d0643410341c1a2c069d069b846a9130e844212f50f67487c106b9efa906281ef6861e43f321829f07c100108fcc3fe436e81c201c2c07481ea7b0ffc881407c644eb83ded097444050206a34190d088d070342835580d2a11e022072239c114eb32208e889df4232028d8833c172118ce0a3e08aba2f3de7e412b012be0f7b4633a31c825d011990aac14a9ed3c37980e98075003aa0ffd07d94f3fa0800840d44b3212e809d807c6429501920386f0f5e080285c8436e037780e300e36038e01ce08384a221447da23e973f843dd0208a10b415ae8bd60ab1040142e421038083c0ad745f70ac6847f237980e28073403a60151537c005190487a14e909200b7e0294a337dfc7c4ac4130e84c442bf428a847f22d9c0c6c05c6427c22df892cc1725db2c2a19e7fc2a18201a8e9643a621d390db406dd03703f4a835501b5078ea40fa0d040685034301a041a7c068d04c3b0a28262415fa0514287809403fcc61cf10cc52496061d430f21a087e8a0d873fab0a1e83ad050e7e2f42dd02bf032b9872c8cbe04e742fa827343718295417c845309dfa1be8fb0083ba0400444b21108110e401721c021a080d92061d4eb1a18541b5c85d446878fba00d2d0dca080086810693c3728200219f00a72131154a401b511b5c86820687834580d2d0aaa833410360800847e61aea1210101c204f02b32156875323ab202ea2361d0d8a8682034281b241adc061d42b702bb9f8a50d2c83d6433720a4304cd0a6c06b246b3a1a080d0a06b60346036580adc0896430ea2bbc0c2b0d2a14dd0cb60800c1eb1eb110cdc826685d460a421ac90d6a8536028481a081a1e41e4469b01a80080404b104bd098686c3af5d10d04053686630f574902c200868b01ac8159cc2b00acd0cf7033e014e486480cae4cc9102c0197ec05080b90400423f212047ae8430c218921a080d0242916181a34f90d408685068781a300d6a0897420a0ace8344834580d3a06b2044ba8a6443b464d486068681434101a740d6404c442b32257a0e0410018522840d469f21a810d0a0d0f034601ad4d3a432b90c080605077da0b9867d1faa8200a117416cc047c4427810453aa0c12b44178106408340b0746370ff9111be11a0451f100c823602958503c10fa16fc1b517a2c1b5a0b6c0521123f0cae461f818800c44065d032f03bfc172c05ce032c82738854c85360537029980afc05090200307b4857c423a434101a041a6c42ad611421a1408040d3e06b39054856750ad90d028682068b01ac8112e8896607f4069a156b07f10d0a068206b38345a0fec1001112ec1a0112d0400434601a54112c84420206a5fda0cd509ac850e057e2150b057c958d0a450d3a869e469f21a810d040d0703428343c0d90068c06cb01ad47c24400c0306861c820021311130ec28a434621a141acef5b208008897605088968200211f90d028d06434221a081a0e0685068b01a600d3a0d3706ab01a5409888987495882bf8112e889644138108812cc995e2006a25e9124e049513fd0400423f213b07bea42544340a1a110d040685068b01a741a9c069504c3a4ac415fc0897444b2108884aa09df4244abef851b2bef823f22bf8847c8534029c909010d3a869e469f21a081a0e068506a781a3013bc89df444ba225912be048933612c7c61160400a11c24ac51a4e868206c781b26117cf5d0845c2c84434f234f91a0e06850364036580c1a187a0800840284510987601a810942362225a0800840d4d58018790c1a86c846838345ccb8c1005082290204237010a0503c2898143e051103ff21f191ef68c9f4368236990d0406860340834fe06141a050d0898f9434101a1408c80690034a90538833cfff915ff0806813812b1810d3a1a73f90f574c20811104dbcfbe044bc10010d42400c42630345d0d188d070342835181ace0ace607f0fbe0081a882e099911e2422211c98340a34390d040d0f035901b240d8ca03e0800c1dc4206a1ac908840ab603413edda05692b19f7c0fb800acc889742ad046bc68b436590d988685068781a440d1d073e8148187611dec1bd08f104006073066accb9423f9147c05454296014a8121e89d7045f89ef839c01d21d25417517e9085f0252d0400444ba2259104c4a160d6486b4435aa1a080d0c0d0f0340c1368200a1721191e064802ef22f580ad48429158d0afe7e750714039a04569171c88fe4657afe2d22fc867937e504147e310d27434aa1a080d0a069d7a25047e4243215f8831c19a029d4100108fc8d1603480225d112c84784477a1224104c0421049390fa8364a1b310d040d0f0347400c82bf011102370225a171c8b67260309874262212e812ecab2a11be064812612856d2c8c1b251b2c8682034281a041b0e0d3e317d050d0f1108fe42a2a6f80121e8b7e126f05c843240f2cd0ca8865545f30b0f50b3a89d646338b06821484118292c15382002349d0d2a8682034281a740d640684114c903f8206c19208288f2ce12de64967dd610020988bf7f130f3fe70a8b08a708f1091f42baa22d8557c289823e47540208cea080ba8861502ad1187832a225edecdc17217a9e86451f65217c50dec17210b7c0645059b2195517cc86f6116c247e0d2406a07f031d4d1ffd05665f7020358200a172108343325155f110708d0115782300155458f41e090b5a1db212de67f2080084ae04af102b867d0e82c254686c94365236590d040d07034281a041b3c06ce034881b480ca0929d0ca3051a0256813112c5413320a40b0e6148c247e1bfc070481cf3d27121f0400434821a490d04068603408361c1a7e040d42622261d12bce81615f688120800847e429c84c450da886d646d721a080d0a0d0f034801a100d2c0478607488ef847f232bd169c717a0822901b0dc90456022a120084c709be8340a34390d040d0f034e81b180988898742581d5e847f232bd1bcc07340835216b816bc1716195e88fa495621bb51bbc85be036d01b740cca86f177f140c0206121a750d3c868206838361c1a9e05d4425809de84c3a12e963e41a051a1c8682068781a740d9206c60ca504c485b302e3d1ccc86da07373fda85e784b589588aea5e62446e0221a402d352f0d27434aa1a590d040685068781b240d8a0dae3ac90d87036a1d63867d409f841381088206c1438813812b181090d27434aa1a590d040685068781a740d9206c506d74091830219368988818750c3c998332e106c9436621a081a1e0d27034704ac6006501810cf80400602806648805c0897444b30170110e0442200b862e080e086150eb1a175132ac0d964206a1a141a7c4a7e0800861d501d03659081a8685041392688443c00d823f232b90c3a861e42650265c132c1c110a7540500cc9100b8806e86d4436aa1b590d040d07034281a600d3a0d37034201b143170fe0a80869311436a21b591b5c868203428343c1a2c0684034b0225d8064225a7cfe0897444b300f431703d767b2f06c5436321a141a1e0695068740328988c02584bb195682002261d0844b1f20800847e421d010e4cd64225908fc906502209005c317018c4093ca418c2434100108fcbe7f044ba2259110e0442200b862e05290040d48318209c32e0121a0800847e4362a1b190d0a0d0f034a83438090c9063081b043932d10897444b210e8087266c27fda100211fc8caf4330016d479ee171a0b908caf4319018c0aedc2bfc74343f9a5ff001b740e38ff5e195e8656432aa18c0966c23f9195e85be05bf01995121e8630392f0a8e054781014101e0b9e7f9b0554162f0caf467f033ec332c2e3d225e15da0dba06e57fa106dc4937a1b741bcc074c1d51115a82a9068e90dac1445e68c10050b90856d42b622a98154e3a550bbd040144332103821942ff9fe5428780b4a491e7f8a92b14693a1a080d6415960aca86b246b32359d0d6aa00f43410341c0d0a0d0f0693834d80da8069906a781a300d5c0d96035004c44112e8896430f211f9195c91e206170221c197e8486428f033380c1804891fae8655d0a7484c444bd213e813be259a11fc8de67dab0de6039a01d307cb6456a17fc125a32e70cae45ff065cd0d649c91401f0caf439a01d30d7741b75ea7cf4688bf412903264e9021ccc8734436d01b740de20dde7e733f75098909875fb484c484afba0c836ca1b711b7e86da036e81b801d1c074c039d3f6e82002225d6dda339e1e622209c0b92259a73f8222c432b2f5707ac0fcca080088ef423c2211c082a1036796a1002080084a604a701e81389484e67e990509050b025e9fa5c1e8119f404e61fa609868513014480a200f0643c621e3909cc0986434ea70f834f41438df8425984c341bb40de8fce60800868106c3bf1a83592359d0d688682034281a181b0e0d9606d30175123fc1876139ceac60b54fabe11fc8caf4517814602a2c2d9c0c602c7a11fc8de606ff81c180e280e5e039901cd00e823f225f928243d0a58787a11fc890e0290b7f48657af3f90b8c866002968f50c2dd41c900b00e9260ba8855d081b0846081b0cfa1d410f9b90e34100108fcbf0044038203809003ab21d4c8fb717d723f014341011250a6c0689034e8f9950988899610ed3eb9112d09ce1f768813c7df2fbd211fc8caf45b33d569f743ee6820022b390acc8414260f04004567215997d720ab60224a1050206c14e472344c46081a897a0417098694a42305902ac34191a1c8d07068781ae00d8cfb6a08008ace5014856686b7857986b78361c7d62175275043e6e1eba05d49b03b97c936c090f8200211f90812040a021a810d8090a0806020301399f56416f80a5a06450cf506aa46ab21a081a0e06c9036201b54eb2434590d1c868206878361c0da806cc3ac90d16434621a393080868203428343c1b0e61ee0c2a055a0af53cc711f70682036a13119f41a29b80a120a161f4d21724226c8d164346261010d04068502f0830581a6c0d3e04c3271f44bd432b9226c8d16468ba1a310d1c984043410341c0d0a0d0f06c381b500d320d3e0366017510c3a861402f7032fd130c860c12cd3e804988a8a5836a444d91a2c868c434721a080d0a0d0f06c3834f80d98661e316cf5aa0d3a8d3e434101a141b0e0d961ed685d49f35a17b40bdc45be0c3aa00f06cb215990d0a05f02339061e494c21b251b2c868203428361c1a7c05d442f809879d510b8e823f232b97c8c848503b40f9400c3c861d5ed68183100cc1b251b2c86820342835bc1b0e0d3e02ea2261d0bdcf50a195cbdd31ef6a19787c4809874262212b87c6e84004364a1a080d0206b606b7bd9a820021879132c3e2c0206a1a050d0886820342834580d2a945a080084220224a34590d0406b606b7815b9ebcc10010d3a868203408349c0d6c0d6f02b70f854081abe1002210579863382d9808baf852256264d622a2855424c3056650fc04c1c200423f9195e85a405a303f5d0fe08c6705b30670c0f8c8648032a23a391d1e8748436d036dc0dba06f1074b03a7c0e6805c645bf016f869d8243e095a051a02622dab44ef41001130e84c4425d18ad9ef521b257b0646be0c3a86150200217511b0e86c44362a1b190d040d0703428343c0d3a06b806b703438130e84c442b7012b87af210360822841808f90400423f232b9089c089e024203bfc101c3db646c3a1b110d8a98b603410341c0d0a069d0364834dc1aac06d604c3a18790c3abdad0306025e9207c867078eb05d45ed6a1b250d0406b606b7815b9796440f919bef2ca195c861e430ea18300bdc06142c4d05c842d281690168c07fe47eba1fc17966bd4f43240ad2d17ce0c67384b040d421101094969417517b06061e430ea183008fc8cae42ea218500bdc0987434ea34f90d040685036a01ab8197e8514028a853a820021b251b2c8682034281a041a7c09874262225dcc56c1001084404250af30c1704af118382002361d0d8c8682068781a740d640d0e6f990566514c98d5884d017510c3a84b943ad06555eb00656832aaf57032b440dd2060478a0b908caf432283239cfdc1721195e86320318017790c8819960b8c8b7e02df0243d0cca9be00318119e82e421ce00e900655432b2323882cc1b251b2c868203428361c1a7cce7a0a4215160800847e421a821b857b423f9195e8a46048f12939e9a813980f1cbcdb02950f16820021298129c04a802733cdd8273018754074f4a614de11e04b07861d822a840d86cb2f465e68432bd0b680b8f47332399d0db40db7074b03a7c0cca8a4603180b1088abc6fe4657c4a79e7b4349d0d2a8682034281a740d0806c579f308fe4657a243d08c486f4437001d380cca863005b38b1792e5a591874721d290db406e0036c81bc40de08a525f3040367834852c38530708070b0275c4f74261d79ec757a0930170a08008987494fba0c82e4232bd5bd62f9812e58199511f486310376a1bb90de086da06db81b801c1e070a03a50275c0cacab4b0d5289ee857fba3b82848f364e25440e524a2f2e2195c869d469f21a080d0a06aa06cb0703c27f4f32047dc1b251b2c868203428361c1a7c05d444bb098791f308fe847f27504116c243e080089874d4d897a82950daf00a8a88fa48cd87149d24a1b741bbc07487499040044a70253ce0741298129c130a0c9086f60800847e465722058102e044d022702278113e0907076f03bb809003c984339019c00ce2061d5b7481b25444806821138a1ad81ade0bde25ad3c9036830caf57cc0880c70b0866546ef22d9d0a741b250d948d96436621a081a0e0685068781aa80d780d87036c01b380d220d3e06b381b480d1c05d445eb8185078ea3c7703b62128023a4239878e8e966149c27fa1dccbc4103b92f11111be3c5003c12f1140ef2bc61436e81c200e1a09d604c3a12e412dc077142950a07847f232bd1bcc0dee039a01d300cca8b6702e322dd816fc06744487a14c4116c1be0094b891f8324086f50dba04c444c3a12e4095a077143b8214a8139e70a618ac327a1dec8b7702af05948657a13b077f407825e158405575fc86dd06f301d300ea03ad10332a23e90a4006f0513fa1b800c90074a162122d9d63ccf0301decac79455b8117418ce059442b2a2dd80a9a3c13023e211b0783486dd072701ca9e06c23f9195e8de6039a01d30121e92c00b8d06ed437721b681b6e0726039482c1c2c74100511fc88df0324089fc44f021bd423e21b7408b408b706f301be8121e8411452b02df8109c24de193c8b4718bd08fe49562456916fc0b6e121f0cae4657a1724177c04e61dac01e0919f43b6503b92ee8c1dcc9015436e81c500e68074c03a80eed519be06580332a148077961b414364a36590d040685069b034f80da43aca464f230bc0a50062917eca1de516ec6bb618ee0ef6446f823e90ddc8db70385038bc0e523bc005a387798200a117474928b67031b02c7919bc84f84563820f815be2aba76f6bbb1081d81688933c1b251b2c86820342834d81ade0d9e069f0321d7594859102c8011100c302bde0b908caf5db70eded0c740c7e077b2be605bd605de5dc0a1b250d0406aa036a040f90ccc066542df0ee340ee2896f215f06190296871250cf486da0753a1bb41b6e08fb447d236d80de4898a195c903b030f232fd0bc23a6d0da90cae5dba040ec0c3c8cbf45df8c55836a41b251b2c868203428716c0da4327a0c780a4e04ff21aa90d0406c9036801879177e327a09603b3e03150e9c109e0868206a7a34d80da80d07081f21b446d8ced0a195c864d1d7e0ece40ee484b01d3821a081a6c06aa036a0ecf8207cbb4302782353d1a0e06ca1da1218757674649a177e460e0d3c06ca0e25240e44bd440ed146e06ca4d9e3abe9d5e8cae82e4232bd75fc3b125d928ec99764e08fb4376a1bc10db406e0073703a580e9405de43220ce815a5c117563cc856d63cc17215f302deb12e5ad7a80bbcb607422d0abf10c92053c047da16f80dda86f0436d01b801d4c074a2d7f05c84657a23e90dda86f0436d01b800e4c0e56073703a580e9405de55a5a18c418ce066545830191075a819560b90baea195f05c84657a33dc0a6405340988a1b510daa86820683835381aac0d9f1d5f01dc9758609fe077324055753c06dd06f301d3075a208fa4376a1bc10db406e00393039581cdc074a05830177956968c8f0318819550ccaac7945f3016f859bc23f908d8046e0487ad81d147e053c3071077144bd014a80984895e03b82273cdaa418e80c84a15b058fac79822204499d5a84ee852f82938197e903b462b81b293678277e09ccead2178c277e75643a9943ab05c97541076c5d56aeaad14dce8ba08ea853611dd06904348a1a490d04068503430361c1b2c06b4501f08fe5d078caf857d8ea65d4c4172108ba215b447da323d670429b9d31cea090a6c05091d4321b251b2c86cc434101a141a1e0d36069f0359c0d1c0ace45e38261920d625ea0c3a861e481d88211d38ce9e80c3c85e002f0813110d408d0f035a8ace86cb21a141a7c0d6774af0401447f2893c4442a22c74d70c2e207d0d4e03648627027841a080d3a13120dba08fa447da3798116c045c0487a235c208c4c450da886d6434101a140d3a06b203628e95c429a1752130e85f00acd04c445e38ace82b0041185df0455d0c4c0c6703b9212c009e0b6ad098908fb445b1d5d9cfe0656847f232bd1bcc073403a604569171c8b6702da3a0d9d14ba3b834101a740d921958130f08fe4ce6865fc743888fb447d21b741bcc073408ad22e3909180498121f05391d159311890a06d4836a24850e504e878200c23f91c6e871c436d01b740de2073408ad22e390b6c4a4210be04300823073803a43a04847f232bd1cdc8738436d01b741ccc0de603a604569171c85b602da8456c487c12e8206c32b9197c0766077d84a8d2c1e478212ee17520b90b9fc1110a19590ad8856d45f702f582ef4632c2e44177918be1996080288fe4d24290c811f688fa5b5e811b411ae2635457d02318125c04624209020d8083a39e605ff397c82730e78d17fce77a195ea6d342dd2198019ace62a195c8caf42b8816d409ac06655964a337c3a18063a19430e73d0c4207f056592bce86572e6ec739085d1030201814197cc9e2738439ba43caa1e591e2c8b3f30a3047e42420b1e41dec877142ac818611404b37ce84411f9195c9abd56880abf8735c8515028b03df91e8c89fe4c85990088dd86ac01ebe9a8c0d4e0758c84fc23f93a96117e436e81b700dd40dde03a3023ed11f49d5d1cbd2100511fc8caf53472e62108da1b0802360126008c48b8e441b0399d1b6e0e1e1cc4a198019ae2b4b0c991d30148f08fe4657a243d0de286f2436d036dc1ccc073105c72166819dc170a158e057e72f105454d241c208200a23f9719a078207d381ff81ff407a0076b81f84722aaf981c598e460121e86f14379237991bce86da06db81b741b7c06ed038081c381c4c07200723839981b9e0dfb038283a9c0db80e3f047da23e911be08de07c7a1045082408b7041b01078083a07be42840e4c114ec04e60657a30d823a4852d0332ae4e80f5284d643360307c89f43f3d0b6a18394cd5812b43216060a0cb80dae44444b27a0a8a89ce1c962e49c8e9432bd148e866e0336860e47e7c1001195e85220332a16f8111e3919101d0993d081a85390988a1108380e1b52184edae208da08fa5bd706ed9c890c91537246c1047f4100511fcb8de1c740243d0de286f246f32379d0de886da06db81b741b7c06e00376838981c8e0e6606eb81c140db8070003a7023ed11f48545422e040800822a5d902150139823a48caf4d9da26f9131c85220332a797c0cf02e3a3a8286dd06ff81c180e48073403a0845f9139c1e2123a508fe4d82023f9121e86f1437921bd10db40db70370039980e62074e1c678da808e9413906d401ed619f437c85c598e31d1e3e38b40f9904005c5c21298129c094f025403abc0edc0f3603cf017300f2c85a20e01a14d4dffce15d716a04e6714f05a20fb105a270af08fe51018e1610dda8dde436d01b740de20724039a045f970ea243e11fc850e1c3f8243d0de286f246f32379d0de886da06db81b741b7c06e00376838981c8e0e66038281cc40db8070003a7023ed11f4b858022e0e16470b4387045b301719171eb61102a2a797c0b440ec6077b067f47afc75050dba0dff038301c900e68074108bf2e1bc70e08b7e3c6b05c84324819e90bea167a0b443f1e195e8b661bef8d87c4c6aa6d842e3223e914ec066005bf078780dda86da07078385c0e8809d60d44816886dd41f0a0b441fc20b443f7a206810066fba050e02730e14070a2875c707f37ec6fdf0400465722a38151e07c807db81591401e86b246b3a1ad10d040685034301b501b2c0da637cb382047cb22d986fe60401447f2243d0de286f246f321b681b6e06dd0376839980e0a0731036e023ed11f485c6422e0231808229020046f01f316d58b6111948a309cd9dc3e5916cc38114ea0a98d50dba0a7606ff81c180e68074102e322df83c3c32910f990401447f2243d0de286f246f32379d0db40db7036e836f80dda0e66038281cc40db80700047da23e90b8c898e022e0104511bc042a021601f316c2209be652336110a8b1d41531aa1b740a449b620800a2aa4403b2f4847f2117411f686ed46ef21b680dba06f10392045f9121eb7df45b32c49936c2148131ac32b90ba40c3f031001da01dfe064e4368236990d0406860340834fc0d68050e020021398453209874206a10942b3432b96df637b742e902e98187e0620032f01da01faeaeec0327236990d0c06b404e7062b0d5bc10010a1c37af4253025381e3e0f3617769c03827337ad836d372d8200232b96e58379319228de59151c0a8f07db83eb90fb085644d5e01ac90d68861e434101a180da80da60328a1941199c7012659aaa5e10e2a1c78200a32bd5f30377808bf271140dba0dde047da23e9114c08c6046f8237844c484114378a1048116e06da073302e3d171c85be0332a19980b6adb9608008401447f2dcb50db406ed071301c8011f688fa4453011b411be08de0487a1bc91bcc8de746db81b741b7c0dcf06fd81c141cae06dc072701c001c7e0411458301048116e0836020f0dd3d151c054907d723dbd168e9c7a4554aed705a381d880f828fc64657232bd111e1a495b9d214b40cca866602da8993d30728c2e0305032fd39a6187a0b9085455327a309c09c284e244c721340098085f80c1ca2fbc170c2cda6e4223fa11fc875c03e403e785dd40f975b87adc7811f486ed436d01bc40df2370e121f0401447f211b411bc090f4378a37990db406dd037681b7011f684114453022dd378c6a49966c10050b90846d05bf023e94b2286ed436d01c640e4c0e5603a202c18166e8bee1b7ea215c2b1424dd21f8d8420800847e440b0205c089a089f024203bec1dfe080703bca2d1c0a1c04e6427f040044c3a12e8c9ccdb9c7afc187524a29ebe0c30096f43af0cfa07cb01f540800b6d842530253809500eaf03c721e316d688a3654f136c843b301728254686c94365236590d988682068381a141a1e0d27034c834f80d1cbc020f8087616d8b063c193d040046572993d52900c2e0206a32fd09746b324b9c23fa11fc846c029512108d66131182e4213890cf48bef098104004253025380950078c4e25213b936781a7a08fc8cae428a814581f4e87cc47bf233e818fc061d44ff24688364cda38657c23f9195eb68c5b180d82c121e86f1437921bd10db40db70370038981ccc073103a7015150a5a361135dd08fe42e4232bd186c3668424c024bc125c36715b1a017191ccc8e67436d036dc0db20dfe0382039fc1c3c1b0804c7026f9148e84e142fb0198030d41721195e8c3602a2a989d1c4c8660036d037f8e564100511fc85c84657a30d8121e86f14379237991bce86f4436d036dc0dba0dbe037001ba41bec0709071301cb41ccc0dcf06eb81c140e24073103a001c200e00074e04c70d8e40a8a852a02968d84408e4866542e321038085426be466b0465d0c3485d5096b0caf453b0d82466a893060b8d36175b04a6c2120361cb6195e845d1b14275056c3e86dd03370387c523c23f9121e86f1437921b681b6e070e073301cc5b0e423f90930214e3a830caf422e8291d0cc00b672ba10caf43370d825148e8e5f4370071091280caf852b0c978296078780a8ab6090b8d262745b3a635911f8caf8e050d6f823f223f9195c890e02440ce6519ee067c067d014c80a680a6e029c014e40afc33d55af301e081f4e07fe07fd03b5c197e86d446d721a081a1e0d16034b17f7847f2245c123c048d68c333d65a1a8d15c68de35c91aea8d7790ed0d69e0800847e46572d69d086804350242832fd2c1c1b5208008816040b83bfc207c8772436a21b590d04068506a701b15ae04116811f686ed46ef2d6cd0db406dd074b01c91a7fc23f90b909c584e3a21898178c05d445eb817796b6608fb422c8245d52ec1bb50ddc8dde437821b681b6e06dd037003a581d3e073403a534f486572d28069d608fb4376a1bb91bbc86f0436d036dc0dba06e0036c81c101c1e0e17039303a580e520e9f039201cd00e940b071a7a2189869fe09d61aa9a1748174c06200310818880cbc0f7b43f82d5796ae80fd75659022bc451c0400423f21a041a4e040d42432157008d0af360b908caf42da016310c60063202e3215344550866542ef229d84dc0340a033c0195517ce055904df814101eceb27d0f8d09df5a57a353d0b680630068388aa10d3c052103d4212b4262410050b908caf461b0d4a50b68058c4318018c80b8ca2a84332a177916ec0a7613700d0280cf00bd7032aa2f9c137e050402c02ca180aaa041142100d4346a5e8682034e8d4c01edc11bd0f552aca098906b606b781b500adc1311481b8f579a868d4196a34131143e403e5d0f98acae1a8da1a080d020d8719cf245b4c2c41ac8c4dc10010da886d6434101a140d3a06b2034201b14673c8a8e05478b1f82b241001195c84a6025403c7c0f18b44413bd0cae47b703dbc0f7487b9566e86a7065fc32bd147e063168f109df46a72353d0d040d0703408361c0d3cce7a0b908caf55a5819510bbcb40a08838b634392e199608fc88fe42e4232b9114c0459022d01230116c0917152e8177917ae34af1a69214581e3e07c807b723e5d0f98acae1a69a18b0d46cd0fc4efc32b9195eb4af065fa1b510dac8682034281a741a9c0684035301b14697ab4b643130455d569686dd1154219812fcc1e301ede07ba43dcab3740ba8854e39c504004278a277d094c1c6a427c8d12d9cf432b91ffe0c3f0310818881ef68fd756590277d0d5086a943428343c0d820d774e2108fe42e4232bd5f30310d1a462116408b4048c045b0245c54ba2e1b02ef232385696a66e433501980599eb38e195e88fb4376a1bb91bbc86f0436d036dc0dba06e0036c81bd81d3e0724039a01d2837c005455a3ba2db858a0199608028caf42e328aa10cf22c42183388709671c11f9195c86040302832f80ecc0efb030e21b250d98868206878349c0d1c5fde11f686ee46ef236dc0dba06f6039a06f8048fc16f00ab215e211fc8caf4737239bd5bd606da06db81bb41c4c0e6603988895047dc1001151c0a8f03e40b1f80fb0aad81eff1c08197f0efb03b9271d1381040fa1a9c8d4f43410341c0da80d660988a3e5d0f98acae311d0aff1a11239b91cde8738439d21b681b6e06dd037001bb41c4c072d073301cc41bcc0dbf047da897847d4cff50dda86ee46ef2377d0de0a24f436d036dc0dba0dbe037001cc01d2c06f6071781c500e68071d03a50d0280a8ab3c3422cb405847f232bd123c0a46096685c6847f232bd0918091702e328aa119dc2df2457508fe42e4223ed11f484590246022d8122e2a5d02ef22ffc67d686da0717038dc1d1c0558145f86558200a32bd0db206f10398089880822842c02168cf740b8c85c2433c033b94824399d0e688db7036e838bc0e38055815af268258d90fff07f781fe40eca0efa03cc81f381f6c0ff64988a1b510dac8682034281a740d0806c519da339f8200a1721195e8a76067781995518205de55a5a2fb817fe0630066b02b5d5184247e08b40a3f047da1bb50ddc8dde437821b681b6e06dd03700383c0e4c0e56073703a580e14071403a50a2942a2c18c4332c3ddd58f8898744bb813110960175211fc8caf592ca146414ec0917048f028fc0a420a46024689b8011f686ed4377237790de086da06db81b740dc006d906e3837380e080e0f070b81c780e4c0730073703a581d4c06f6071781c840e520e86039201cd00e9409d60332a337c158ecdaa1af69f250d7d0fff19a9a6f800eca0efa03e701e9909ca0afe1754a11f966a88c27030ea1b250d98868206878349c0d1c0486495897f68ed2840187ff82c1c663c0fef03fc81e640f9c0fb603f721e991eee84e5057f017211ffe333942d102cfc1fec87e942c6a18c80bbc8644032aa17008cd43ffc66460ff642e422b780b80332d42c6a18c80bbc919a0322065582e423ffc6592864402ef21f91220e057545eb02f3832b41430419485c9107c2183136a432bd4d0485c6457d033b80cf032c819648c91409cc0400423f2cc3065fc84080204812140ed083ce08008a8e05d381f201f6e07de03f0a1f611e8e8f6f4d4b073890a18060c39a532cd597923b9c1e3e0f9e03e883e9d1f2e8f6e42861a92877d8cb7c3c1410053b4a11d2597422e981dfe0fd747b3a69c9153c6a5a0802b2d0152f0cb650a0a846e0208a1048417a8400423f21134113e07724286213f8200211f94228844d044f8201c1dcc87724284213f820021298129c6cd60f2c07cc03f803bd91554743c2e4410050b908c3602c2016310b1aafc342a6818980c9a0655513fa2f9817ce0bd704df814100b0084e602240754008228420042f22318650c329819548caa80f98caa26522ca8a65043b1a6544079603f803bd81fbc11bb1ebf0cae594f218800c42af3a352c0f1603d521ec80ee22afe528b326259410ca44651a8f6742ac841cc2b2c3e7830820f57422212d582002c9f1094c094e025401db854f01e3a0f588f7f44b78abf8cabc3ad91d6e875a42ac8142012de64a6195cb2764302018141df618670f65326b477321dc10ee28772422209921095a11e2430c0149495f41005186c05804ea80abf80822842008dd8a5143d543ffc0f2c07d803e601fc00f4a8f5f42d32139588bcb1bd5c94315518acac900648a88b602da023ed344c86ed437721b681b6e0726037b038bc0e520e8605839d70992101fc9168e1fa20b440b3f0fd931f218af8c58863ae3236590e81e580fb007cc03f8323287d381ff80f4007e102bf0273811fcb2264246023ed0dda8dde436d01b741d2c071463eb3224457fb15c934a82e3d0a8a8e66429201b681d2cc7a20b40079507cb83eb81fae09ce02bf023f963f6320d4246023ed1bbc86dd038a0c5b42a2c1005455086dd036e0377811f688fa422c811680822902003dca1080085a07c142840c7cc6378c73a195e866005b7097ec63e6269502a2a14918f442bfc7e3422d80b6808fb4376a37790db406dd039801cd045748aa2080288fe58b6823ed11f48459022d01230116c091618af8c58862e82adf4210010b463a88ed743b12168076341721639a0f8f43df2142062fac57263861722195eb19b4296819950ccc31bb42d001ee50a1831bc1f8d115a436e81c600e38056c456b22f382ac4c5f42e4417210fd087c243dd231580a142f1345df03f1d15fe191f08ad2464c171e86dd07332399d0dd8071c039c03a1c0db40db702b6217790c700dfe038203a7c0be2119e04c725e998ae21721195e8c36057f84569171e86dd07332399d0df8071c036d036dc0ad88ad646ff01c440e3c0702039081cf8179c098f052f22b780cc00574425b01348308c2bfc22b486dd038e01ce00ad88ad645e70a6502ef432bd20408a57036e819950e640734457506ed46ef29ae90db406dd057f81cc00e6822ba1154216d18ae43fe91fbc85a00fd5078243bca168077b43f191f9e85a01f8f0fff07fb216883f74469064f410051ffe2deb17cc0c19511bc08df18840c4340a8a852418a283fd9624804115101ae658657ac4a508b208fb4377237791b6e06dd037b01ca40e68312d589a22db80b6806654677b1008200a247d0b8c841c02cd02cb80b18c402195eb08c5833833bc332c32bd5d882f904332a2db97c9c32bd08b208fb4376a1bb90db40db7038881bd8622a0a5e467782b1d846435ed51541afa195e8fff0296819955a700b47048fa16e03f4c1c515d7c86dd022c8377847dc391d0e4886da036e81b640de20dde113108fb8db2a2bfc15f430ed42968bb11619c89ce184681048173e05d103b303bec0b9405cd0951a1ec924a263ae195e8c360332abe4116dc0459047da1bb50ddc8dde46efa1b681b6e06dd06df0383c0dec073e074303a7c0e68071d04eb8247d0b8c88770963016645df80612031c0cde847f21721195e8c36066f819800a5a2ec444e70116411f686ed4377237790db40db7036e837f80e4c0e56037101c080e7c22a844c7816c0091c28300a6ba30980ec20abf056781779107e8bbe02560c2341f2c30a54d048f6782002c285129c1b350f4127aa584e211101f8cb0991f9f0cae465fa4960e05c313c612c860c4c13061e4364a1b290d040d070350849511b5e1137098b12770f590caf583b219800a5a2ec4422c823ed1bbc86dd1754a9ae945508afa02da0bba85dae2eec17ec2139023a4aeed17791a498657a3ffc0ccaaf90422c823ed0ddc8dde46db81b740dec0724183383fd95f3ab9964d748b6e29a90caf461b023e90dda86ee46ef2377d0db40db7036e836f80db20dc706e7037e81bfc070407078385c0e220726072b039fc0e8806f606fb81c281c5e0729074303a7c0e280724039a01c740a8a852417e129ae915f43007181a019955f208b6e022c8247d0878302e0b010caf4330019e44550859c42da0b068200a1721195e866557c822db8081c045904478247d08380877041b826386028059d577e02b5d160c85de458f22f9c0be206360270027594bd41721186c0abf02ef2186860120a5e44bf8141913ac863509f1052a026004e08200a1721195e8c36031d033bc0cca866605b70171916ec059602cc0bfc908b2091f421e010700b008ad7577e1c098200a1045158e0cae57e18bba85dae2eec17eb211685fc00638066f2182809cc2fd9430f27244364c17210baa0c9742950bf6109c8061813718cae87af22d1c3dac1721123eaf2e17e6a1754192e852a05030112042f41721186c05de43250275c096a04f602c0218e00ae4337a116c75c2080285c84657a3ffc1fde07f903b283be80f3207ce07db03fd9168e07e9445b0be8119de066542dc0247d5e6205de45eb819281f0e89d702850bcbc09cc0f77569c0104508400afb528b0fff17cea14b5750c32bd0ccaaf9042dc0b4e048fc3a59443c86da046f01bb447d4100511bc059a569504014657abca811f486ed4377237791bbe86da06db81b741b7c06d906e3837f80e080e0f070b81c440e3c0e560398039d81cfe0e96037b01c281c5e0721039483a181d3e0724039a039e80822866557b403ffc5ece3fda158ebd6e0b908fff05638bd6c168e07e9445b016e05e6205de42b0817042cf41721186c0b6e135d217195e9c091f445b0b8050ac205de48ed0bb142c04100511fc85c8461b024585e5c098e179c8b8050ac208570217017790c3404e0052f28b1d13ac8635066f217a827c475c10b2a2f310ebea18d8163c8cde45730aae88ed018d058f418d84f7c30d8087c16020c2a055a0af10401447f232bd1ffe08de046f81045443c06d9436e2880c0cca86da036e819980dda0e6603a103a7811f6845a02460bc11733432b95e0e0c9e436821b490d040685036a0bb3d1b2c0cbf4673061d8657218f0446a32fe0b8c915a45bb02be977bcaea43e2432b9187e0620193d05c848ed02b5d0bcc05e5392f2ed717750bbb05de287e145a38fae977781e817774bbb409ccbba2168e1e560ffc8b471faf0fa745a38f97976c018e0392e860a030f21b251b2c868203428bb3d1a7c1a3c176ca2d1c38fe1ee638fe1efa177cbb561ff48b470fd50cae5767a1a080d92061d430aa01986572361c0da806d802ea232fd0c28067453d7888907c7c1838c1cc1721195eae77067781779177cbaee08028e26481307148657aba7c11f486ed46ef21b680dba0726072b01c500e6805454296819e40b388b065754a16d02e343ffc1fde07f903b283be80f3207ce07db01ec509c846fe080288fe47ff8237811be0411436ca880c0db42e644376838981ccc0599047da151508b4048c0296817180f628fef03fc81e640f9c0fb607fb21fa51eee8f8742720143018ac061802bf07c9c0c3a8c9e4364a18f88d7c100511fc8fff03248b9645cc885610208a1b650db406ed0733023ed11f4848c02cc817181fec8b470fd304014657ab8050db406ed0713023e90a8a88de033c8b8a8208c1005195e88b61101823ed082286ed46ef223780ac206da036e839580e2811660b3d040142e4232bd1ffe2d2807f781fe40eca0efa03cc81f381f6c04e616af0b5fc5bc4adeb170d8b88d0cc00645032aa19510bcc05de52a082f980a8a867917150104511bc854e1b6c86de5101836dc1b7c0e57072794d582e42b2315be42dee032aa19510bcc2e140bbd0401474721d290db406e0036c81bc0811423f90b908caf47ff8ad2d0caaac10033502f985c0286da0376838b80e4008fb56fd02abc122c05760fc90401436c81c981cac04114583023782cec1005186c08fa446f010450db286da0723858182e42323852402d9a0bbd04015127888b0811439b90e70873a436d01b740dc006ed06f3036fd14a410051ffe07ee56ca8b2315b908bd716e5a3a390e9486da037001b640de00411447da23e90840046e022d03e1d1eee857e52b10fff15a5ab0416954100511fc85c84657a3ffc5b302d9a02ef239b91cde873a436d036dc0dc006ed06fb01c040e8a0dbf047da23e9082288a6022d024580840046e07bba19301f0e8508032a218980cd404b6026b01e99095a051a0278a35391a9e8682068381a040d3cb1f218be2a550ca90fff1490089fd6c7c32bd0cc02d91457f2d8887ff8b63411f688b65a550caf46ef289fd0dba0cef22e105c847ff817540c88254102a2a2cfc0fd2a15b5ad70401447f23ffc091808fb4376a37790de086da036e81b800db20e56074b01c500e94041142a2ab5a85a641fba516a3dde195e8fff046f0b59450aa19960b908caf4677819e444fe865545f3059e82e4232bd08b208fb4376a1bb91bbc86f0436d036dc0dba06e00393039581cdc0e96037101bd80e28074a02a2ab4dd5a70091f569e233580cca8cef033c889fd0caa8be6059b21620583417210cacab4b169485de87ffad3387ff81fb95a64091f421e07e487ff8b4b90a5a11bf0f630caf47ff819950b700b3f0fd30bcf265705c84657ab1b115f42d0b422c823ed0dda86ee46ef21bc10db40db7036e81b800e600e6e074b01bd81d3e0724039a01d2858a0b11a59642cae16500b37c237eb2c2195eaa5d167321980548c864412a0899b90a8a845a0296819e411f686ed4377237790de086da06db81b740dc00dfe070783a581bee0702038501cf81d0c0734115421d28131e288a42db09f1c23409b3259188b6e02732cdb82e4223e9558221b70ddb0762459f8ec683dd22cfc3dcca9c5195e8bd71560ab0444bf22b4b5608019a80c622ccf163f2cc68200a323811bc06554208a2ffc5966b2b2090c852613fd040145638b2b1596604114210011b811bc2afe163c8b280595c2cb2165aa2cfc1d8c29450f75076214a287b9964b88fe87eba2cfc3f843d7d167e3d7a1f2e8b3f0f990401461b016011c8e8725436d036f80db20730039a810453a9c171a1fbc8b3f0fd50400430f281541b2c840d4342812b893441b650db886da036e81bb41c5c0720071f023ed155e091630730caf4332aad190e98aafc436e9020836d0391c2c041001081aac7c094f83dec0f7817521f5c8b3f0fb104004206a257c26241de5167e3bda08fc8cae4243214580f900f9e07b72ab282774a221540c84e658cf2695151ba151508b226ba11f72c38422c823ed0dda86ee46ef21bc10db40db7036e81b800e600e6e074b01bd81d3e0714039201cd00e940545535d2b121195e86601523219104550a24f02db030d82c041721195e866545b70b1085880177a18be110719bd22ba46470893ca6a41721191e065545f38506831884f8847f232bd546e8afa152e8b0590cc02a464322095044cdc8545422d0295c0a5a08fb4376a1bb91bbc86da06db81b741bfc0e0f06fb81c080e14073e11542263c13ae048e02db0a0c0c90ca9c517ae2ac144630b0390f3caa9a0c600c67568d2bf34200a23f9195e8ac70c23a2378443c04114332a1b650db8a20305b701b680dba06ed071701c801d1c0e3e047da2abc569689160335060e43b0c32b9579686200310abe9868b01a740988895f087d21278bfb4100511fc8caf45638af380fe088de110f010450cca86d9436e2880c16dc06da036e81bb41c5c07200747038f811f68aaf15a5a24580cd418390fcd05590593272e835e432bd57869020446f81b740e64073403a617aa86572abf0568c866605b70ae990ba00cbe077d81728254687c443de21b250d948d964366214200d040d0703428343c1a4e0699069f01a38256222b4425d19488200211f9571e8817022682278113e048410eaa1dc91dcc850802580ae5c4bf2ad2e0c4c0630027821de50d52854e0687835dc2c3411f9195cab63428a014580f900f7e47b72142056f42adf43e621080559425f915a5a15640c4c09de46a7a48202b34100511fc8caf464702378082286d9436e288b0440606da036e81bb41c5c07200747038f811f68aaf15a5a24580cd418391f2d04004200aad1d151c0a8f02a483dfd55b888de0208a1b65440606da07d721bb41d1c0564447daad2d1acc88a603130341c1aec161a22a61722082285c6488a06d9957f2b408657aa3fd0cca88b6074b2854047dc100511fc8caf558f210800822aadf436ca1b7144060c8e036d01b7451fea22c0376837d80e020e2e039003a381c7c0b6e047da12d8155e0654448b019a809ac183903dc2ac09095a1e92080288fe4657aabbd191c08de13372104516dc06d9436e2880c445806da036e81bb41c5c07200747038f811f68aaf032a224580cd4183903dc2ab28195ca0c94262230b8b12c1424142c1eda195e845a047da1bb50ddc86da06db8383c1d2c070a04eb819950c6227be55d22ad2047da11680f74aaca558f2ad2047da1168116c2ac7556501ee508009ce254a418698200a1045244411ca08008a8e054781f61195c85644e70a1ac9401e8ce624d30caf4376a37790db406dd039803a580e685eaa080084b004af902b82002655832e004c44206a45b535fc1005195e88fa4376a37790de086da036e81b800db20726072b01cc01d2c073403a5010450cca8b6e02e321709191c2aa8432a218c0583432380ac2167608008cae4657a1298129c094f025403abc0edc0f1f079b010105502078e553c2231811f486ed46ef21b680dba0e96038a019950a8a86660292014240984869d469f21a080d0a06aa036a0365832b613fa204086dd06ff838180e28054542950263c37ee3c5a08fc8509026121a750d040d27035521da82e42177951e48e6e4737a1ce10e748b6e036d036dc0dba06e00376839980e620de606df823ed4bd423ea0ba06b220b9085d515230a3c918be0b6e152a897e432a4a480220e0cde4ad703a791d3e8750436d036dc0dba06f103a201bb84864292211f708fe4657a19804c068cef0677015150e288716436e81b801bbc0736047da12302e34100511fc85c84657a73b04d2a1a3102a2a10454d7408fb447d21168091808b60215011b811bc115a45c7a1b741ccc8e67437e01ce01d0e0746036d036dc1bfc0704038881c08542485d510dea33bc32641721195e85de48aba12d83494866a026b01980131c26be42fa26b28200a23f91ffe0fef03fc81d941df4079903e703ed809cc29cb02a2a38991c4e8714436d036dc0dba06d9037881c101cdc0e96074303778486408fb447d23e1d08b2045a0246022d8118c041147bba1fa5142c0420057f01721195e8fff14e721980349485d505df086f54b9206760d9d81ec50a4a096f520b0caf4332aa65149a41490080288fe47ff8a389114c0459022d01230116c091607bba1fa553028e6e4737a1ce10e7486da06db81b740dc006ed06fb01c040e840e8e038281c480e8a0de606ff836fc11f484115131010800854046e07c3a14200afc05c84657aa6610baa299b4677a1b9947fa193018bea452195ea99346778193117aea516195e86544313018e50cc0066a07ff812d809ac07a644c701468095a26be4278a309c1a9e902d0c3b0caf42bf0a4190cc0293445eb8a55d4bcc8b1c52f410050b908fff14b322f98142c293803f72a5bc529210461b6c86de46db836f81cae0731072782c180b822cda08028fff032aa3a390e9486da037001b640de00411447d2108008dc0f87428429458200a3ffc191e0c8e07c3a142052920411436ca36d90db40db703768375d366c10814a2c32b90d08a01740750400423f26558081a895f0262265c01a7c8486495881a14110e068c112d1a8c02ea2616122da71fe0b9085de462f8a45152401107066f256b81d3c8e9f43a821b681b6e06dd037881d100ddc1020047d28988326410051d1c874a436d01b800db2074403780104511f488de0237064c8200a3ffc437aa27f113c01b7411f4841143a80237819bc87ee430506a6830f4a3d547fc640028042ffc0caa85f9474721b6873b41721195e8665547923a590e9885d5036d01b740e84692a1ffe052d08dd87b18200a32bd0cca8e96474ba1d310db40db7036e81bb40e8a06dc0810086f511f4a1c20c9908fb4376a1bb90de086da06db81b801c1e0726072b039b81d2c06f6038501d2815fc0caf47ff8a2941eeea8b50332a3ffc142c28c74295046f43d8c3ffc1f0ea855048fa21bd45f410702ac4317c0c00195a17dc2b5e1ffe28b6421f01e99095a197009588666c44bc3ffc3f243ffc19be0a57029683e1d0f62850804b78261d0d3a8d3e434101a141b0e06d406cb10a4823f21721195e8fff02760a2290c620c660633819950bbc8b06052b819e40a5a0cef07c3a1ec50caa910d05f301219166c07ee4284825bc08d263ce13de930e13af277d047da1bb50ddc8dde436d036dc0dba06d9074b01bd81d3e0714039a015150a482875428701e813e7c100150da84a604a703c7c1e6c079e0e0187a087ff89f3d50540fef03fc81d941df407ce07db013980afc047e4657a3ffc4f4a28390332a19984da89c1f02e4812194194a85442dc87e48200210051ffe091f4e1b221bc0d040681035081f91087c043c03d32104525620c170210018793080040d43652112909640d07044303518098c133a1ffe0cdf052b814b441948f8743d8a18f80978683e0b908caf461b0135109a4866c344f26ba457d013980800a820454702a3c0f900fb703ef27c086572a041187e065e03b403bfc0ca286d246d321a140d0c068c06cb01ad00c3aa1f8356f280e4fe118790c3d047e465721450145c0f9e13f88247d4550886f07cb215c8087c0cde47a3218980ca286d04368a1b491b4c8682068381a140d0c0d8706a3036580d681879133d05b61f2d27ee477da2aa8657a9f9d16dc0665466f883290b929bf2123e85c6515422dd80ccc1c1f136a2172441949c36434101ad81ade27d703b0815b93ea415c819bc862641b1047e43bc01219185c088715ed0fff03c103e9c0ffc0ff643f089ae915f49b9211fc85c8461b02db8091c27b64d1384d283eaa16d8123ea2a842b2215c80ccc1c975007a1898ff3423f9195e8b6e02470199509a8852d131f0cae46c381b500db012030ba90caf45b7016d80cca852d0f5d0fff07f781fe41df407ce07db02738195e8fff13c1a1b410da4868203428361c1b2c061e430ea9e250b920c17106521f910f4c8cdf021f019950b72247e195e8fff136a242680ccc11670f6306514328218a92e4c2dbc58f410f816de247e08fc8fff045301168116c272907f781fe40eca0efa03cc81f381f6c0ff647bba1fa50a180c560328a1b410da286d243410341c0d0a06810693834bc0d4a06aa035b035bc0d720d87036a0353c1aec06c0036401ab8090ca74102ea213984e9a8a37028d018348fec11f913be9c670275214980c7c053a428021248124c05f002f712a08273032b94e588a67052f828dc197e840047ff816c80b0a8b0f42c122f1c0aa00b7a0d9fa1035336004ea4235049684efa13a90a4c8f860800a6ea538289c210a18270f138d89c05151c054907d7231580ca291a50b0d0cae47ff830fc0c42065907eba19450da28d0706bb01b000b6416160fd48c560328a1b490d0a0d9604e712a387bd81ef01ede9c06080084a6025406dac3cac15f84dea26f1137d0139843aa25c9438f04e6137ba18a906c41ee50c5283620a6a050c07b701dc9155411f9195c8514028b03e5d1edc8c5638e1078207d381ff80f4007e102bf01399155418754bae12690d9308fe448b8148411f6898e4376a1b686ff4692133fc32bd0e68074c08ad85c6900421c68657a98504c6aa627466b065483008655823908fa847f232bd0b8c891e0246016d016dc054552f1018e50cca84b5052b99ce89589fc08200a11b8085804e014bd0caf4376a377920c086da036e819e41d2c6fe2080288fe42e4232bd11f688fa422c81168091808b60208a2e3d22b4846e073321b740db406ec074381d20437a86f1038201c440caaa60d42f8897a40cc0297a11fc8714438b21b740dc00dde039b1ced8200a9a0822fc9d4b036e81ba81bbc265c447da9750081c1d5d08c508fe448b82478d13423f9195e890f48bf2752c0de29193036e819510db40dde03968399811f68b8f466b02c582dd423f94cc286dd1154212300b6808fb437721bc11b6e06e0074301d28e54437781d0e0748047da94b032a410050b908caf436e037781d0e074810dea104511f6865442ea8335d145c10010c3aa03a06cb210350d0a04ba233905c846572195544fe8bd705f381751137e0d874362a1a080d0a06c9036b018790c3a8cbf430c018303d1423f94c5886dd06ef023e9125e049802a2a68fc2e3423f90e28073402a2a24d82e3423f922c82617436e837783a8208fa4497815151c4e871646db81b800e5c073602dd05c68657a1c500e98708a11fc874843a521b740dc0071403781cee82e42980d0ca885d50c7308fe424602e180b6c08fb52f107a4847f286f544fe06dd047da1231154432bd0cca8e9652a30e97847f23a390e90874a436d01b740dc006d9037881cc00e6806f0047da23e9091822622ba10401447da23e944c4228952ec810a8270423f90ddc8dde46db81b740e040734026a212382e341005085811ca0c3a8674498786c9847f223ed09e80654474721b680db206f10d84090f8200a966c47f4100511fc85c84657232bd1ffe063a10f9888d4486c8bb605db8303c0c100609033203b380bac0661066301fe149dc07c5515a888901ff68cbf42d681a004a822542453b0961d147e215b051f03d3d0c18061e4364a1a081b0e05d4432083f7d4b22846d046f0243d0de28de6436d01b740dda06dc0c648411847f223e90dda86da037881c981cac090f458302df82ce423f91ef4a559436e837980e0c073412b88243d4ac608fa437721bc11b6e06e0074301d280ca8863943f2a2d983a0a171a08fc8488029083d3d0c18061e4364a365d0d040686069383578090c852649df08fe4236812601fbe85c6432081f950ba88b660d460fd68200a23f90db80dde074381d2011f688fa432a28a2c122e06394208a7504162c08de0487a1bc50de486da06db839980e6257424a561516080288fe47132389d0e2886da06db81b740db206f10743037780e9008fb447d2195145160411446b8243d08b408b60c7305241287017511b0e86c5434101a141a2c06ad036481a540c3c860c07a7a946c49de3dea4a2a86dd07030135110de12b1112f0dde03a4023ed0ca8845a027a873dc4d3417b017bc0bdf0320818751fbe86c946cba1a080d0c0d27035281aa80d6c0d6f06af093bc1ef484e910ad893c411f486ed436d01c981cac0b0602ce22dd896b423180a1227ee2562405e11fc84f9121d092b50c9a06801138a17b017be061d4364a1a081a4e0d471266a1b741bcc07141269015150a480a5602950243d1ecc8488026e21118837429d8497a24c2446f811b1264437781d0e0748081028a3047dc23f91bcc0732039a0243d123c574211f486ed436d0383c1c2e49c211fc9015451f81b741bcc090f4236023e90dda86f0436d01b801c2e074a0282a13c832a432b91ff6a462123f229d8493605d450e32361d0a18068207bd21b24147c061e430ea3d3d0ce04a1a11fc8fff02f602f780c7a0c76030ea3f7d0d9288df0341023e91ade06c20376a1b680de206f907078385c0a0a89d6451f8243d09200b7e05bd824dd10fe2bde11fca0d442f602f7c0c7a061d47efa1b2511be0682047d2349c1a8e06ed46ef21b680dba06f1038a015150a480a5602950243d1ecc8488026e22218837432b914f60540106a217b017be063d063b018751fbe8cbf46cb2237c0d0a08fa469f01b480dda86ee436d036dc1c1e0e17038101c280a0a89d6521e03d3d0c18050e0e5b819451fac8626022e813e10958130a134c84ac36310b4f02d683f7d45903fee46e68a7b02a008e15218423ed47ba23ea11fc8caf47ff8907916bc0b5f07f328c340d000fee515a83e1941a8863d03f6a237c11f4a1510b39040142e423ffc481e84aa04ab81e690d00100d43d0a3a5d456a0db7078f21c30282423f9195ca38f11ee21a00201a8e9643a621d390db406dd037001bb40db806f4047da23e9114c226211ee88f800fe48f8f476b888900c820cbf42ea2361d0d8a86820342835380d5a06c9034a81879199c066811f201ef93610045a121f050804efa27d8256214ea456a20d4431e87c291cc88fe87ff81d9447600ff6515a83e1d41a8840142e4232b9195e8fff05eb818f418ec07ee465fa237c0ccc08fa4376a1bb90db40db7036c8383c1c2e0726072b039b81d2c070a0282a28390bbc866544eb219d40b38859e4583210b818dc045d284108fe4657a3ffc0c9a0cfe067d819951d2c874c43a721b680dba06e0037681b700de808fb447d289880fdca398432083e1d44c64082195c85d45138a361d0d8aa224034101a1445a232fe1ffe230f11c581d9518ac1a00169e05aa076b81fc946201fb20b908caf47ff818940ff4868007ff28ad41f1ca37945a788b203f8c83510c7a07f1446f823e9255c14160b908caf47ff88c6d0bb80625066381da40ff4a30e1198a8d741f9c8aff106a03ff93a9a87484ea5a1b740b6c0734171f047e447f217b017be061d4364a1a081a4e0d47119f075341ffca2b5031e83e390fe288df047d21bb50db406f1070b814150a480a5602950243d0f688488026e211182434100511fc8e8e43a521b680dc006d9037881bc011f688fa513108c803f8c100511fca0ce4326875351d1c874a436d01b800db206f10378023ed11f4a26203f8a8c790c8222b71f1d05d451512271851f09ee9183a8c341ffe230e03b288c3c1fec85a805ab01fb90fd2a282351b228241a905ad45550fff07f322d3c0b5a07ed51640fee847f232bd1ffe22c542d702d781d8e079807f32198844ce05c647332399d0e6886da06db81b740db20e8606ef01d2011f688fa517203e1911be101503f6a3dd945ca0fee5138a2f5d0dec14310e2c1001080285c8515a83fb9437a865445eb817540ba8a28b06c3a10450a120682021001a740d642299081b069d035681b240d2a061e43340142425621d51130f050e438b08fa4957050687ff88aa445540ff6506a217b017be061d46cb21a141a7c8aae195e86602f531114171d046c0237225f8285220582002261d142c089744c322259104e19b0421d0966828709878563a1148326a2928657a1c500e68074c02a2a45942e34361d0d04069d035901b240c3a8509114c86238fddc1001159c882e09890682068b1136847da898847d48a080ba8a20e46c3a1a080d6446f20ca8845c045b86398200a23f9121e8472422c8375d395210460bd80bde1007856682e421bb50de086da0370039b80e9486ea0b9086d946dfa1b680dc00e8e039d21ba8657217511b0e86c443410341c0d920d9f030ea19c06434343940748d0f02f618b78236220f8200a23f911bc8846441e1046080288fe4657a88b915fe224a0208a235c11bc090f42460245c0b8c8545433c85c28378288f90dc00bff03a50655847f232bd11f688fa422e01164121e892f024c015150b8c866e0b7505c84376a1bc10db406e0073701d280bbc86000cab06d4436b21a080d0a06c9036286ae030ec23f9339a87060b9086d946dfa1b680dc00e8e039d0632c32ac190018fe883a256265c60e9021bd45ff86558200a23f91d2c874c43a721b680dba06e0037681b700de808fb447d2104508da0459121f0cae42ea288211b0e8670381504420af505d443212498c362418f90e342ad82b3423f90db286dc436d01b740dda0de6047da23e9116c046d121f040042b322b3915dc041408930cae4507828980a2221d902ea2361d0d888682068381a741abe06b203648367c0c3a867010e303b5c0f7c8642456721311311c095f0aa320a613f705ec05ef81875233a365a0800847e47ff81134089c089e044f8241c1dee0efa43bf01e00100e048043591f270ca12147195d063d063ba0ca84bb2155846f0411847da4569091845fa22b82e3a0b90873803a4017790caa85e60ca905de436d0e6e85b301548171e8e664733a1b681b6e071e0390920d90a601e090d00203b02ea2361d0d8886c543410341c0d0a0689068b01a401a9c0d5f035901ae80d920d7a036b018790c3aa15e10b5885b1195ca187429b030b8197e860c10b1021d80aa205644577044a8657232bd0ef08c2e065fa19980cd00cce10b10277c0ef2855103b922d980ac8845d047da1bb51bbc86da036e83a580e6805590332a17190b7c3bda42be1db2195c8b4e02d483bd90ef2a162065fa19c019cc164a195c8ccf06670585828688ee85078289811dc1db218ce045d032a223ed0e9486e00de10501429809ff82cf223e91cac86da0ddb04a008eb115c0b8d055a0acd0cae50a2a83510a1c2130401120ca432c2007830f21b250d040d8702ea2143909ac32b9426a20ca432c0801d24961f270328a2efc92dc2d9c66f432b90b922008432c0847d199c0ccf0328a1b450da48da6468381a140d0c06b006bb036580d680585030ea15440bda15920c3c9cb70365236591a0e068503580359c0da4065045ef12069079a1d740fa007d4467d01438421885c9420d0cae506521960400ea03445dfa0d886572143840109c1643410349c41f08cce0328a36990d0c06b4095887f00f97c18791b2c86850369072f032841001419c8766040303b5d19f420d742e4883700c3c86ca46cb2341c0d0a06b006b381b480a1c200843282194517bc0c4f240d0cae428708021199c1f270ca320d450140610089b417511b0e86820364818750a1c832e417a87dd105407e28e0b1c8e8ffda00482002803c4074061d4567215990d928ab60341010351b0e0a9f0ba90cae5055218100c0a061c4364a36590d98868203428343c1a4e0d67034702b39080092b10d582105044bc80d840b28cfa1052a0348293048690140821040fa209602ea2361d0d0406b2036481b340da00566430ea808d0ab2818a195ca08e1007818750acc86ca46cb22f7900ac32b90bda05ec030a01599197e86b4466701a181b4c193a0da886d6434101a140d6406c9036298798657281c80acc86b2435a2803d0d04068606c38369840ba17520800a06b42ae817b4401e203a0c348ace82ea2361d0d0406b2036481b40311c061d502f232b90cb01c1642851ff382871c8e830a017b0197e8c4f0c9d07ec5023a1538409e2b3a0d028684434101a140d92195c0c3d06b246b3a803d0d04068506c381b501b2c758e407605d446c3a1b190d040d0f0359034380acc8400456722a78983c156901c41a05403a1a120acc8615401f05843fb7055a0ba90400467d018792530925b4364a1a080d020d8702ad01751153e4c1e182c05e005df82b393fcc803e195c8cbf4e47219c00a180c5e0c9d0682034281b240dac80260ba886c5434281b58e47c341c0d0a06ce03690193938d87f720d648d67434101a140da80d960988861d88fa1cb882ea272383814361e195c8cbf4e0b21a081b0e1c5b02ea21945235a40ee0da886d6434101a140d9206d00362847a430f432b93fd205d4436221b151a0e068506cf81b58190e7f76182c0bbf0933864e865721ac90d688682034301b501b4c0cbf4338064e88ee864e86670c5e88df87c803fa61fac4286814383c4c2b3930ec159a08fc8cfa0537014e426228789436a21b591b5c9cbb434101a141a1e1f37068b01a400d080696093d913d820022b393f6c84140a770d878567215990aa285ed08d78d5f820022b390acc902e020a01751112e85ed03472497430ec7e140f129f2f4fd2a1a081a4e12b13f4306b2036487058205c72e2195c8d870fc902b391ace86b4434281a181b2c0da6030ea19410ca2867002f61c5b82002492c082805d4444ba1a310d1c868506878359c0d98056642f6861d8200211f9195c84a00f9b86ac00c3c861d4fad07d9d0d04068103560361c0da818884206a23fc3ed485e0090d017510acc861406b3a32fd0a526ce2080091c2421091d88200211f91a2c0690035907d1d112c8897423c21599092a0846024490fa8fa902b390acc85e002f687cf90d040d5f0aa306b246b3a1ad10d040685034301a043110868c03490659044bc11f90d120d16034801ab4112e8478429d2265cc6b410010d020d870206a175108cc05e023b11250056721ac91ace86820342862210d18418e195c9ab70d58019450c3c861d466702efce4741b410da4868203428361c0da80d963ac908fe42e4232bd0b541dd70f7621770188e062507ff21ed119f41efb0487a75050a5806dd039a07c18171c85c645b3077fd08d8046d0f768f8e847f2126016fc08fa43f8a1bb5350806da0d278385c0a0a3e3a080286f146f321b680dba06ed036e023e911f6845c0810010451f1c88de0f0007f18200a17213d501ed542550255812ae079d02ed03c5d22fc86dd06ef01c340e8c08fa447da11743d1888df029501411394e325a0b908caf4f65a77a83a8286dd038301cd022fc9dd9171d0401447f232bd121e9a310378a1bc91bcc86f4436d036dc0dba06e00376839980e0a074e047d223ed171e8b8e422e02d9c08229e514216010a83d5806654296819e0d9dc1721195e8608030484e08200a23f9186c1dfc422e811703cfe9dea0487a1bc50de48de6436d036dc0dba06ed0723839980e6206dc047d279450a5a052a0f460104511bc05c23c3f040043d0a1e351e3c8cfa02860714c0988898744af825d809741956081b0401447f217213c92090f4378a1bc91bcc8de7437a21b681b6e06dd06df01b800dda0e260723839981b9e0705036e01c000e9c08fa42a2a79453cbe84aa04ab0207c111e26fa080285c84657a30d808229b3b4216010a80c1009be44c7214880cca86783c3f040148e923c5c19f410200208a3d5911bc78c63c6011d2478b833e83a8286dd039201cd03c6808fa4376a1b681c1e0e1703a2027583c6a8b7f05bf06a24f19430d8f0fc11b008da0f564f000f5f82e4232bd186c1e170ea0a1b741bfe0706039201cd00e821e214304018243a0a787e186c1e1e0ef185c6847f21721186c0b7f024d070a4131c7052080288fe42e4212a812ac07a1467d0781011f49dff4376a377916cc06da036e81c100e6809be424d05c68236011b41e3c8f2e4d421a4f861b023e92cb4377a11fc88fb4376a1bb91bbc86da06db81b740de20704039303a580e520714039201cd0121e9de6447f224d835f2852c1ecd0c3602a2a778916cc16020b908caf42e322dfc16fc0b0702c6a335c0cca860803049d058200a23f90b908caf461b024380b6808b6047da1bb50ddc8dde46efa1b681b6e06dd06df01b641b8e0dce03820383c1c2e07110393039b81cec0e96037b037dc0e140e2f039483a180e280724039a039e80b8c8b8f4ecc87655176e06080304817580cc20f6642c02768809c289bf442b088f853b014a8123e94d404eb810f80ae00b1e4c908c6f82e4232bd188c06240b1b0caf461b075c1160e859602df01654165c1be00a6a01995123e854542c0219980ae00b1e431a018d83afa87a143c6a33e80a1c72c2080285c8461b010450bbc89d60301075cc14bc897e0a0d04be042f213782fcc10050b90858d42c622f583ace091f420e015c0557432bd19ae0a3f18df061d4657230b80c2a0cbf481d85d484bb05d4847f27504121e86f1437a21b680dc00e6603a702e3d171c9ce6195f04fc0a750b6602aa858c846f05c282e4274ec657c23f91d1c9d3922ff05c84657a19590ca885f20623833b8326410050db80dde047d223ed11ae40c6188c0c470ca908fe43a421d290dba06e0039a01bc0171c849811f50401447f21721195e917e436e81ba81bbc06fe074381d20349608fa447da235c0930046c049701189171c841d07332399d0db40db706ff01c101d2c07020332a269d131e9d0c032a219550bcc18e6195e8644033b01300271410010812040a313308fe45bb02df809340fdf4270815641ecc99a4430c011100d88903515ef064c0ca908fe4380a1c090db40db7037881bb81c4e090f4d1e88fa881388fb847f22458091c08fb45c7a45706ef42d9c162c06654677065482ac9cd5823f232b90ac886b243410349c0d7806d40243232fd08d20640164f1b4b4c0f8564892886d48200233e80c3c86c94365236590d040d07034281a841b0e0d4606b381b48396a8651432822f18397a8a8e0547856482ea22f7894c41b510d0406b20acd1c8e0c3b0cfa0d52061e8200211f9133e84cd421a04c68e4b1c9f88ed85d482e422f9c260426380e080e7f38290db71b6d06390ca90caf4296819d819dc09bf45c724450382471903b647028195c86d40e3ba32fd0da48c2e03429c1585231c388657272390c540651436821a080da80c2e197f0cae4e42032fd0da886d6434101a140da006c50d5c06508657218500ce005d44e358650825804c484af840d86572351c0da80cbf4617814a04dbc32b91b0e06d438a90400423f21134113c277e0ca29b3d13bf0e6e436d0e778286065088d20d87823f232b90a2c13aa08fc8491240318d409890400423f21134089c11da0d04069d20330b8e45c7a2df8c77432b91b0e06d438870400423f21134113c13ba388432fe195c869d469fa1a080d0c06d406d301945388c194209cc130a195e8e9607531c0583141be18d0ca2df8937c47702ea419450ca0862a063b05d483410341c385a8d4f051b0229c27742db866f41b74e12c32b90d9206d00328a19410c4c0670066f2182861bc11f91a4e06aa0cba84868657a1c500e981c000a8b0708038682758282419950a5c151622fe389a195c8d27434b21a081a1e06c90368036b823d6187637fa32ba1b2c187609c289be42fb061a824a8339cd76419c030ec32b91a8e06d4365f06d44928861d82f905de8d9986d483410345844b419e8332c31dc65fc13980afc6fc60a3a65a60a441996366a9b6f37b706c9036801879199c19460e9812c022b5047e4292029d836521b17090d091e0a8b04c2465721a751a7c8d3f434101a140d0c06d406cb036980c3a861e4328a19410ce047760c7832fe11fc8caf448f029182602171a11fc8cae4657a14383724078c4da706e8011f486ed4377237790db40db7036e81bc41c1e0e1703a203a581c3c0714039a0243d13ac04900296069890a8a9bb003cb22df80b8c8b670332a291d19be04c8065fa1b510d0406c90897061e865722c7c3750078e4282a6a250c740cdf23f10cae463f0693d0da08682035501b50330013fa080288fe446306d983600090f4378a37990db406dd037681b7011f69b5108230401447f26e11118c1b660d800243d0de28de6436d01b740dda06dc080788fb847f232bd11f486ed46ef21b680dba06f1074b01c50121e8490029601515147c052003c52199519be1b030d76061e85a7816a80f2c9ad60f2b08a6022d01e310a186d0208b2104608dc6d6208028caf45a78686408228459047da68990dda906045b701b680b7c4d820f1c88de028506d4c3cb428f82a2c231808dc6bf6114c045c0da00795831406cc9367a1946195c855902b221ac91ace8682034281b501b2c0cbf4617061d862b0194509e086d146838d4f8200a10b00854138a0d0a06680357053a878b215f8d9741a086a7414300c500a3713bd1b2a197f106146cb21a141a7c6c62185e4412195c8886024f013651a8e86a443410341c0d120d16036481b540894861e481c832fd0c1821da0a1c130a195c8d27434b21a081a1e06c906d7018792072060a065fa18300f148f27421f04d48200a23e911f688d7201f093635f30519051f06b7c3c5411b408d8079643c72693d18fc11a313ff08fe4657a24bc0a5c08fa4376a37790db406dd074b01cd00cca8b670b8d047e465721830197e86d446d721a081a1e06a2034b012190874051c0999047e4364a1b290d040d07069383518090c843a201d1ad442871abc8657218750a1c1acb0328a1941189e06702c4d12960da90da64343034fc261432b9197c0766077d84a8d0fd48d964d5821a14153c0d67159d0f9730890d964d5221a1418ee4b220bd81752080086d04369236990d04068503431a7a820021b251b2c86cc434101a141a1e068106938359c0d1c69da179e177a195c86c946cb21a080d0a06d40369046b065fc6a2c36a4108844b436590d0a0d67311d12b1112d0559346d0411446b8223849bc69340ca08651431e818a40ba88d87434101ac8c474172108d805054503a2fbc64b41b410da48da6434101a140d0c0d87036a036580d6862ae0d020d27034601ad0081a92b102b32211844b432b9187e062005cb03d9d0c9c8afe036821b490d04068503408349c1b0e068c06cb10588200211f9094c04a803b703c7c0f1887954286031580ca286d04368a1a081a0e0d2706a781219115c13c20a140c7e0ca106d04c318da68883818e48abc2d1cc22423f922fc86dd06ef023e90930092f05c7215150e6c86e00e2d092f0a8b050e050b07be82e4215b5346805e50bbd056448f38d6782e422b5917cc15b611fc86d9436e21b680dba06ed07330379811f69916171f05ea0c2108fb48cd915a8657a1bc50de486da06db838981ccc071202a2a2e390cf2297a11fc8caf436e249bd0dba05be06f301d3022b492c0121f0650436821a080d4a06aa027484fe8657230fc0c4007fe43e3233e80bfc050e0292825bc193c91a332490bfb2377190013f70401447f21721195e8c3602d686480082298c9445b8639d0dda86ee46ef21bc120c086da06db81b740dc00dce0378837f80e080e0f073703a580e140e0e038a01d28121e898e04eb84b4513de854545b70319809d0866542ef219e017ce088f138d09d709ed06ed46ef21bc10db406dd0370039b81d2c073403a518d0820022ff8326a19ab044ba2259087419b0434101a74130e84ba0206a65a11a0c846402930341c1aac27fa0800847e43408349c30a4103608008d16434621a080d0a0681069f18e98c2a11bb820021a041b0e040d4c5c01104238c91a6112d0d16434621a080d0a0d87069f062e0326a190b130f0d16434621a390d04068506878361c0da80d3e036604c44317004c44c2021875130e85e102f705d485270cbf871ba1c710e3a86da036e836f81cdc0e96039a01d24c68411900a4c27ee17fc1596081a8442112d0d27434aa1a080d0a069d0362862e026241830266c1001081a90fa4c6c06818200211f920c604890206a119823a4225d087461760dac4c4623d418760ba885e00acb05ee0c3b192b080106814342234390d040685068781a740d9206d6036301311262205d442f0861e8200232b90ba006040302818710d928d96436621a080d0a0d0f0340834f80d1c040d42622209c44bc181430e412b808721741098905c846dfa64550dc0060005ff81ce82ef42a38151e0bfe057f045b82b2c19c04ff46430195c8620031104fe825a84f682d6823f90db286dc436d01b740dda0de608ad223ed0918243e0db286dc4937a1b680dba0e8e03a604b448ad416d83eac4a5835541001097409760206a1a051a1c8682068781a740d8c18b831d506aa46ab21a081a0e069d0362062e04c3c1a050d088682034281a400d2a4812130e921d035281aa809d227ee121e85be258108e713fd18c6080118c70989040d425d0987847f24569171e86dd07332399d0e1006da06db8275c0de206f609630243d08bc247e0d04043a29db048910ed0425081b047849840d3f85a3016903f44172116ae0b8f45c724b4517fe06000bbd05ad045b88fb84af05d4834084aac206c349d0d2a8682034281a740d0809874200212e4215205d4494f840d85fb9437836305d486572361d0d8a8682034281b240dac1039094311328257040d854f0ace8c2a04c44159c8566430f21780c2ac1a41235c615231420442081b040047ff81050104c05b2161f0bbf0c3d07cc4c470f9783b301d891d8c9136468b21a310d04068506c38359c30a8616208008ace42b326161153c055c2055047e43408349c1b0e06d4024324c4430e8868c4347261010d0a0d0f06b381b30159c8566430ea17800bda17520800847e48d52225d088009270206a1050104c0ace48ea0475854f040d85ff044342220061c492e1098834101a181b0e06b430b111bb4bfa9854844b2225d20ca0441021c90fa8567215990a9c0ab70ba905fc05fb05d482200486820022538129e079642ac818600888056644db2479435943b19226c85592363077903b1046ec7af418607abc34590d1c8682068781b500d984eae0c62337a15bc15d6291e8afa0273010050b9096e542a302a580a9805dd075f83bb80f2407c903ee83efc103c0bae02ec85cd40f0c97b80be5815152dcc6076262291f50d65180f432401f6508fc850d05a302ff809400559098601599090c86b243410d278bf6019551d1c8748436d01b741bfc0e0e04c70143417fc047e461b013a10940149944b70261d0d3a8d3e434101a141a4e068c02432221c44b4361d0d8a86c6434101a141a1e0d16034a8343884c417e8195e8c36028685eec0c028e77439e239e90db406dd06df03a580e68074902e3219510c620c670332a3ebd0b7c05a403eca37581c2e04710507225b8130e86a0468781ad48de430d81c4c8714438b21b680dba06e0039801cf00e9007360b73017192f7406554300a2bfc3eb419180c90170a195e84c80bd4219180c90146302a2a38990e2c86da037001cc01d2c07360332a2db8ae8423f92f0885b6024702db8170c1790061b015151c4c8e27438a21b681b6e06dd072b01c080e7c0748059b018400ca8934a44f304d684e785e140caa8e8e436d037581bf40e17072b025fc166c4d1e0bf45cfe195e9762474723a3d0e9086da06db81b741bac0dfa070b83a580e140e9f038a01cd00a8a85c644e781eb512fe050d025002839118c047142df01995088816fa444b222980d1891ab08e90654432aa18c40bf40caf428685cfc0a8a8e264713a1c510e2c86da06db81b740dc00dd6070b83a580dec07360332a17190b7c047109a521280141c89e704b70247d130e886f069f2469844bc11f9139e07ad488681219088c0a4f0832a186022d6345a08fc8caf461b0116811f686ed4377237791bbe86f0436d036dc0dba0dbe0370037e81bfc0e17074b01b980dec0702038501cf81d3e0714073d01d280a8a96f644e781eb5131e097f0b7d019950c8c0654432aa1411141c85fa0300a2798118c08df088682bfc0fb28486495881840088c0a4f02de01355092c886f0b070d2f831882db819bc84d109f10caf461b05bb10c8c0665431882db819bc891f42b90612861b019552dcc091f443f22bfc300c16d83eb423f90b908caf461b0573c2d2885b6024702db80b68048c05c305a702bbe13aa436e837fc1c0c0e0e038a01c901cfc074c03aa015150c200665433d25a9c2d7c88fb4376a1bc10db406e0073701d280bbc919a0cab05c8461b013a10c3204dd02c0217791cdc8e6f439ca1b681b6e0dbe07470375c0e180e57072781955141c8b0602b402cd8238c10050b9089cf04c7855f009aa85de44b381ce9082286e01b7f040142e4212a812ae135f4997a23982a9c1c26080285c84b3e212940954095604ab81d601dbc0791079301e701e7e05da09afa2398293c86dd070701c500a8a955b061b05264274410050b908caf4b2c23a391d1e87484ad381b681b6e06dd036c837381bfc0704073703a580dec070a070701c500e68041142ef215150b8c845e048fa20dc09f086310332a19e0111e4f9e0b0086dd0e49040142e4232bd2bae863106338577c0caa85fa0afca1b741bdc0724039a01d300b8c866542df058300bbc8e6e4737a1ce90db40db7037001bb41bae070c038d036fc158c04114209011782bf6891f447d82bfc0ad2086f02388283912dc0f2707cb1628834f2341c6a34588d27821e16130e8cbf48fa869d8657258602c248604030281d981df60f0f47ef2187124a24f2e0ed00eff03c421fc1279684a029dd077803b08568078744944693c11290d04345a080285c845ff82f9c2bf60411436ca36d90db40db703768375c0e18050445072279c11f611c6186c045e29a7040142e4232bd0db806ec0386839380e580738080a81045160c05de422f02ffc17ce0be60507211c5166c85be0332a3a590db406f5072394d482e4232bd0c8c0c8f0332a17790e9886dd0e711157432a21b740c8c0648039901cd00b84171a0b9085d505d7831982b8e0654432304e0cadf410051d1c8e8f436d036dc0db2070a0208a1178a0fc10050b908caf432b2441c179e15ae0208a117809f08709470b21b680dba0e9603a8127c8657a1b650db886da036e83a780e9849f208028e8e4747a1b681b6e06d9037b15358200a1721195e95324aad853350dba0dee06ff838180e280734073f01d300ea8054544e78263c2abc156d4abe017192a680411436ca36d90db40db707470375c0e180654432aa18c417ce13950ccb0401447f232bd186c05b6024702db8170c066543080466809aa865544b3842987474100511fc85c8461b017792a7c873a42db0123816dc06e00308036fc09aa896708230646064784e0ca9f410050b9084a902550255c293c86dd038a01515139e0f174aa523a390db40e17099921920282432bd0e9815404323019200cca9332431881b680e1227ba0caa85fa2377040142e4253350bbc86dd039d237b80dc00dbf0208a117810ee247e080285c84657a30d8295614cd436e81ba01bdc0dff0383038380e280724039a01d300ea8098e02a2a13a129d805de4737239bd0e7486da06db81b800dc20709074701c301b7e04114209011782a08091f421e020dc09f086310332a19180caa85fa29f508fe424702e182706883f4323019e90ca884dd04f305048200a32bd123e85c64a4ca20dc12dc04f843188319c0cca85be27830682068b08978200a323c12f614d1474721d250db40dbe036c837581c2e0726072b01c7408228a0e422f011c529ae14d445ff8ad782da02e18160c2cda186c091f421e058082e4219550be2088f27c9040142e4232bd186c06dc06e301bb00e1a0e4e039601ce00e9011574208a17790c620c67022f0323c160c065545f382ffc0a088a0e44f3011c5107e8b36421e016f80b00866549438e478200a17210954095604ab817680f2885b605ff046ec1e2e9499436e81bb00e1a0a07428221920238c32bd186c06e8038301cd00e82088f02e3227190cf0186a080288fe42e425215095409570990a4d7d163e08e6266f040142e4250d10a8c054a054b02a5c1d7e0eee03c901f240fba0fbf05d701764139c1436057f14728981115a8a3401f590b6c115a45c7a1b741cce874806db8510c982c51850e9086dd038a01515139e11bd0f5b0caf45ff050e90db40dd606fd0385c1d2c14430332a19180caa944a456b21c710dba0714039a01515171c89cf02df025fc9a3c30d80c0291bb039e21eb50dba09cf22e10c36031882db80cac915a436e81c700e780ad60c030e2602a2a273ca1ac2fe82ea44b88980446ec3d6c100511fc8caf49c9a19800c8c13a742db012380b68048c0a0f231980ca8932a4747a1b681b6e06d9038501045096813e2080285c84657a30d8275486dd0374037fc1c0c0706070701c500e680e7e02a2a2e390c2009c702df019e0111e13e349fca23ed0dda86ee437821b681b6e06e0036c8385c0dc40e2f03a50104526a01952080285c849f3a273c131e04d544b3810450db28db6436d036dc1d1c0dd703860195508e20be7141d0c3604c7013a112f6271a080285c842ef239b91cde873a436d036dc0dc006ed07470375c0e180dbf047d819550822847102fd01048141c896e078723e589e0c100108fc868103440349c081a8486446382af8088a109a0800847e43bc01d841e4e07d507e3a3f190940050d02d08261d0d3a8d3f434101a180d020d27034901035090c88c711df13110c3d05c8439c04d642ef4172122b48b8f436e839990dd8070d039c01d20202a06da032a219551d4c0c6602ef22f9c23348a0e42df04718657a4dd82706115a45c7a4da10dba0e664733a31980e9006da06db8441c1d2c0e9f24f905c84657a2db80cca8e9643a621b680dba0709074701ce00bbc8c66268d08fe42e4232bd0baa0c8f09b4216d8091c0b6e02da012300cca9359436e874c8657a4569171e86dd07332455d0db40631074b06658783a116811f6932f485386ee836d0e2e8200a17210db80dc6038681c600e9011574208a195517ce0bff02822155813cc20fe0dd8070d0238850582388a0e8200a23f90b908caf45b70123009f084b405e781045194e86dc432301b740e981996266486da038483998204e4cbe1bac0e1702388a078200a17210952095709ed0bce107f08fe42e421c241ccc0e8e05c7a195909180bcf09f10401447f21721095204aa04ab83cb90c900504470ba1c350db406dd038484569091813da195c8cf7213706820db10654428109ef82ac811940acc91d411df06860d250ab6081b06780b850c36039081cf8963c1b7438e416f8332c23f90b5a12ee096ca30d80dda8dde46efa1bc120c086da036e836f80dc00e9608ad239e80e944b8e186c06f1437a21b680dc00e66073b83a380e9c0b8e45c7a1804968c23f90b580ad6471ba1c750db40dbe03788377c11f688fa422d12bf82b70578857d81564259818760adc15e6195e8656432aa335819dc19960d928682035b035bc85541b4832841844573c10051b6c070a0208a20dc106c13da16dc199608d8243e0800847e4364a1b290d040d0703508351c1b1c09b742f2210d8182e131608fc893f024f04868376a1b6870bc418047d41001195c8d4706c38175121340c0e090889b78657218100c0a30de0adc15f2096213120d0a34fa080088ef423c2487094a416d0487c461830f421bc44bc1a080d3a261e24261036171e91150ccb0b8e45bf090f847f232bd14ac0a570487a19950de886e00e9d06da1d2d060c197f0421081b0709438521b681b6e06f1074b0389c20d4481e19bc199608f08489112f04004888040d820022a3c0a900618022201875206015ea13ac14160db286dc436d01b741ccc074c20b511f5197f0d3e09890cae465fa321d0daa8d071b3f102f1a2d0b1e491021ca1205841aa1a1e1b32238e1b32159c91850c3d08bf121f0cae461784269224432fe1a8e0d87084d09b7834106c98200210580828047848d4089782f1017800ca291ad0c3d0400423f232b923b091c245672249c086a06b246b32359d0d688682068381a140d0c06ac034501a300d5c0d96034903698112e861d430f211e10ca0848903380209810ec8997029d2145413f404d80a530db646db8dd788ad22c790dba1caa0d041a7608cc08ce190f040042ae810900ba888ef46c3a1a083484115808aa317a0844136a121e854548ae86f1856f0ae78487a10451bcc86dd0db90d071acd100d0a8b05510ac911e41a8f11e011df0cbf463b0674824a053a8206a231c243417b0328432b923e80c3742f6018500ca08cbf436821a0836a432b90d928d96434101a140da806d2065fa31d8328419410ce032fe0ca28bbf0ba9068506cb11e283410d47834101b240c300afb0c3b047e449f012742434333865fc313865fc1a14362c17210bd2472a09400afe0477a2b390d2486860d6907e1076b81ff80f400fa707fd01e08237e1ed617ac337a0d9888964687868e820021a101a7c10a9081b0afe08d52469c56742bf88ddc2bf817fc46ee0ab2159a21061090084c234590d1c868206878361c0da806cc2207068c48c2056682ea21a086c3c46003694313c328c1a14348c128015fc225a234c1a461ace86850d1911a10da306820da106d0434106aa86838d768657a30d8889c307c66f41a141a7c261e0dba377a0b9085f202f8867a8810023ed13ae09ee08c50caf4378a1bd10db406e00713039980e9c054545c7a2e390b6a45960c3a856646cb21a146b3c13110c3c8d3e43428d968816090f847f232bd1bcc0714039a01d3022b4890f45c7224d816fe054543370665820c84d2838a054582b32261d0d6a8d0f0d41068203508351c098a26de0a5a19960cf215160cf2199611fc8caf45bf824d80cca8545474b21b6871341b7439a42dfc332c1cd00e98100d171f05c8439c01d200bbc865442f906568340010050b908b8f47332399d0e6886da06db81b741cdc072903a4019590ca885f202ef215280a982c5e0b002e3e0800847e4206a1219108c049e112d051d0cd30400423f210d0086a1126195c9039084d861e885407218657232fd0da8868206c7860d8344a1a290d040d07036a01b28207242c20d8a86850dad08fe4657a1bc40df20e9621fd0521045b016d0123e85c6485406f6874b21b68733419a8308c3a3d1b6e1ca6195c86814885109086572349d2106868203020181480d417210bca05e80cad052809b51039214908fe4657a16d80b6a090f4332a11b40a5c24de0800900508fd047e4657234591a2e868c434721a081a0e0685068781a041a4e06a106a381ad81ade06c206c381b501a5c0d46036001b201a7c06cc081c842b421608ba6032e83bfc172c0659085c81219127e040047ff842f0081a84380865a2cfc16f6056e206f10bd4864214d0830c10011ffe05b10306a1229082a100e485f01875135e261a14dc13120c30187208820618055b10aa8527822180c30061c430ea26dd14dc04c5426484c4830c109f8292814284fdc1001081207682149056e0af504b8130f0db71ccf0db70e1506da036c841186572427d0c0a109a481d8cbf8657218710c3a8604033e0cbf86572181483a4100108fc90860206a1104112c9065049f8486865721a050d088d0e434101a141a1e06c9036b01b1883cc11f920c61065090d0cae4693a1a550d2c868203428343c0d9206c506d7040e4197e867c081d818750c2c17521ace868503460365820d8418608fc8f9f090d053902220896847f21288128e243e08fc9049195d049e04430896849f810e044bc186030ec1bb51bbc86da036e83a580e68100d171d06320bbd0400423f232b92090040d422082259093c093f029c818790c3a8c07030b017510cbc121a0800847e421a010d40ecc07680225217510a7206160c3b047e46572121065fc19f0182c187a19ee0c2f0c3b061802220af6868386b8847d223ed11bc045c082306c943410d6f854f8ace868386ca836d06f182ea210350d8c8d0f1a1d048c171f06da036e81b641bbc0411446f08fa8200a1b701bbc0411423708fa836d06d98364861c8287017f8262428dc0a1014ea080286dc06ef023e911f6846e045b8411827284cc88008caf8200a1b700e100e160208a275c116e13da081a8486434221a1434ac19f819fe1996

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19637 23732 == pos 4 ||| neg 8 ||| neg 20 ||| neg 32 ||| neg 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 4 ||| neg 8 ||| neg 20 ||| neg 32 ||| neg 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19637 23732 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [23, 17, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [23, 18, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 54, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 3 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 23 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 4 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 39 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 61 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 4 ||| neg 8 ||| neg 20 ||| neg 32 ||| neg 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103)) (b4 : f 4 = false) (b8 : f 8 = true) (b20 : f 20 = true) (b32 : f 32 = true) (b36 : f 36 = true) (b38 : f 38 = false) (b39 : f 39 = true) (b45 : f 45 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b72 : f 72 = false) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [8, 17, 41, 65, 73, 76, 79, 90, 99, 113, 144, 168, 193, 206] := by
    by_contra hno
    have : (pos 4 ||| neg 8 ||| neg 20 ||| neg 32 ||| neg 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b4 : CertH5.Sinz.extAssign p w 4 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, true, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b4 b8 b20 b32 b36 b38 b39 b45 b49 b56 b72 b84 b96 b103
