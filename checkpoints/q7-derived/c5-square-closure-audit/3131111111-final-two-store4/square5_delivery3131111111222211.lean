import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235)))) (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539))))) (.fork (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9329238147))) (.fork (leaf 9866109059) (.fork (leaf 10939883651) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427)))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))) (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109412615250051)))) (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 40134926082057) (leaf 79790579942186610048679940))))) (.fork (.fork (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 1155085) (leaf 42334217805837)))))) (.fork (.fork (.fork (.fork (leaf 80999653353768227677749252) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 119691183188135269272494218)))) (.fork (.fork (leaf 1171471) (.fork (leaf 25840603750407) (leaf 43432789794823))) (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526))))) (.fork (.fork (.fork (leaf 81605370651179753903570950) (leaf 81605370723245044590043146)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687)))) (.fork (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (leaf 96217938911367) (.fork (leaf 113811198828687) (leaf 120295719893919480815894662)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 120295719893927177397289094) (leaf 114908697059469)) (.fork (leaf 114910844559503) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)))) (.fork (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))))) (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 1220629))) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 46732801155093)))))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 99516071190661) (leaf 99516339626117)))) (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))))) (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 30238650327047) (.fork (leaf 84023517546408279781031942) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 122712686017380005652349062))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1253401) (leaf 48929945346069)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))) (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 101715094462613) (.fork (leaf 119309428007063) (leaf 123317222723171364021371016))))) (.fork (.fork (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 3959676955))) (.fork (leaf 6107160603) (.fork (leaf 3959644179) (leaf 6107127827)))))) (.fork (.fork (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 10537361555) (.fork (leaf 12550643867) (leaf 10671579283))) (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 12550627475))))) (.fork (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429))) (.fork (leaf 51129237069845) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103914386186389) (leaf 121506572230805)) (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843)))) (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))))) (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887)))) (.fork (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))) (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342732825)))))) (.fork (.fork (.fork (.fork (leaf 106113677910161) (leaf 123708011454623)) (.fork (leaf 106113677893777) (.fork (leaf 123708011454621) (leaf 106113677861009)))) (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))))) (.fork (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 29140078370853) (.fork (leaf 55528357437477) (leaf 55528894308389))) (.fork (leaf 55528894341157) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (leaf 125906229502117)) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 1368103))))) (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628003266567))) (.fork (leaf 56628540137479) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)))))) (.fork (.fork (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))) (.fork (.fork (leaf 127005875364007) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 89462576903014139050622984))))) (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 128104447402149) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))) (.fork (.fork (leaf 33538124898341) (leaf 24741897609229)) (.fork (leaf 59926403964965) (.fork (leaf 33538124849165) (leaf 59927477723173))))) (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)))) (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 130303739125901) (leaf 130303739076749))) (.fork (leaf 130304812884109) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))))) (.fork (.fork (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 34637770743847)))) (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 91277957943849737030778894))))) (.fork (.fork (.fork (leaf 96218744414351) (leaf 131403384971431)) (.fork (leaf 105015105904783) (.fork (leaf 131403384971407) (leaf 105015105872015)))) (.fork (.fork (leaf 131403384938639) (.fork (leaf 131404458745999) (leaf 129966536164050399005032590))) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 35737416622121) (.fork (leaf 35737416605737) (leaf 106114751783057)))) (.fork (.fork (leaf 132504104607919) (leaf 106114751766673)) (.fork (leaf 132504104607917) (.fork (leaf 106114751733905) (leaf 132504104607913))))) (.fork (.fork (.fork (leaf 132504104607889) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (.fork (leaf 29140480991253) (leaf 64324987297813))) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 103915996995733)) (.fork (leaf 134702322573461) (.fork (leaf 134702859460773) (leaf 131779851142528144019587220)))) (.fork (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212))) (.fork (leaf 131781917195878797998850196) (.fork (leaf 131781917195880447467618452) (leaf 1499191))))) (.fork (.fork (.fork (leaf 65424633258007) (leaf 65424633159703)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 105015642841239))) (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 132386453901670706190794902) (leaf 1515577)))) (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 66524816023605))))) (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529)))) (.fork (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703145))) (.fork (leaf 106115288703129) (.fork (leaf 106115288604825) (leaf 136902151184553)))))) (.fork (.fork (.fork (.fork (leaf 136902151184537) (leaf 132990990575935767857922200)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260044443))))) (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691372719))))) (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999)))))) (.fork (.fork (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153)))) (.fork (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969))) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))))) (.fork (.fork (.fork (leaf 12953575601) (leaf 12953575585)) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217)))) (.fork (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808731320451))))) (.fork (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 125907571875973) (leaf 136617030286625992909299906)))) (.fork (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807))) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967)))))) (.fork (.fork (.fork (.fork (leaf 56629748359175) (leaf 98531217821735768159698950)) (.fork (leaf 118211393167559) (.fork (leaf 127008023060679) (leaf 127008023109831)))) (.fork (.fork (leaf 118211393151111) (.fork (leaf 137221566956385805480247430) (leaf 1646665))) (.fork (leaf 40136939708425) (.fork (leaf 57729259986953) (leaf 57729796874309))))) (.fork (.fork (.fork (leaf 48933166948361) (leaf 57729259970569)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 42336231399437)))) (.fork (.fork (leaf 59928820162629) (leaf 44535388872717)) (.fork (leaf 51132727140365) (.fork (leaf 59928551661581) (leaf 100344827939109294114947140))))) (.fork (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)))) (.fork (.fork (leaf 1695823) (.fork (leaf 61028197556295) (leaf 100949364644900102929465414))) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))))) (.fork (.fork (.fork (.fork (leaf 100949364644900102929432590) (leaf 131406606491847)) (.fork (leaf 122609439662223) (.fork (leaf 131405532684431) (leaf 131406606491791)))) (.fork (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))) (.fork (leaf 139639713815582235803861134) (.fork (leaf 1712209) (leaf 44535523156041))))) (.fork (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (.fork (leaf 132506252353737) (leaf 123709085524113)))) (.fork (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 102158438020456222074355730))) (.fork (leaf 140848787191137255437123730) (.fork (leaf 64327672045589) (leaf 102762974726248130400632900))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 1761367) (leaf 65426780905495)))) (.fork (.fork (leaf 103366625961301253300994070) (leaf 122610110881991)) (.fork (leaf 135804653084887) (.fork (leaf 135804250415303) (leaf 119311441649815))))) (.fork (.fork (.fork (leaf 122609976533143) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860602721072089448598)))) (.fork (.fork (leaf 142057860602720521998090390) (.fork (leaf 1777753) (leaf 48934106505241))) (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 48933972287513)))))) (.fork (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526426767385)) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721)))) (.fork (.fork (leaf 119311441666201) (leaf 123709622395033)) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803))))) (.fork (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))) (.fork (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 51132995575837))) (.fork (leaf 68725718491165) (.fork (leaf 139103322218653) (leaf 143871470702081848601379020))))))) (.fork (.fork (.fork (.fork (.fork (leaf 143871470688569400049107100) (leaf 1826911)) (.fork (leaf 105785658228184424664186958) (.fork (leaf 105785658228184424664186910) (leaf 123710025162959)))) (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815))))) (.fork (.fork (.fork (leaf 140202699579599) (leaf 122609976598687)) (.fork (leaf 140202699579551) (.fork (leaf 144476007398866557538517150) (leaf 123710025212121)))) (.fork (.fork (leaf 123710025212113) (.fork (leaf 123709890961617) (leaf 141302345441489))) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)))))) (.fork (.fork (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339))) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067))))) (.fork (.fork (.fork (leaf 6913024035) (leaf 7718396003)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))) (.fork (leaf 16309330147) (.fork (leaf 15772475619) (leaf 16309346531)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16309379299) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520101))))) (.fork (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192165)))))) (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 65427989127267)) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))))) (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 1908841))) (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 108807456308923179341512744)))) (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 132506789404841) (.fork (leaf 128108608430249) (leaf 136905372803301))))) (.fork (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136905372803241)))) (.fork (.fork (leaf 132506789159081) (.fork (leaf 147498100659037338362216648) (leaf 147498100627510491568734376))) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))))) (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))) (.fork (.fork (leaf 1941613) (.fork (leaf 68726792429645) (leaf 59930162339885))) (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630956) (leaf 139104396091621))))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148706731317236538923385004) (leaf 148707174039094307952623788)))) (.fork (.fork (leaf 1957999) (.fork (leaf 69826438291535) (leaf 69826438291503))) (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 110621361578709332567834702))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110621361578709332567834670) (leaf 140203907735783)) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759)))) (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 149311710749391465442230478) (.fork (leaf 149311710749391465442230446) (leaf 149311194236051052899713198))))) (.fork (.fork (.fork (leaf 149311710744885116767158446) (leaf 132507192107241)) (.fork (leaf 141303419363561) (.fork (leaf 132507192074449) (leaf 132507057856721)))) (.fork (.fork (leaf 141303419347153) (.fork (leaf 141303419314385) (leaf 132506789224625))) (.fork (leaf 149916247450678124873580720) (.fork (leaf 149915694034844014924660912) (leaf 149916247450678124873384112)))))) (.fork (.fork (.fork (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 2007157))))) (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981)))) (.fork (.fork (leaf 66528305913909) (.fork (leaf 68727329300533) (leaf 64328208916533))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028021) (leaf 139104664461493))))))) (.fork (.fork (.fork (.fork (.fork (leaf 151125025727869210456785108) (leaf 151124878140404171691163828)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 113039213249465437307715638))))) (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 140204310192311))) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988790) (leaf 2039929)))))) (.fork (.fork (.fork (.fork (leaf 70926621139033) (leaf 66528306077785)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)))) (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775456473))) (.fork (leaf 136905641238745) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064))))) (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615731) (.fork (leaf 8523833435) (leaf 8523833403))) (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8255266907) (leaf 8255266875)) (.fork (leaf 8255135803) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))) (.fork (.fork (leaf 16980599027) (leaf 16980599019)) (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816731))))) (.fork (.fork (.fork (leaf 16846315739) (leaf 16846315707)) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (.fork (leaf 70926889607261) (leaf 68727732084845))) (.fork (leaf 68727732019293) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)))))) (.fork (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149)))) (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 70927023825015) (.fork (leaf 70927023825007) (leaf 115457138711701987074490430))))) (.fork (.fork (.fork (leaf 140204578889967) (leaf 140204578824415)) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 2105473) (.fork (leaf 70927023808577) (leaf 70926889590849))) (.fork (leaf 141304358904001) (.fork (leaf 141304358772929) (leaf 141304224686273))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224555201) (leaf 141303956119745)) (.fork (leaf 141303419248833) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4210951) (leaf 4227337)))) (.fork (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959))) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353)))))) (.fork (.fork (.fork (.fork (leaf 4260121) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4227357))) (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4210975))))) (.fork (.fork (.fork (leaf 4260127) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4358437) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137))) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4358445) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995))))) (.fork (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4358453) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4227393))) (.fork (leaf 4292929) (.fork (leaf 4211015) (leaf 4260167)))))) (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4260175))))) (.fork (.fork (.fork (leaf 4211027) (leaf 4276563)) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4276565) (.fork (leaf 4342101) (leaf 4211031))) (.fork (leaf 4211039) (.fork (leaf 4211043) (leaf 4243811))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813)))) (.fork (.fork (leaf 4276581) (leaf 4211047)) (.fork (leaf 4260199) (.fork (leaf 4227433) (leaf 4309353))))) (.fork (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4211055) (.fork (leaf 4211063) (leaf 4260215)))) (.fork (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))))) (.fork (.fork (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4292989) (.fork (leaf 4260223) (leaf 4432411))) (.fork (leaf 4465183) (.fork (leaf 4497955) (leaf 4530727))))) (.fork (.fork (.fork (leaf 4563499) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4440461) (leaf 4407695)))) (.fork (.fork (leaf 4456847) (.fork (leaf 4424081) (leaf 4456849))) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407703) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4489631) (.fork (leaf 4522399) (leaf 4407719))) (.fork (leaf 4456871) (.fork (leaf 4555175) (leaf 4424105)))))) (.fork (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))) (.fork (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))) (.fork (leaf 4440493) (.fork (leaf 4506029) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4456879) (leaf 4407731)) (.fork (leaf 4440499) (.fork (leaf 4473267) (leaf 4522419)))) (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4522423) (leaf 4555191))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473273) (leaf 4424125)) (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133))))) (.fork (.fork (.fork (leaf 4440517) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4506055)))) (.fork (.fork (leaf 4538823) (.fork (leaf 4424137) (leaf 4456905))) (.fork (leaf 4473289) (.fork (leaf 4538825) (leaf 4407755)))))) (.fork (.fork (.fork (.fork (leaf 4440523) (leaf 4489675)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4506063)))) (.fork (.fork (leaf 4407763) (.fork (leaf 4440531) (leaf 4473299))) (.fork (leaf 4522451) (.fork (leaf 4407767) (leaf 4456919))))) (.fork (.fork (.fork (leaf 4473303) (leaf 4538839)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775)))) (.fork (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4424169) (leaf 4473321)))) (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424177))))) (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4555249) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4456951))) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))))) (.fork (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4522493))))) (.fork (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335435) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340)))) (.fork (.fork (leaf 11677319179) (leaf 12080021515)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))))) (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (.fork (leaf 13825064971) (leaf 13825564750))) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 15033171979)))))) (.fork (.fork (.fork (.fork (leaf 15033524320) (leaf 876555)) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259)))) (.fork (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091))) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))))) (.fork (.fork (.fork (leaf 9663832080) (leaf 9866182672)) (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496)))) (.fork (.fork (leaf 92368640737296) (.fork (leaf 94567664025616) (leaf 95667175669776))) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550537232) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 113259361976336)))) (.fork (.fork (leaf 9664421904) (leaf 14698020880)) (.fork (leaf 123154966773776) (.fork (leaf 9664552976) (leaf 15771762704))))) (.fork (.fork (.fork (leaf 131951059927056) (leaf 9664618512)) (.fork (leaf 16308633616) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416)))))) (.fork (.fork (.fork (.fork (leaf 11543085075) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 483347) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))))) (.fork (.fork (.fork (leaf 13422977096) (leaf 13825064979)) (.fork (leaf 13825630286) (.fork (leaf 745491) (leaf 1794067)))) (.fork (.fork (leaf 1204315) (.fork (leaf 15033171987) (leaf 15033589856))) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925267) (leaf 16107044883)) (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))))) (.fork (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680)))) (.fork (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (leaf 109961363914776) (.fork (leaf 113259898847256) (leaf 10201292824)))))) (.fork (.fork (.fork (.fork (leaf 14698086424) (leaf 123155503644696)) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976)))) (.fork (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11274616867))) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948))))) (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))) (.fork (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1335363))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 745507)))) (.fork (.fork (leaf 1794083) (leaf 1335387)) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))))) (.fork (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 16107044899) (leaf 16107462768)))) (.fork (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 1990819) (.fork (leaf 94569274638376) (leaf 95668786282536)))))) (.fork (.fork (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056)))) (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 113260972589096) (.fork (leaf 11275034664) (leaf 14698217512))))) (.fork (.fork (.fork (leaf 123156577386536) (leaf 11275165736)) (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272)))) (.fork (.fork (leaf 16308830248) (.fork (leaf 95669054717996) (leaf 100067101294636))) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13087637548) (leaf 109962706092076)) (.fork (leaf 113261241024556) (.fork (leaf 11543470124) (leaf 14698250284)))) (.fork (.fork (leaf 123156845821996) (leaf 11543601196)) (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 16308863020))))) (.fork (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 13087653934)))) (.fork (.fork (leaf 113261375242286) (.fork (leaf 11677687854) (leaf 123156980039726))) (.fork (leaf 11677818926) (.fork (leaf 131953073193006) (leaf 11677884462)))))) (.fork (.fork (.fork (.fork (leaf 16308879406) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 109963242962996) (.fork (leaf 113261777895476) (leaf 12080341044))) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116))))) (.fork (.fork (.fork (leaf 15772057652) (leaf 131953475846196)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12550848566)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (leaf 113261912113206) (.fork (leaf 12214558774) (leaf 14698332214)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123157516910646) (leaf 131953610063926)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923)))) (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))))) (.fork (.fork (.fork (leaf 13825065019) (leaf 13825957966)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027)))) (.fork (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179))) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923)))))) (.fork (.fork (.fork (.fork (leaf 16107659376) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13825065027))) (.fork (leaf 13826023502) (.fork (leaf 745539) (leaf 1794115))))) (.fork (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611)))) (.fork (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 16107044931))) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216)))) (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424))))) (.fork (.fork (.fork (leaf 13825171534) (leaf 14698528846)) (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670)))) (.fork (.fork (leaf 131955220676686) (.fork (leaf 13825368142) (leaf 16309141582))) (.fork (leaf 15033172059) (.fork (leaf 15034179680) (leaf 876635)))))) (.fork (.fork (.fork (.fork (leaf 1925211) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520)))) (.fork (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144))))) (.fork (.fork (.fork (leaf 131956428636256) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 16107044971) (leaf 16108052592)))) (.fork (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16107069552))) (.fork (leaf 16309420144) (.fork (leaf 113) (leaf 17))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3a718461827b254e31e931938c7df4123922719858859b278e316a90fe04b1c614da34718571891c640e238718b098a1c62c8630718f218798a40e315d31fd8c788c12c52fb185b58dec62e0e088293d8c7cc47763176b0b0d4aec63efa1e9299d8c29b44763174b1ed8c7d2c5b631e331ad8c34cc4b63084b1cd8c7f2c53630ad518d8c2f744363083d04f64fac63f262eb18ece87bf26d633cb11358c247475630cdd1558c300c65631f631158c7e4c3d253cb18b368b2c62dc634b18ece892c63efa38b18fb18a2c611a61e929858c7cf44163093d048e4fcc66a22160a9798c57ac6e6317111398c790410013b318b368acc61a3633318ffd88cc63de23d3191c08b4c6188635318421894c67c623931861a8a4c6106a313185ce884c615ba091c9f18c2eec5c63176b1b18c2fac4c630c610b884e8c63ad60cba9518c7fc42e2132318400888c62bd63c31860d8b0c62e223431852085ac24863176b0efd4e0c62ed60bba9418c78cc2c1530318ffd880c6180e3fd18eb58bf462ed637d184fd89f4663221fac9de8c2c8419012bd18fc18cf46108623d18b4e87bf27ba30c8116e8c27b46ba30cb312e8c2acc145539d18f838a7462d0e31d18eb58874611d63ed1868d8bb463fd636d18f7889b462c1217109d68c306411312ad18b718cb46618234509168c75ac148d3cd19bc08b346588234d19920893464a8238d198108a346524230d197088834662223f5190288bd46117237519ca889d464e223b519e288ad46185a2c5099a8c30e416b1235184d4832027aa30d1b16a8c2c1c6aa31ef112a8c2784110539518f588a5463b3e3151843f859c242a3166d1f28c5b8c5ca30a7d1b28c59f43f0526518b438e9464e422a5184758c9462c1222518ff585c4278a327911628c793410d934518b1a891462bd63851857d8a1462e2230518b04820b240a31eb11fc8c5ffc5f231f9f1bc8c59fc2ce127918f588ee4647222b918b388ce462e4e3d9091c8c5e9c7b231e4d16c8c31b46b232b1112c8cd78473231f0714c8c75ac1a3531918b71886462e363e918f238e9025d2317cd0f494da4618da269186218ea4610862a9185298ca4619a61e929148c212c79230c4b1648c78cc69230d331248c5d2c71230d4b1448c76d461231f351048c27f46e413f11845a8bc462e9637118f198252a4e233da11d88c353459412b118f268944266231fcb1188c34cc3e953d118ae4832625a23176b062d4d4463c660d0a9288c31b472233e211488c2734742131118f588844617ee3e118687859c25c231eb11b08c247c4c2308df0b384e8462cda2a118b718c84657c222119c208f0464d822c1191c08d0461886241184218e04614a6281185ce8c04619a620118f498ff86123a2fe185238df8615ba27e18eb58ef862b76083495f0c7dd467c326e11af048f8613860a6e9ef0c5d2c5bc31e3304254d7862dc625e186968e786125a29e18f788c7862f9a21e18b048fb863d262ee18b888db8671020a469370c7ac475c30ae31570c5b8c65c30d1b1170c226c79c31d6b1670c23ac69c315eb1270c351c71c30b111470c5c4461c309611070c5e847ec3396117b0c59c46ec30ccd13b0c22d476c3094b15b0c78cc66c3174b11b0c7ed47ac309fd16b0c7e0c6ac3092d12b0c294c3d2539618b368a5862dc631618afb8858648c23e618eca8b986172a36618496899863d263a6185298a986188632618fc18898616ba3c61848e8b1861a3a34619a508cd0248c316e31c30c24b450c31e931830c294c40c30c431fd0c7e0c5f431ddd1bd0c27f44f4308751dd0c5d2c57431e3319d0c212c4743178d056a4f6863d622da18bff8d686112a25a19b508e6862ce229a185fb8c686123e21a18ecf8fa8645421f9e9750c32cc190136a18bff89a861a1e3aa1846f8aa8610fe32a18b3f88a867c423ca192908b286192a38409a50c28ac49430c811c50c2acc196528a18b718c2861a3620a185238fc863de22f218f9687a4a6e43097d0fc149c863e0e3b218b438ac863ad63321847588c861a363d218ff58b4863de2352184c482c424a4326c11c90c8e046f8129218f588c48612ae212184eb859c27c4308011710c7fec6c430c071310c75ac7443176b1510c57ac64430c1b1110c5c6c78430b111610c5c4468430ba11210ca70470431e911410c2644116130218f58880863ffe3fc18ff38bf06122e16709be0c321c4f83176b1de0c2eec18692bc18ffd8cf06180e23c18eb58f7062ed62dc18af58d7062e3625c185888e7062e2229c184368c70618da21c184c48fb062c121ef09760c2a546d831d951fa049b062dc63ac186a68ab06470232c1861a88b0610da3cc186368b306188634c18421893062b7638c186698a30614a630c18eb588306148e1e929fa0c7ac45e830a6d1ba0ccd044e8316711da0c7efc5683097f04f64cd0614da23418acf8f50618be09ec96a0c79346a831e2d0436495063d62394185a68a506153e167098a0c5b8c42831fad1f20c25d45c8315751b20c780c4c8315e11d20c7a4c548317cd0f784c9063d622241852f8f1062afe16709620c7ac468830a451220c5a7c2ce138418f588a106147e30418b8f859c240831eb11fc0c227c5f0308bf0b384de063d6227818f0f8ee062ebe167095c0c2c44670325810b8848e062cda3d81845e8b6061a7a091c9ac0c7dd43da925818af08e60618c21ef094c0cfa04100131818400886062bd63e818b2085c425d0308011b40c59b44d031ffb1d40c5904550309291940c5c444503091d1e40c7fac590316dd1a40c23ac4903168704214e2063ad615ea9440c2cec61031f6b1040c5fac7e030a610b884bc063d6237018bff89c063f3e3b018eef8ac062cfe3301864088c062ce23d0185998b4062e6609729a80c7ac44a031e9f1c80c2efc2ce129018b718c4062ffe210191008f8063efe2e01847f8d80615fe260184cf8e8062f7e2a0185e98c8063fa61e929100c5b8c780317ff1600c5f4c680308331200c28cc70030bff1400c217c60031e7f1000c7bfc3d25) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fc51a5cc5ae449731f831c5cc286451730805185cc2a0441730b5d1f9cc75a45e731dd904414dce62ca227398bb78ece613862b3998d48cce61902233985908f4e65c722d398af08d4e613c22539855f8e4e63b5e29398fba8c4e6172a2139851c8f8e65f321ed4971cc76246c730aa5131cc76bc74730a39151ccbe6464731dd5111cc275478731f75161cc265468731575055f490e61002383985888a0e62e22303995c0880e613123fd985708bf663d1237d984f089f66157e3bd98ed78af66148233d98b2088f6614c23dd9851c8b7663e6235d9850d897662c3639d985b58a7662ed631d98aed8876614763ed986838bb661a7636d9864389b66142a3ad99c6c8ab66470232d9926c88b6669b23cd98b368b3663eba15549a6cc2fd4151924d98ac68956271b3166d146cc5b8c61b31635106cc310c7eb3084317acc594c6eb31e9313acc7bf476b30c2515acc300c66b308d311acc76747ab31d7916acc55a46ab30a050f5c4956614da39598b368a5663bba315991c0885663c7e3e5986428b9663eea365985fa89966192a3a5997cc8a96615aa325984ca88966172a3c598eca8b166131a34598640891662eba385986598a166123a30598559881661a3a3f998515827b25f33084b1bccc792c4f331e331dccc2acc5733163319ccc7fcc47330c811eccc2c845b330ca90b744d6662ffe259993f48e6663ce229999f8c8c6663efe2199847f8fa6661322e9985888da662e22269986448ea6679322a998eb58ca663ff6229990788b12279333cc904004b266148e34998f23892663ad638998bb58a26664d22628984cc57ac4133286914b44fc662dc62f198b1a8dc665432271986448ec6615122b198b448cc66162223198af58f4663bd62d198bf58d4663ad6251985b58e4663ed6291985238c4662df62119859d8f86617f62e1994808d8663f5a2619850a8e8663ca6082c950cca06464333789110cc75ac7fd13c1985b58b0663ed634198b7d8906617f63819841687eb250330801180cc346c40331d6b13c44ffa6148e2fe994808dfa63c9a206893f4c5ffc77d324e915f4ca40467d325e911f4c7dfc7bd308ff16f4c99a46bd329691ac4497a655d239e98f788a7a679d231e985f5887a62fd63ee98bb58bba63ed636e98b0d89ba617f63ae98f268f1a255d30d1b1974c75ac45d315eb1e74c2c4459d317111a74c793441d124e986a38e3a668d228e984758c3a611361ef09074c9da47ed31ef117b4cabc46ed33469148049da610023b69868d8ada63ad63369860d8d0c246d31f071eb4c5a1c5ad31d6b1ab4c23ac4ad30d1b1cb4c7fac6b1129698af58c5a617d621698eb58f9a62ed62e698ffd8d9a618b628a89334c5c6c74d32e291534c5dac64d30c071078489a63ca61fac9e34c5ac458d30c0906364d1a6148e24698eb58e1a62bd626309434c8b44520130698ee98584a40d30ab11fd4c586c5f53176b13784dea6180e27a98bb58eea62e362b8095d4c59b46753084311d4c75d47b531f8316d4c5a746b531f5d0ede496a6142a39a98ec48a6a6178a28a098d4c7ac4435316331f54c2ccc5d531e331b54c5ccc4d5316cb1d54c25cc55530a0d1954c77342ce122a98ad58f2a61a661e6a9654c58d469531fe91254c310c71530c290f7e4a2a641e230a98bf4882a65d021fe89f94ceec43bf52f2985428dca61a422729968485752765315eb1594c2fac66531d6b1194c5dac7a531ffb1694c316c6a53166d1294c5fa472531fe91494c79a462530929048e484a61a423e298468824c25c530d1b1b14c75ac4c5315eb1d14c7e6c545329810ff44c8a614da222996848f0a613aa2c2986908d0a6190224298b198e0a61666282986598c0a63c6620298b998ff2615662fc984d58df2610d627c98515885c277930a6d15e4c5eac6793086b11e4c78cc7b93173316e4c58ac6b93082b12e4c27b473931d7d054e4a7262cda31c984f48872611ba3ec98ba08bb26133a091c9b64c20044d9317111d64c318455931ef11964c346c45931d6b1e64c306c67112cc98eb58306a6993166d1264c5b8c719316351464c79c46193172d1064c57847e930b1117a4c57ac6e931deb13a4c5fac76931d6b15a4c2dac66931f6b11a4c7eec7a930a7b16a4c2c1c6a930a4712a4c5bec72930b3b14a4c2fec62930a3510a4ca4047c9315751724c2dd46c931fad1324c2b747493082d1524c784c64931e531124c5c0c78930aa5050a4b126100234498b8889126148238498b208a1263e6230498ff4881263c363f898fb58296a5f13157d0bc94de26100227898af58ee2618362b898b888ce2614821f3091c4c5c447b13161b16c4c5dac17d53589931887bc24b1317ff1cc4c86245313173918c4c22e42d9d21898bff8fa263ffe2e89844b8da263e7209e69344c200475130c871544c5a1c6513176b1144c23ac7913161b1644c7fac69131f311244c2c4471131e911444c2e8461131f071044c321c7e1316871784c75ac6e13176b1384c23ac76130d1b1584c586c66131feb1184c7bc47a132a310f984b42614da3509857189426109639098b258a4263c6631098459884262f963e098bd58b8263b56360996388982613c63e709d04c57342c252a0985368c82615aa22098b6a8f026147a2c0985908f7426813093306404902614da380985718a02676e23009856a880262c863ff18f218bfc62c9637f18f3189fc611661daa9df8c5c4457e315eb19f8c77ac47e31d6b1ef8c2dac5be30d1b1af8c2a6c4be309090f784e7c61a6615aa94f8c7b0c13d931f18f19857ca43e31eb51f78c2b545de30d4b1b78c34cc189526f185f58ebc63bf625c09578c7bc465e329c11178c7fc479e31dfb1678ceec42d6134f194c887bc249e30b111c78c21b451e317eb1878c7dac17f520f18b368fdc6167a2f71865e824726ee3166d13b8cdac42dc53b7185368adc62c7a3371864288dc615aa3d7184258b5c62c9635718f19895c6116639718be58a5c62f5631718ed5885c658e23e718ee98b9c612c636718ab1899c61a46) (ReplayFast.packedGroup 6 0x25d51beac32044fab0ae31deac58cc57ab0b3319eac78cc47ab17331eeac26ac5bab086b1d6a4d7562ba6161292eac2c8473ab0b950aea4a75615c631d58425887562c963ed58f198bb56116636d58bd589b563b563ad58b098ab562ba60962996ac346c45ab1d6b1e6ac57ac59ab1f071a6ac2c4449ab17111c6ac258451ab17a117aa4c3563eea20d58aca8fd5677a215d497aac77846aa937558bb58301a4eab15eb1daac7c1c56ab0b1119aac5c4446ab09611eaac27845aab17a11aaac29847989255584218e55618862955867e8c55611fa21558f498f9561806091c972ac57ac6cab1f07132ac2c4474ab0843152ac258464ab09e1112ac27f478ab1daf162ac28e468ab08a9122ac58942eb1385586a68a156470230558ffd881567c423f958eb5827ea5f2b08011bcac21b44f2b1dfb1dcac2fec572b176b19cac7dac472b161b1ecac5fac5b2b08b11acac29042e2125958af08e6562e5a299585888c6563b1221958af58fa563ad6169a974ac59cc2ce1369586a689a5610da3a958efd8aa5617f632958bb588a563ed63c9585dd8b2562fd634959b98830d2492b0add04214e2563d62289595728c256762a2095938a8fc562ce22f1584488dc562d220c0c938ac77344a293b158b658ac563d9633158f1988c561a663d158bd58b4562b5624e49a8ac574c60d1251584e18e45610a20a0c948ac5b8c622b1fff108ac2d147c2b1745170ac797c6c2b0817130ac593c742b1785150ac2854642b1e3b110ac85a41a753c158ad4857e2582b1d6504b14d0562e362415844d8e0562ed6281584758c056180e201586a38ff9641e22d4497f2c346c6fcb171b13f2c75ac77cb176b15f2c7e6c67cb0c0711f2c83c46a513de58b288b7962c5235e58f9889796183639e58f0d8a7963ad631e58fb5887963ff63ee5852d8bb9641e21fe89b72c78cc4dcb1dd31d72c26ac12c52ae58b398cb962ae622e58f198f39615662ce584d58d39614d624e59bb28b1c271cb16331472ca91461cb1e331072c774c7ecb0cc317b2c26ac2ac537658ee989d96198615629db2c26ac56cb1dab19b2c78cc46cb08b31eb2c58cc5acb164b1f324d5962be625658ff98e5963c66296585598c5962c6621658f258f9964c8a0c809732c8c946ccb33251332c793474cb1fff1532c2bfc64cb099f1132c2c5c78cb24651632c233c68cb17851acc491962ed238658b1e8a196190a3fa49832ca644183520659c52829b27f4b080117d2c7ffc6f4b0aff13d2c267c774b0b1715d2c2c44674b171111d2c25847b4b17a116d2ce6946b4b176f12d2c2e147d4939a584008a696137231a5975288696130a3ea597828ab225d4b24a51b52c57844d4b36c91d52c7784554b1ef11952c5f94454b0d1b1e52c75ac594b1f071a52c29844d8924a585308b492714b16e91452c23a4614b0b211052c77247e4b0c811792cbe646e4b0cb31392c2b54764b0ab31592c76547f3133258f2685c3a464b1e4d1e92c25343c7d2d25864a8d4963c9a25258bbf8e4963f4e29258aeb8c4963d3e2125856f8f896157e2e2584978d896103e26258fba8e8962c722a2586628c8961392222593e28f0963dd22c2584748d0961642242584548e096190228258b198c096166620258f198ff162e662fc58b058df1618163ad093e2c57cc778b1ff315e2c78cc678b0ab311e2c58cc7b8b1e4b16e2cef443ba935c595048971613da39c584258a7163c6617ca98e2c5ccc438b09730b384fb162ce22ec584258db163c6616729362ccb14758b22c51562c7934119d32c58f2685dba458b1e4d1e62c24bc598b1daf1a62c207c498b0cc51c62c58e4518b09c91862c5894418b08a91fa2c23a45e8b15f31ba2c77cc4e8b1e331da2c34cc568b0d0b19a2c782c468b17591ea2c824413312d458b368d5162dc6254586218e5161086294585018c5163c062a7090a2cd91411313e4584cc8b9166b0a1df29b22cfcc412b1264585908e9163f2a09d49522c58cc648b0b331122c78cc788b17331622c26ac688b086b1638491163c9a21849c22c78cc135528458b368c1162dc6204590788fe1618862f8584218de1614062785848e8ee163efa2b858bce8ce163d2623858ff48f616148e2d858eb587e6a6b0b0d330f054961673e20a8a9cc2c23a4530b0a8b18c2c34cc3be521858fff8fa164c620b169742c89c46d0b0c431342cddc410853a858b718aa162da616ac9942ca214450b1ef11e42c98c4590b0beb1a42c5dac490b161b1c42c31442d612885868d8c2163ad620858af58fc164ed217109782c34246e0b1e711382c27446a093b058fba8ac162b2a0ad49982c59b4460b16e31e82c310c5a0b267904214d4162ffe2505940c8e416620a2905990c823fa620b24051082c28cc6fd13e0584c48b8164e42360585888981618863a0584218a8162fd632059bdc888163ed60b3a9e02c58d4580b1deb1a02cf0642fd5240584008e0162efe28058fbf8c01619fe20058fd38ffe62bae2ff98b878dfe63d3e27f9856f8efe6177e2bf984678cfe6403223f98b368f7e62dc62df98b1a8d7e62d3625f98ecd8e7e63cb629f98fad8c7e619b621f98eed8fbe619762ef98fdd8dbe614f626f984bd8ebe62ef62af98ffd8cbe6160e22f985238f3e6146a2cf994808d3e6487224f98ef58e3e617d628f98bf58c3e63fd620f985b58fde62ed62f798fb58dde611d62779851d8ede62c362b79859d8cde62d0e23798f988f5e615622d798ec88d5e62b1a257991dc8e5e61886297984218c5e66f7221799e3c8f9e63d122e79850a8d9e62ca226798b298e9e63d262a7986128c9e618062279847e8247278f3166d163cc5b8c68f31d89123cc7a9470f31e93143cc7df460f3091d103cc2b747f730cdd17dcc2fd4131937b98b7189ee62b123bb986698aee6142a33b98b2987a4a477308011edcc59b45b7316e31adcc77744b7323811cdcc78fc53730c8518dcc3254437337391f5cc26245d730cad1b5cc2ab44d7315891d5cc2c3455731e93195cc285445730bc51e5cc594c5973))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x171b1e6ec75ac59bb0b6b1a6ec5dac49bb15eb1c6ec27ec51bb1f07186ec27ac41bb0c071faec2c445ebb17111baec21b44ebb0c6d1daec258456bb082119aec5e8446bb0c2d1eaec27345abb092d1aaecb5044abb1e411caec298452bb1e9318aec204442bb25211f2ec264c5cbb0a531b2ec59644cbb3c4d1d2ec7e0c54bb09fd192ec2d7444bb091d1e2ec347458bb33ad1a2ec887448bb3f1d1c2ece67450bb2a9d182ec315c40bb0af71fcec29bc5f3b1d6f1bcec2bbc4f3b0c6f1dcec55bc573b0c9519cec5e34473b3c6d1ecec7dd45b3b0c811acec2e544b3b33b1043a4e67614da299d85718c6762f7a219d843e8fa762d7e2e9d864a8da763eea269d8f9a8ea765e221fb4954ec29b4653b351d114eccc74793b0b49164ec5d24693b08c9124ec5ddc713b09c3144ec3314613b1639104ece6142f713f1d8f588bc762b42371d8ad389c76192a3b1d8fba8ac767e221fb4998ec8074463b089f1e8ec7dd45a3b0c951cb04d4763d62251d84488e4761522291d8b488c47610ae211d864a8f8762f1a2e1d84e18d876198a261d84068e8763f722a1d8ae58c8761566168a910ec29b4783b1615160ec7854683b0915120ec757c703b178d140ec7dd4603b2291056a4807614da3fed90f68bfb669da37ed8bf789fb617de3bed8ee78afb62f1a33ed864a88fb63eea3ded8b1c8b7b6139235ed9fea897b64f8a39ed84748a7b612ba31ed960487ba243db0a6d1f76c2b8c5ddb16431b76c790c4ddb0d431d76c5cbc55db0cc51976c272445db178d1e76c5ee459db25850f314d3b63d6224ed93d68e3b656da28ed86408c3b6166620ed9e368fdb62e662f6d8ad88ddb61762276d845f8edb612e63cd095b6c29b466db0b2111b6ca5b47adb1e3316b6c5acc6adb17cb12b6c7f0472db085504f64a5b62ffe316d8af9885b611563e6d85748b9b61392366d8517899b62efa3a6d8bc68a9b6192a326d8fba889b6172a21f09e36c2b8c58db09331a36c2ccc48db0d331c36c5ccc50db156b1836c21ac40db16131fd6c24945f5b15d31bd6c248c3ea527ad85368eeb62d522bad8f548f742675b1fff11d6c30bc7b5b080f16d6c7a9c6b5b1f5712d6c257c735b171f14d6c24fc635b096f10d6c33147d5b16391756c27246d5b34ad1356c23a4755b1ee91556c2b04655b08a11156c3204795b1eb31656c78cc2c6534ad8af9892b63be638ad8f198a2b61a6630ad8405882b63c163ad09f96c32245e5b168912784dcb63d62272d85368ecb6709a2b2d8ac68ccb66f1a232d8bbf8f4b619fe2d2d8fd38d4b62bae252d8b878e4b63d3e292d856f8c4b6177e212d84678f8b6103e2e2d8bb78d8b6659a262d8eee8e8b618c62a2d8b1e8c8b6187a222d8bee8f0b63c7e2c2d84f68d0b6429a242d8be58e0b63f96282d84158c0b61a12202d8f198ff361a662fcd8b998df36191627cd85858ef3612e62bcd86058cf365caa23cd8b388f7363ad62dcd85628d7362d3625cd8ffd8e736148e29cd907a8c73612c221cd84f08fb3610a22ecd8ed78db3610f226cd851c8eb3611522acd8b128e4d2659b178d1166c78fc799b3e4d1666c8e04699b214d1266c9d54719b1d6b1466c5a6c619b097b1066c5dec7e9b158717a6c291c6e9b166d13a6c5b8c769b20f515a6c2624669b0bf511a6c5a347a9b0a8d16a6c7b746a9b091d12a6c5e8c729b169514a6c234c629b37c104214853657ea1ef09f26c7fec5c9b0c071b26c75ac4c9b176b1d26c9d54549b171b0f784c9367bc208749126cdb142be53c4d8b368b1361086344d8621891362c0632709c26cfe34509b378d0b874c1361386204d864a8e2527f1b378d12c64be3614321dd89bc6c79344f1b2bf51dc6c7bc4571b358d19c6c34b45329238d84368f63618da2d8d9ab08310a6b1b098917ca4963614da398d85718a6362efe318d867f886363f4e3e8d8aeb8ba363d3e368d856f89a36177e3a8d84678aa36103e328d8bb788a366bea3c8d8eee8b2362c7a348d861e892362fba388d91928a2363c7e308d84f6882362f963f0d8fe58bc361056370d8f1989c361a663b0d8b998ac362c16330d858588c3612e63d0d86058b43610d6350d95fa894363de2390d86848a4365caa310d9a80884363ad63e0d85628b8362d36360d8ffd89836148e3a0d907a8a83612c2320d8af08883613c23c0d855f8b0363b5e340d851c890361152380d8b128a03612b2300d8bac8803610323ff58bfe8bfd6139237f58fd089fd62c263bf585be8266257eb080119fac346c47eb1d6b1efac57ac5beb0c1b16ca4d7d6100225f598fa8e7d63de229f596da8346a63eb23b510fac8c947deb1e3f177ac9d546deb1d6b137ac5a6c75eb097b157ac5dec65eb1ffb117ac291c79eb2381167ac83d469eb0989127acc3d471eb0a23147ac2fd42d1930f595da8a5d241eb166d1fbac5b8c5eeb0b111bbac76244eeb0beb1dbac2ab456eb272119bac5dac46eb1e931ebac310c5aeb0bbb1abac7df44aeb08351cbac59541239297584008c5d612c2217584f08f9d63b5e2e75851c8d9d6115226758b128e9d619022a75943a8c9d62eb2227584fe8f1d610862c758b438d1d66f82247584758e1d63c822250943ac342c60eb170b103ac78cc7f6b173317dac57cc6f6b158b13dac5ba4776b0cc10afc4aed62c6633b59b7289f52476b08011edacdad45b6b1d6b1adac57ac4b6b0c1b1cdac5c44536b2e6518dac2904116121b58b368fad679b22eb5924a855526d6b169b135ac291c756b3135155ac7624656b0961115ac5784796b09e1165ac2afc696b1daf125ac7dd4716b0a39145ac22a4616b1625105acbe647e6b25d5179ac32046e6b1633139ac24cc766b0b33159ac78cc666b0d33119ac5ccc7a6b15f3169ac2c2c6a6b0c0b129ac23a4726b0959149ac2724103131358571884d62dc63e3585568b8d6195a36358f49898d6157e3a3584c98a8d63eea32359fea888d612463c358b098b0d62f5634358435890d63c6638358b998a0d6109630358599880d64baa0c809feaca7545fab) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f7f1ca9c7c5c52a7215118a9c221c42a70a871f29c9c8478312e538bff8d94e3ffe265393898e94e3bfe2a5384b38c94e186e22538b478f14e3f3e2c538eef8d14e2dfe2453847f8e14e112e28538b678c14e183e205386778fe4e3c9a2f9384008de4e2ffe27939bc68ee4e7e5a2b938f788ce4e1a362393858d8f64e3ad62d9385b58d64e2bd625938add8e64e13f6299384f58c64e162221938b888fa4e10da2e9384108da4e2f42269396a08ea4e111a2a938f208ca4e14c2229384088f24e2faa2c9385978d24e2cb22493859f8e24e198a28938b1c8c24e139220939a568fc4e2c7a2f13864a8dc4e13862bdc9389c5b8c76271fff1589ce04c662709131189c2bfc7a272e13054b4b44e13f6351385fd8944e3ad639138fb58a44e1a3631138bf58844e3de23e139ac682c425c271e4d1b09ce84c4f192613869687622742716351509cfcb464271ef11109c346c78271d6b1609c2bec682709fb1209c20b418d938138fff8a04e5b86301384738804e2dce3fe38ff38bf8e182e37e3848b89f8e162e3be38b8b8af8e192e33e3856388f8e13ce3de38bf38b78e17ce35e394f18978e2c2e39e38b1e8aa8a53c70d4d18f1cf18c43c72ce31f71c8e045dc71ffb1b71c301c4dc71d6b1d71c5dac55c709fb1971c5c6c45c7086d1e71c5a243de12ce384e88d38e3de224e3868d8e38e3ad628e38add8c38e13f620e3841a8fd8e111a086c97b1c59b46ec716e313b1c210c76c70c4315b1cf13466c70a5311b1c220c7ac70c6d16b1c2b746ac71dfb12b1ce0c4106939638b718a58e2c6a316386218858e14a6082c9f31c5b8c5cc7171b1b31c226c4cc7176b1d31c23ac54c70c071931c351c44c7238116d14f18e2dc62c639ad18d18e10da246386368e18e1a5a286384968c18e632220638f788fe8e2ed62fa3868d8de8e113627a386038ee8e3ad62ba384758ce8e470223a38f838f68e1a8e2da392b08310a6b47080112d1c27ec73471dfb14d1c75ac6347176b10d1c7fec7d47161b1751c2eec6d4723811351c22c475470d41061a4aa8e3aaa32a3961188a8e3c9a3ca39e118b28e3de234a386968928e10da38a384fd8a28e3bf630a385fd8828e3ad63f238bb58bc8e3ed637238b4d89c8e19763b2384bd8ac8e2ef633238ffd88c8e148e3d238f038b48e150e35238ec48948e2cda392385fa8a48e7446312385468848e5a8a3e238b3a8b88e3caa36238fc18988e2d3a1dbc9d11c200454470bf51911c2a3444470a8110da4f08e3ffe28229611c5cc468471fff1211c274470471ef11411c346c60471d6b1011c27ec7f870c6d17e1cb5046f8709cd13e1c785c77871f7515e1c32546787178d11e1c270c7b87243d169e4b70e2dc635c39b968970e12a239c38b988a70e748631c38ebb8870e119e3ec386278bb0e3d9e36c3861389b0e2f2e3ac385278ab0e2e9e32c38f2788b0e199e3cc39f968b30e788634c38f788930e49d238c38eee8a30e70aa30c3868d8830e1a9e3f438eb58bd0e2bd6374384fd89d0e3e0e3b4385888ad0e10da3343863688d0e12c23d4386168b50e5a82354384968950e169e39438f498a50e3eea314385298850e3f063e43864a8b90e2f1a3643921e8990e13fa2d9c9d21c9e0c54871ddd1921cf10c4487163d1fc14f10e2dc62c439f968d10e3de2244392748e10e1a3628438eb58c10e13f620438f8388e327f071e3f17c1cccf46f072a83040049e0e10023b8390ee8ae0e2efe3383867f88e0e3f4e3d838aeb8b60e2e1e35838f4f8960e15be398385df8a60e103e31838bb78860e7dfa3e838f1f8ba0e7c9a368391c089a0e13a23a838f788aa0e1a3632838eb588a0e2bd63c838add8b20e2e2234838f20830d249070a6d1c41c2b8c51071fff1841c58cc410709331f81c2ccc5e070cb31b81c78cc4e070d331d81c5ccc56070ab31981c7acc460715f31e81c58ac5a0709ab1a81c262c4a070b2b1c81c21ac52070a2b1881cfff4420708a11f01c5aa45c0716c11b01cf00c4c0709ed1d01c7b0c54071dc91901c2a74440739fd04744f00e15c62c0385918d00e3aba24038afc8e00e2bfa28038fd28c00e2c26200385618298a7ffb0a6d17fec8ff46ffb27ad13fec27b477fb16e915fec2c8c67fb0ba50afc48ff615c63dfd8f618b7f63b9235fd854e897f63dd239fd8abe8a7f62aca31fd8b09887f612460a629f7ecacf45dfb0abf1b7ec7dd44dfb297d1d7ec274455fb15d1197ec7bc445fb0d1b1e7ec2c6c59fb1d6b1a7ec2dac49fb15eb1c7ec27ac51fb0b11187ec5c4441fb08111fbec5e845efb0a611bbec59644efb092f1dbec58e456fb0cc519bec272446fb34ad1ebec23a45afb1ee91abec9eb44afb08d51cbec7b0c57b9297d993e8c5f6152a217d973e8f9f64b7a0c80973ec29b46cfb0cb3133ecaed474fb0ab3153ec2c8c7f31327d8536889f615c63c7d92de8b1f61902347d8b19891f61666387d86598a1f6576a307d8f19881f62e663fbd85598bef6124637bd859189ef62c563bbd84358aef6145633bd8b0988ef613da3dbd85618b6f63b9235bd8abe82a724b7b3a3d1cdec2584537b0b1118dec2744437b34f10af54faf614da2ebd85718daf6109626bd8b158eaf64baa2abd856a8caf6190222bd8eca8f2f616662cbd86598d2f6576a24bd8b998e2f6156628bd84918c2f610d620bd85158fcf62c262f3d84f68dcf61586273d85c98ecf63b920a9c959eccb54667b09d10f7848cf63fd63d3d847585a1a5a7b0c811a9ec2e544a7b25d51c9ec9024527b084b189ec312c427b1e331f1ec34cc5c7b08cb1b1ec7b2c4c7b1df50ffa4e8f62d522a3d85908c8f6172a223d92ea8f0f63f822c3d84258d0f63c6616b2921ec2b8c707b1633141ec2ccc607b2bb5101ec78cc7fbb173317eec248c6fbb09ab13eec21ac77bb37650b094af762c7233dd84e488f7611d23ddd8b548b776190235dd93d6897762c6639dd8ebe8a776153a31dd8f19858aa43bb08011f6ec59b45dbb16e31b6ecfcb44dbb1ef11d6ec93a455bb0d1b196ec2c6c45bb) (ReplayFast.packedGroup 6 0x2f9b84468de6e2ba2279b841a8ee6e2faa2b9b8eb48ce6e112a239b85a08f66e49062d9b86408d66e2d52259b928d8e66e4336299b8f198c66e2f562c9a90cdc57cc7d37316b174dc5ba46d370961134dc2d8475371639154dc21bc65371f2f114dc7f6479370c83052c4b26e3d62349b85368926e15c6389b8b398a26e3ee6309b8f458826e2f963f1b8b388bc6e3c4a371b8eb089c6e2bf23b1b84448ac6e1246331b859188c6e10c63d1b85328b46e2c26351b97c4827b24a37166b1c8dc79ac5237096b188dc78cc42370d331f0dc5ccc5c371e8b1b0dc5f2c4c3717ab1d0dc77cc543715ab190dc24ac7ff9221b84008f06e3d622c1b85368d06e15c6241b93288e06e68a2281b8b888c06e42a2201b8eb58ffae3bd62feb85f58dfae1a3627eb85b58efae2ed62beb9f188cfae16b623eb8b0d8f7ae11622deb84a88d7ae6bc225eb8f9f8e7ae138629eb8b068c7ae5a8221eb84468fbae3b7e2eeb8bea8dbae112a26eb85a08ebae49062aeb86408cbae2d5222eb84608f3ae45562ceb98b58d3ae3c6624eb8b398e3ae3ee628eb8f458c3ae2f9620eb8bd58fdae2ce22f6b8f128ddae1112276b8afc8edae3aca2b6b85328cdae12ca236b84918f5ae16462d6b8b098d5ae13da256b8ee48e5ae2afa296b9ea5823a262d70ae310b5c57cc7cd709ab1735c59ac6cd7246b1335c298c74d71fa51535c574c64d71dd31135c57e478d716131635c262c68d70d330fd5491ae15c6386b84918a1ae1646306b8431881ae67563fab8b098beae2d8a37ab8bc989eae12fa3bab85be8aeae14b21f2e99d5c7ac447570a6d1ed5c7eac5b57086b1ad5c29ac4b570d331cd5c5ccc53570ab318d5c23cc4357082b1f55c55cc5d5709ed1b55c59c44d571dc91d55c7894555708891955c259411d122ab85718f2ae4e562cab9bb28d2ae2ac624ab8ae98e2ae2c2628ab8bd58c2ae10d620ab8f198fcae2e662f2b8b658dcae1996263c9395c26ac7657213d0ad54acae2ffe332b8fff88cae3bfe3d2b85ff8b4ae12ce352b861b894ae2d1e392b8fcf8a4ae3bbe312b8b3f884ae3dfe3e2b844b8b8ae183e362b9a15898ae167e3a2b86a68a8ae6396322b8436888ae18da3c2b8be68b0ae125a2ad09a15ca72c48570b211c15c3204505716331815c2ccc40571e331fe5c5ccc5f97162b1be5c21ac4f97178d1de5c2b8c57972e7d19e5caed447971ec31ee5c77245b970a951ae5c2a744b9709231ce5c55f42c2529cb97658c72e17f621cb8fb58fb2e2fd626309765c5ffc6d97178d1365cb504759709bf1565c7dd46a9532cb8b3688b2e19fa3ccb84a98b32e3f0634cb86218932e3d3a38cb85ae8247251970cc51865c58e4419709c91fa5c7ba45e9715f31ba5c77cc4e971e331da5c34cc5697080b19a5c782c46970c19064c4f52e2f262d4b9e54877ca6a973a4b12a5c774c72970ac314a5c558c629709ab10a5c76ac7c971e331725c22cc6c9716331325c592c40693a4b85368a92e15c6324b9fea8892e12463c4b85918b12e2c26344b8bd58912e10d6384b8f198a12e2e66304b84258812e10563f8b8eea8be2e152a09ec9bc5c5c8c5ea5278b869687bc277170a6d15c5c5b8c671717ff11c5c7ffc7b173b5316c5c29146b171f4512c5c2c9c73171e5714c5c77dc63170d1f10c5c267c7d170b9f1745c5e7c6d17085f1345c597c75171e5f1545c2dc465170b131145c205c7917164f1645c59bc69171eef1245c79347117260b1445c77746117163d1045c5f747e170c3d1785c7c7c6e1709ed1385c5f2c76171e331585c582c661732d31185c5c447a1717a11685c20046a171e411285c2984721737c11485c5f3c62170c431085c33147c1716391705c27246c17097d04cc4982e2c6a3a0b9a398a82e7ae6320b9e698882e57e63c0b85988b02e5f2a340b93d98902e1002380b853a8a02e3cea300b93f98802e3ad63ff38ffd8bfce470237f386a08c5324fe715bb1df9cbcc42fa92bf394f98cfce5be623f38eb58f7ce13f62d4096f9c7fec6be7238112f9cb50473e70a551ab14a7ce756631f38436887ce18da3ef39a798bbce116236f3860d89bce2c363af38eb58abce2ed632f38f7588bce3eb63cf38ffd8b3ce17d638b29a79cd14449e71d6b1c79c7bac51e71f5b1879c7fec41e723811fb9ca2cc5ee7088d1bb9c5c444ee708351db9ce0c417d52b7384588cdce470223738446820d27ae71f4116b9ce5cc6ae70b1112b9c25845da539738af58a5ce3bd631738bf5885ce3fd63e738eb58b9ce16d636738fb5899ce11d63a738ffd8a9ce2df6327385fd889ce2d0e3c7391c08b1ce72c60c6c9a39c58d448e71f1f1c39ce8cc50e709511839cf34c40e708011fd9c25845f6708211bd9cc2cc4f673ab31dd9c31b4576725b319d9c75ac68a123b38b368f6ce11fa2db386218d6ce2b3a1f9892d9c58d473671eeb14d9c7d6c63671ffb10d9ca2cc7d6717111759c77ac6d670b6b1359c5bec10593ab384fd8aace17f632b38eb588ace3ed63cb38f758b2ce3eb634b38ffd892ce2fd638b38b888a2ce2f422fd29859c26d441671de11f99c5abc5e670a391b99c22a44e6716251d99cdcd456670c811999c5ffc46670b211e99c5ba45a6715f31a99c78cc4a6716b31c99c342c52671e8b1899c2aac42671fc11f19c5d645c6715f91b19c21544c6709230ffe4e8ce45a62a3384b08c8ce786622338f168be52786708011619c8fd468671eeb1219c7d6c70671ffb1419ccb4c606717111019c5e847fa73ed317e9c59b46fa7081113e9c298477a7165915e9c5f3c67a70cc511e9c58e47ba709c916e9cd2b46ba708e912e9c7ca473a727ad14e9c2f6463a70d1d10e9c580c12393ed38fa08bb4e2dc236d38b5789b4e14723ad384548ab4e2c4a2f349969c58d459a522d38b1a8f34e16222cd38ef58d34e2fd624d385b58e34e3ed628d38b7d8c34e17f624129069c2c447ea71f6b0bf54bd4e13863753864a89d4e76ca1e629da9c5b8c56a717ff19a9c7ffc46a716351ea9cb94c5aa71eff1aa9c344c4aa7)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x24969a4bc794c3d25249784008e25e2dc6289797f38c25e762e2097968b8fc5e168a2f178ba28dc5e3dde271784c28ed1a762f16e3158bc2b34662f1fef118bc31b47a2f098514f34b45e68ca3517955d8945e55ce39178fb28a45e130a311784228ed4a422f1f791f0bcc85c5c2f0b571b0bc347c4c2f1f5f1d0bc277c542f2fe71c0b4c85e5cce221791738f05e5fce2c1785b78d05e11de24178b378e05e3f4628179a328c05e5576201795738ff9e3eca2dc297f3c5b8c6fcf163513f3c2e1477cf29e715f3c21b467cf0c6d11f3c5b347bcf3ee716f3c55c46bcf0b1312f3cd99c73cf36b3049d4a79e100231e78efd8879e468e0bfa9f73cab9c5dcf31cb1b73c31b44dcf16091d73c8e2478d12ae794428a99a65cf1e53050a48b9e10023ce78b718b39e3d2234e784c88939e2b2238e78fb88a39e11e230e7841b8839e14ae3f6785c28bd9e19623767860d89d9e14363b678b0d8ad9e3ad6336785b588d9e2ed63d6785238b59e2bb635678efd8959e10da396786368a59e540e31678b718859e3ca63e678429855e25ccf09b911334d99e2dc6266785a28e99e2e8a0a149533cd19464cf2f050f784899e10023c678b718b19e3f46346798538919e169a386785668a19e2d9a306785d38819e3dae3fa784878be9e14fe37a78ebf89e9e18da3ba784fd8ae9e3bf633a785fd88e9e3ad63da78bb58b69e3ed635a78ffd8969e2c3639a78bf58a69e2e2231a784e18869e514e3ea78b1f8ba9e2f1a36a7864a89a9e14823aa785308aa9e2d6232a78f1788a9e2c1a3ca78bc28b29e455634a78fa78929e2b9a38a794c38af72514f23811b4a4c29e5e4e20a78ecb8fc9e3bee2b269793cb71c6e4f23271393cac9c764f179f148a4ac9e557633279a328c61a464f08011e93c7a445a4f09911a93c7dc44a4f08371c93c2e04524f09711893c75c4424f1f971f13c5e145c4f26891b13c5ac44c4f0c1b1d13c286c544f161b1913c786c444f1d6b1e13c2dac584f176b1a13c7dac484f1eeb1c13c7fec504f0a471813c28ec404f0beb1fe3c34ec5f8f0a5b1be3c83c44f8f33051de3cb514578f0b1119e3c2854478f17e91ee3c7b6410212dc784008d71e2dc625c78bb48e71e760e29c792a38c71e618e21c78f488fb1e13222ec78fb88db1e11ae26c7841b8eb1e70aa2ac784588cb1e183622c78b0d8f31e3ad62cc78bb58d31e148e24c78efd8e31e190e28c79b48821b2618f31871063c20047e8f16e317a3c2d146e8f174513a3cee2c768f0a1515a3c34ec668f0b3b11a3c5dac7a8f1f6b16a3c586c6a8f17eb16184951e100239478b718a51e4b0e314785a28851e2e8a3e478fa28b91e164e36478f2b8991e2aae3a478bcf8a91e2cbe324785b88891e77163c47850a8b11e3c763447869d8911e167638478eb58a11e2ed630478fb58811e3dd63f878fad8be1e3ff637878b0d89e1e2fd63b8785588ae1e2e223387858888e1e12a23d8784b08b61e1042358798598a2ca4b0f31871cc3c7a0410012987953d82b8a630f2a8710c3c21b47d0f09fb1743c75ac6d0f0d1b1343c7bc4750f3f2d16894aa1e710e3287863688a1e13f63c878eb58b21e1a3634878f788921e2d122d129c43c9944510f21511843cdc1c410f1ef11f83ca2145e0f1f651dc54dc1e2d1227078ac48dcb2760f1e711583c25c4660f15711183c27c47a0f31cb1683c21b46a0f0c6d1283c7824720f17cd1483cf81c620f16e31083cd81c59753e078b718b81e440e360793288981e2da63a0790a88ab42540f092d0f494c81e13862bfa9103c7ffc780f2abb1603c239c680f0c171203c245c700f1f171403c325c600f0ac71003c93ec7ff7092d17fdccfec6ff709cd13fdc270c77f7178d15fdc3254437533fb857188fee2dc63dfb8fff8b7ee18da35fb84fd897ee2bf639fb85fd8a7ee3ad631fb85b5887ee3ed63efb8ffd8bbee148e36fb8ba389bee150e3afb8f498abee132632fb996588bee2bce3cfb84e18b3ee2f1a34fb864a8e9ea49f7086d1c7dc27ec51f715fb187dc2fec41f71d6b1fbdc2dac5ef71f6b1bbdc7fec4ef70a471dbdc231c56f7174719bdc2a1c46f70ae31ebdc5b8c5af71fff1abdc270c4af7178d1cbdc325452f721bb18bdc273442f715cd1f3dca1ec5cf71e931b3dccb2c4cf715e71d3dcaf7454f715f3193dc5fcc44f71e331e3dc22cc58f717ab1a3dc76ac48f716131c3dc574c2ac5287b85368c1ee2cda207b85718feee1aa62fbb8b098deee2f5627bb84358eeee3c662bbb8b998ceee135623bb84158f6ee3cc62dbb85118d6ee164625bb8f698e6ee13da29bb86018c6ee1a3a091c90ddcde2c45553ebb8fff8baee14be36bb8ff389aee2e3e3abb86a68aaee639632bb843688aee18da3cbb8be688d6a5977166d1a5dc7ffc49773bdb1c5dc7c5c51770a97185dc585c4177293b1f9dc21b45e7709fb1b9dc77ec4e770bfb1d9dc75ac5677176b199dc7dac46771ffb1e9dc2eec5a770a871a9dc8e044a7708431c9dce4c41885293b8b718c4ee5076213b86368f8ee13f62e3b85fd8d8ee3ad6263b8fb58e8ee3ff62a3b85838c8ee148e223b85438f0ee47022c3b84218d0ee5a8a243b86698e0ee5ec61e92941dc30246077092d101dcc6447fb7176b17edc586c6fb70bbb13edc301c56e53bdb98e58af6e10da33db863688f6e2f9a3ddb90ed8b76e63b635db94ed8976e7db639db8abf88d6a53b70a4311ad4c76e3c6e235a90edc2d9c46b53edb84368bb6e18da36db861689b6e139a3adb86048ab6e2c1232db8be688b6e44363cdb99ad8b36e46b634db8f9f8936e138638db8b888a36e17d630db8bb58836e7c623f5b8b0d8bd6e1162375b8b0689d6e111a3b5b91558ad6e112a17d499adce56c46b726511eadcd1445ab721511aadc75ac4ab70d1b1af04e56e1002295b8b368c56e3fda215b8f9f8f96e13862e5b9a288d96e2e22265b8eb58e96e3bd62a5b85f58c96e5a82225b8ecd8f16e3eb62c5b85b58d16e2ed6245b8edf8e16e7c62285b85ad8c16e2c36205b84588fe6e12a2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x241f848e8e07e5202281f847e87e0a603f1dc9100fc7ba47fdf156517f7c7b0c6fdf156313f7cdcdc13553bef85528afbe13c21fd899f7c29b447df24ef1ef7c27b45bdf1dc91af7c8d3c4bdf1ee91cf7c7fec53df0c0718f7c28e443df1d6b1f77c5dac5ddf1daf1b77c57ac4ddf171b1d77c7bc455df08491977c278445df0a6106884f3be3d622cef84158d3be5b9e34a09277c217471df384f1477c76bc61df09031077c340c7edf0abf17b7c9ebc6edf09a913b7c2ba476df1ec915b7c8dbc66df334f0f1f48dbe5cde3d6f8ffd8b5be180e356f8eb5895be2ed6396f8af58a5be2e36316f8f78885be10923e6f84f082c425cdf166d1b37c24744cdf23811d37c23f454df0a611937ca1bc44df0c431e37c579458df29011a37c296448df0a471c37c75ac3ab5286f8f838c1be2d0e206f8eb58febe11d62faf9ea88debe3fd6091093d7c993c775f0c8115d7c78fc675f0b3311d7c5ccc7b5f097316d7cd4046b5f0d0912d7c7bc4735f0d1b14d7c5c6c635f089b10d7c75ac7d5f176b1757c23ac6d5f1f071357c301c755f0d471557c8e04719d32af853688abe2cda3caf84f88b2be149234af9abb892be125e38af8b308a2be4f1e30af9ec7882be596e3f2f94678bcbe3c7e372f91c089cbe6f9e3b2f9a508acbe4e6e332f91a788cbe13da3d2f842e8b4be123a352f847e894be1902392f8b198a4be1666312f8f19884be2e663e2f8fd98b8be1356362f84b9898be6a023a2f8bc48a8be1a62322f9217888be13a63c2f9c178b0be15d2342f84ae8258a485f28b706214e0be3b7215629417c78cc605f0d331017c7c2c7f9f0a8b17e7c2ae4177137cf8f5889f3e14da3bcf939b8af3e469e33cf9ce788f3e13da3dcf84158b73e5c1e35cf8b998973e2f1221c49ce7c59b4539f085d18e7c26a4439f384f1f67c24745d9f0ae91b67c76bc4d9f08fd1d67c7b24559f2eb71967c756c459f0b5b1e67c75ac599f0b6b1a67c291c499f08871c67ca404556d28cf98a78c33e4e6e20cf91a78fd3e7eee2f4f8b748dd3e1472274f8ed78ed3e1a062b4f855f8cd3e3eea2c8e91a7c59b47a9f0d1d16a7c77246a9f091d12a7c7ba4729f160314a7c28e43b5d314f8b368853e409e3e4f93278b93e123a364f868e8c13a4c9f37371d27c57cc549f084b1927ce13c449f1daf1e27c340c589f0abf1a27c7dd4489f1d950aea4e13e1472284f855485ba2609f3dd105364813e10ba3f8f85018be3e79ee378f8fba82afa4f1f17751dc7c2bd4571f09f519c7c2afc471f268f0f1f4f63e6b1e2d8f97708a4026b1f2cb712c7c5c44731f1feb14c7c23ac631f168710c7c7e0c7d1f08431747c8e046d1f388f0f1f49a3e591e3a8f9e7b8aa3e1902328f8eca88a3e2c663c8f96f085752591f25d51a47c212c491f3e770b254e23e14da288f8b368c23e12fa208f8b4e8fc3e123a2f0f842e8dc3e3eba270f91fb8ec3e4e6e2b0f96078cc3e12ca230f8ab28f43e5c1e2d0f84f68d43e3d86250f8ee48e43e152a290f8ab18c43e153a210f8ad58f83e1a661e2a9707c5f2c6c1f082b1307c78cc741f17331507c7ecc641f09731107c24c4781f0d511a804b03e14da340f983b8903e2dd2380f8ee48a03e3b82300f84f68803e2f963ff784158bfde3c6637f78b9989fde3f663bf784b98afde126233f78bc48d40247ef0a6d1efbcf3dc5bef1f751afbc2afc4bef2ef71cfbc778453ef1daf18fbc28e443ef30771f7bc77247ba12ef78b1a8dbde1a2226f78af58ebde3ad62af78fdd8cbde14f622f7851a875d279ef0a6d167bc320469ef1633127bc32cc71ef1e33147bc2acc61ef084b107bc28ac7f153f7785368bdde13523777865489dde13da3b778ed78adde2f963377868188dde3c663d77855f8b5de109628769abbc58e44aef09c91cbbcdadc52ef1ee918bbc57cc42ef17f31f3bc78cc5cef08b31b3bc59cc4cef0c73121b4e9de198a3876953bc5e8464ef1661113bc24bc78ef0cc5163bc58e468ef09c9123bcf9143dd1387784e48266250ef1f7512ea4c1de3dd2207785368fede2be62fb78ef98dede3c6627b786998eede2f962bb78f158cede13da23b78f618f6de152a0a9c96dbc58d46b6f092f12dbc7bf4736f163914dbc2724636f099310dbc7ba47d6f09c314c34bade2f8a0a589b5bc58e44d6f09c91f9b4eade1a420c80955bc5b8c656f3c4d115bc240c3d253cb79c98859b2596f24690ffd4d2de2f1224b784988e2de1aa20c80945bc5a1c616f08eb105bc7fac4c613f378f748bcde2be637378f198855a4e6f15f31d9bc5fcc566f1e33199bc22cc466f16331e9bc59cc5a6f0c731a1b4d4de15c6253786628e4de2c72293784e48c4de3dd221378af98f8de3be62e378f198d8de1a6626378f858e8de2f562a3785458c8de157222378b098f0de158617b8961bc31841a2134378640890de6a02383786a88a0de2f120930981bc328c3d252037916b8ff5e139a2fd786048df5e2c1227d79ce88ef5e68ca2bd78b888cf5e119e23d78af58f75e17d62dd78eb58d75e2ed625d79d988e75e2c3629d78f1f8c75e2d6221d784c28fb5e4ff6081e976bc59b46daf0843136bc7e0c75af1ed3156bc5a7465af15a3048e48b5e650a3cd78b728b35e18a234d786308efc249af0ae31c6bc5b8c51af0825186bc5f1441af1e931fabc24bc5eaf0d531babc58e44eaf09c91dabc7ba456af15f319abc5fcc46af1e331eabc22cc5aaf17ab1aabc76ac4aaf16131cabc774c52af0ac318abc5e342ac521578b19832027caf2a57172bc8a5c6caf1fd7132bc2e7c74af0c7f1f4b4a95e2dc632578eee8895e572e3c578b788b15e168a34578ba28915e2aae38578bcf8a15e2ae2305797f38815e10023f97948a8be5e2ed237979da389e5e130a3b9784228ee2a572f16e319cbc865c472f0acd1ecbc5b345b2f0c6d1acbca79c4b2f17851ccbc7d3c532f163d18cbcda542c7d2197974b8fa5e5fce2d16974bc20046d2f1e91134bc2644752f0837154bc22c4652f32c70b7148a5e10023c97908b8b25e3d02) (ReplayFast.packedGroup 6 0x43c1a2a09f706e6825dc18f389b7066ed24dc1901b9d706596e55c1be6099706d38245c18b439e70611d659c18ff589112d383166d24e0d3d04e383084328e0c7e0cc383238120e0c25f4fd83169d2f60c78fcdd83091d2760c2174ed834d412b60c24bccd8317c52360c33f4f58317112d60c77acd5830b6b2560c5bece58316352960c3144c5831fcd1df850b0615020800be60c8da4b983166d3660c5b8c99834f413a60c5c44a98315eb3260c77ac89831d6b3c60c2dacb1830a473460c2d6c918336b73860c24bca18339553060c59b481830b5d3fa0c320cbe83091d37a0c56745d6d4f41953b9dd062cc25741849799d066abe474185be8fadaf68309cd2da0c270cd6830c9525a0c5834455573419bbf94d063ad663418af590d067e027d419b5b824baba830d4736a0c23ac11354d418b1c9d50613923076aaa0c207cca830985050a51506a3027941a2209650614da69418571925066efe71418eb5945062bd661418b88905062f427e419f8097906125e6e418662939062c72764184e4959066abe66418af9919063be67a419a56969063c666a41869992906195272418685949062f9662418bd5909063c167c41957f9710613326c4185be931063afa74418b09951063bfa09ecb220c28e45f3144418f389e106596e5841bec09a1063c7e48418b369c1062c6a50419c34981063ad6404185239fe06f3025f8194809be0618c24f8186289de062e225781926b99e063bd647819df89ee0616d65b819ce89ae062df64b8186839ce063f0653818b4e98e065b6e4381867e87f32fb0323812ec0de604db031d6b26c0c57aceb031f072ac0c5c44cb03178322c0c25f454ed79818523966065202698186309260610867181919e85c42a303166d30c0c27f4830352013f40c79c4bd0309f13740cb2dc9d0377013b40cd57cad0321bf3340c24bc8d031daf3d40c5984b50317c53540c580c95030d033940c2474a5030abf3140c23f4850344813e40c5c44b90315eb3640c7fac99031d6b3a40c23aca9030a473240c5a1c719d44818b369e2064702588185419a2062b3a48818f1f9c2065d6e508195659820616b64081840f9fc0616d65f0184c29bc063e4a4f01849d82852ee031eb12b80c59b4ce0315f32380c7fccf6031e332d80c2accd60316732580c342ce6031e4b2980c59c4c60356012180c2474fa03166d2e80c3184da030c512680c5c44ea0315eb2a80c77acca031feb2280c75acf2030b6b2c80c23acd2030a472480c2bace20316872880ca404c20320372080dd804fc030abf2f00cb514dc03099d2700c56742e817601943b8f492ac0316033300c280c8c031daf3d00c2afcb4030a393500c32a494030b613900c34942eb152019a3f988062be642018ef99f0063c665c0186999b0062ce64c0184059d0061a1654018be5990062f5644018f059e0065afe580184979a006198a48018b1c9c006139250019bff98006180e40018bb58fffe2e362fff8f238edfa6fff1eb113ffc29b477ff166d15ffcebfc67ff09ed11ffc34747bff1d7d16ffc24746bff0c9912ffc266473ff0a0314ffc306463ff1fa110ffc2afc7dff0ca9177fc2d846dff1759137fc34942ce13aff84d48abfe15c632ff9bbf88bfe3ad63cff8af58b3fe162234ff8b88893fe12c238ff8bd08a3fe695a30ff84cc883fe2eb23f7f85be8bdfe164a16129bbfc346c4eff0a471dbfca99c56ff290119bfc7d9446ff08451ebfc26145ca52d7f8b368d5fe3c32257f9f5f8e5fe1032297f933f8c5fe123a217f847e8f9fe7e022e7f85308d9fe1652333e933fc580c74ff0a03153fc76bc64ff0abf113fc28e478ff0ca9163fc2d843ab1347f8536891fe2cda387f9aaf8a1fe125e307f935f881fe7d7e3fbf91a78befe13da37bf8be589efe3c663bbf84258aefe437e33bf8ed788efe2c063dbf84818b6fe1a0635bf848e896fe157e39bf943b8a6fe3c7e31bf859488dba437f0a3916cc4fafe3ff62ebf8eb58dafe2bd63f00935fc2174757f384f155fc26a4657f1daf115fc2ba4797f1ec9165fcbcfc697f1ffb125fc301c717f1d6b145fc5dac617f15eb105fc5c6c7e7f3e6f0f784bcfe2cda373f848e89cfe11fa3b3f85308acfe2e22333f8af588cfe3bd63d3f8eb58b4fe16d6353f868d894fe16b6393f95338a4fe2dca0a58989fc29b4427f32af1f1fce57c5c7f0ac51b1fc2e444c7f1f891d1fc34c4547f1fb3191fc21cc447f0c731e1fc78cc587f0d331a1fc22cc487f16331c1fc7c2c507f17cb181fc2a2c407f17f31fefc592c5fbf355f1befc24bc4fbf3adf1defcb37c57bf0c8119efcdd7c47bf234f1eefc27b45bbf085d1aefce13c4bbf09a91cefc76bc53bf0ae918efc240c43bf0d031f6fc7b245dbf2e6f1b6fc2afc4dbf28770f1f4eb7e2eea2adf857a8cb7e13ea22df855f8f37e406a1e3e966fc320469bf0a6d126fcdd7c71bf299f146fc27b461bf1dc9106fc2ba47ebf0bb917afc5aa41571375f8ffd89d7e180e3b5f8eb58ad7e2ed6335f8af588d7e2e363d5f8f788b57e10923f009aafc58e44abf09c90f744e57e14da295f9abb8c57e4f1e215f939b8f97e125e2e5f9e778d97e67de265f998f8e97e50be2a5f84f68c97e709e225f94cf8f17e3b5e2c5f8ffd8d17e180e245f8eb58e17e2ed636ee942fc772460bf1ee9102fc2ba47f3f096517cfc31946f3f16a913cfc7704773f093115cfc7ecc673f087311cfc78cc7b3f0d3316cfc7c2c6b3f0a8b12cfc2ae4733f1dc30bdc4a67e2cda319f842e8867e709e3e9f84d48ba7e123a369f8ed789a7e15d23a9f847e8aa7e3d92329f978f88a7e3ad63c9f868d8b27e148e349f8f788927e5202389f85308a27e1092309f84f08827e3f063f1f919e834425e3f1d5b1b8fc7c1c4e3f1f831d8fc5794563f0a61052c4cc7e14da231f8b368f47e603e2d1f84f68d47e10ba251f86408e47e1666291f8b998c47e12e6211f9a808f87e1a122e1f8f788d87e1a36261f8b8d8e87e11362a1f8eb58c87e2ed6221f84758f07e3e0e2c1f86038d07e1a8e))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4cd185b59d3462ed654d1868399346190e44d18f7e82e0af1a317cb2c68ded44d1a31e330fd9523462ede70d18b8293142a1a335c5053658346120a40d18b1e9cd42fea31eb12fa8c5c84dea3575127a8c59c4eea30b51141b55d463f126751849891d463ea20c80bda8cf3bcb6a31f8935a8c2e441a614b5186518238ae6a30ae329a8db144c6a30b2121a8c3204faa316332ea8c2cccdaa30cb326a8c78cceaa317332aa8c2acccaa309ab22a8c21acf2a30a2b2828565462cda69518ffd92546dca27151913894546123a6151b2489054611467e518b589794610125d90b728c59b49ca31ffb3b28cf9548ca15651860d999462ca216b0a328c59b4f4a30d1b2d28c7fecd4a308c72528c7bc4e4a322712928c2474c4a364912128c228cf8a30ab12e28c5a243da56c51ba2882b8a98a368110bb75d146ac4254519d6f99146109644518b259e1463c66585184599a1462f9648518bd59c1463b565051b7c88584ac0a316392028c7ba4ff2316e92fc8c57244f596f91853693e463ba6779184b195e462ac6679185918e9c28f23166d3dc8c58d4b7231fbb35c8c29ec97231ffb39c8c28d4a723097531c8c7954123943918fb59f6462fd61710aec8c2854db2374a127885364610c216b4bac8c7584ab230ad130c8596462ed6171aa2c8c3114f32308312cc8c2e14771569918fba8315293230d1b38c8c231ca32342110f78586462c6641918b599fa4619025e9185ca8f1c2dd23086b2748c5ccc166576918bff95a462c6666918ba591a4615567a91864096a4610066a9185ca821d2952316b13948cb214a5230c1b3148c586c852316113e48c75acb923176b3648c796c99230d3b3a48c5864a9230ad9050a592462cda4491860d9e246123658918eb59a24611d648918ffd9c246188e5091848e98246114608e2a048c2ca410b17f118ec497c463d1a6f1185708f3629e230c073b88c7e1cae232271047159c46b62216e2a388c5dacf623171b199e56c4644e26b11847192c4611a60b82b988c3224ec21531185ad98c4616d64311850d85ac2fa2308012e88c25042d616d118b518238a9a230a393a88c22a42dd15511853699446198a45118b1c9e446139259119aaf9a446519649119a569c4463fe651118b9a9844615664111a3089f8463c965e1184f69b8463b2a3580a708c774415617611853085842ac231ef13308c2744156146118be59e84614565a118f199a84615664a1184259c846196652119ac098846172a0c80a108c2ab43da57c118b719704616366c11844d9304616d6741184759504611b6641186a3910462fb278118b5287a4ab0230aad0ec45a046627e4811863b9c0463c925011a1e0980462eea4011857a9ff8613ea5fe1855f9bf863c7e4fe1ade09df866abe57e1849799f86ac4247e19d6f9ef8610965be186259af862c964be18f199cf861a6653e1845998f862f9643e18bd59f7862b665de186a59b7863c564de18ed59d786e4c255e1b220997863b5e45e185309e786a1c259e1a4f09a7862bca7c20a4f0c2b8ce3c316e328f0d2d84c3c3176520f0c7f14fdc342e12f70c75acddc30d1b2770c7d6cedc30a472b70c7bc4cdc31e932370c2784f5c30d532d70c240cd5c31fd92570c584ce5c31f292970c5ba4c5c31565387050b8615c67ce18b71973862bd66ce18b089338613c274e18f7895386113664e18475913861a8e78e18f49963861aa668e18b09923863ba670e185618558aa1c35b613070c75ac81c315eb3fb0d3d84bec31ef137b0c27842c214f618b8d9dd86113657618bb599d8611d6476186039ed861a8e54a0adb0c7fecd6c30a472a5052d868ac273618ead94d8616b663618eb590d8616d67d61868d975863bd66d618f78935862c22756184f0955863b5e656190df832028ac30a593cb0c7b24b2c31ee934b0c2ba492c30a3938b0c7ca4a2c31daf30b0d698482c31d6b3f30c346cbcc31f5b3730c7fec9cc31ef13b30c2a94acc309e13330c7f648cc3234f3d30cfddc19015a618af59a9863c764a61bf1085842e4c31e712930c27c4c4c316612130c5f14f8c37c212e30d5684d8c30a6d2630c7ffce8c31ffb2a30c201cc8c31d6b2230c2dacf0c30ceb2c30c57acd0c30c9b2430c756ce0c31e3b2830c27acc0c316112030c3204ff4308612fd0c7d04df43081127d0c3144ef4309092bd0c2734cf4343a123d0c25f4f7431eb52dd0c2254d7430a9525d0c5d04e74309ed29d0c7b24c74309a9057450e8614b27da1862c976863d926da1856c9368615d275a18b5495502ab43572132d0d52848b432acb3cd0c207cb343098534d0c774493435aa138d0c75aca3431e5b30d0d2a84834316113f50c77acbd4317eb3750c2dac9d431f6b3b50c2d6cad430b3b3350c31648d430a153d50c7c942c315aa1860d9aa8618a21f30a550c7bace5430c812950c7d04c54308112150c3144f9431f252e50c7cc4d9430a152650c586ce943176b069d5528614da64a18b369128615c678a18b719628612fa68a1847e9228619fa70a1848e942863d2660a1842e902861aa67f2184f697c862c266f218ee493c86152a77218ae182a72ae430a6d3390c59b48e431fff3d90c291cb64316473590c75ac96430b6b3990c57aca6430c9b3190c756c86431e3b3e90c27acba4316113690c32049a4308613a90c7d04aa4308113290c31448a4309093c90c2734b2437e213490c25f4924308fd3890c7ad4a243091d3090c2a548243085d04f65f88618b25e21856c9b886142a4e2195659d886130a081eab10c29b4cc4316332310c32ccf4431e332d10c2accd443084b2510c28ace4431dd52910c5754c4430a952110c765413d97c218572970862fca6c21948093086130674218523950862c8e64218f2391086128e78218eb59608616d668218bb5920863ed670219565940862bd660218ead9008617b67fc18b6d97f062ab66fc1840f93f062c2277c1862c95f062d7267c18b0c91f0611b27bc18ee885fe2b78315f335e0c7fcc97831e3339e0c2acca783163331e0c792c75bd) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x794931a4c31dc869316293ea4c5dbcba931f0536a4c25049a937d093aa4c5d94aa93080132a4c5dbc8a9309412f245e5261002594985429a5268582494984089c52617b251498b1498526128241498bb29f9262ede5e49bda082422dc932bb50640539262baa7649856a95926756e6649854a8b9f28c93645105715e9262cc20c58ad24c31842c216a498f688f792949308013924c5a0ca49320f13124c2cf484931ffb3e24c201cb8930c073624c75ac98930b6b3a24c5daca8931f9b3224c78ec88931e9b3c24c2e6cb09308db3424c331c9093171b3824c256ca0930a153024c571480931dc53fc4c2864bf131ef137c4c2a049f1316293bc4c57a4af136b8933c4c26248f1309e13dc4c7b4cb7131da305b45ae262fb24b8985b49ce26b02253898b4498e2617f21ed2a1c4c26e4fb1379092ec4c7a0cdb13168326c4c83c4eb130cbd2ac4c7feccb13080722c4c301cf3131d6b2cc4c2dacd313176b24c4c7c14e3130ceb28c4c57acc3130c1b20c4c7e6cfd131d5b2f44c30ecdd131e3b2744c7ceced1309eb2b44c236ccd13171b2344c256cf5130a152d44d7224d51317c52544c7bc4e51376112944c3044c51309e12144c5864f9130c29042c5722610026c89849793226184a7489850c952263ce26489850491226101278898b0896226fa126889863b922268112708984f49422617b26089854082042811308013f84c57a4be130c213784c20449e1308693b84c5d04ae13081f3384c22548e134c713d84d4bc4b6137a713584c7b0c96131d7d3984c2f24a6133ab73184c2a74861331dd0b195f42610025d098b1a9b4263e624d0984109d4261022550985ec9942613d245098f4a85d02f2131f053484564261166164ab484d67c492130c773884dc024a21351b13084d782482130a153f04c24a4a8615e09bdd89b82610024e098b369d8263f365609842d9982618b64609852d9e8263ad65a0985b59a8262ed64a098fb59c8263dd652098575988261476420985f59f026190e5c098f0d9b026184a4c098f389d026141254098404990262c2244098f989e0261042580984089a02612524809848196ec2e01316e32804de7c4c0130a292004c23f4ffe31fe92ff8d50c4dfe31f9b27f8c216cefe30c5b2bf8c2854cfe31d6b23f8c2dacf7e3176b2df8c5f14d7e30d1b25f8c5a6ce7e31e5b29f8c2d6cc7e30beb21f8c321cfbe31ef12ef8c2e0cdbe3731126f8c240cebe30cd32af8c5864cbe31d8922f8c304410b179f1a9b8859b2b3e34b7134f8c347493e35b7138f8d4bc4a3e3081f30f8d3bc483e34af13f78c2854bde31e3b3778ccca41a754ef184819dbc610d256f18bf499bc63f3646f18eb59ebc63cb65af18fad9abc614320bd8a578c76bce5e37cf13dd854bc698e262f1973e90bc6756e7a70be78c2004b9e31f9b3678c216c99e30c5b3a78c75aca9e30b6b3278c5dac89e31eeb3c78c336cb1e31ddb3478c28ec91e30beb3878c5ae4a1e30c253078c79c481e309f13fb8c2824bee3161137b8c20449ee30c213bb8c2084aee317f933b8c207c8ee32e7d3db8ceadc90e15b7185149adc611fa4bb0a5b8c59b4e6e351b129b8dc6c4c6e30a1521b8c5f14fae375712eb8c300cdae3091d26b8d66c43ff575718b36955c6185265718ff4915c63f367971862d965c63ad669718bb5925c61a3671718ffd945c6118e617185f5905c6190e7e718f78979c6123a6e7185c1939c6173276718b08959c6131266718ad187b4a8ce3159517945e9c63d625a71ab109a9c6aea24a7186409c9c6172a52718fa8989c62baa427184989f1c610965c718bc49b1c63c662e94a638c2b8ce8e31fb32a38c29ccc8e31e332238c2accf0e317cb2c38c5eacd0e30bab2828521c614da70719e77941c613da60718640901c63b2a7fb185fe97ec617526fb1859193ec62baa77b18eae95ec6109667b18f19834aa8f6308b306395eec612521fe8add8c2e0cd7630b9d0ba052ec63fd273b18fcd94ec610b663b1862d90ec63ad67db185b5976c62ed66db18f2d936c616b675b18643956c6170665b18481916c62c3279b1853082162b3631d6b34d8c7e6c93630c290ff45c6c618525430a8d8c2004c363166d20d8c58d4fd6346312f58c7fa4dd6317e92758dfcc4ed631d6b2b58c7baccd631ffb2358c231cf563091d2d58c2a04d56316412558c300ce56309dd2958c29a4c56368312158c7b4cf9630a152e58da2c4d96308112658c5844e9631deb2a58c7facc9630b6b2258c23acf1630d072c58c5a1c89a168b18f38922c6131270b18612942c62c2260b1851d902c616d61deabf98c2004be63166d3798c58d49e6315eb3b98c30ecae631e3b3398c241c8e631f073d98c2854b6631efd3598c2a04966316413998c3094a6630b833198c584486631e713e98c240cba630c033698c20449a63091d3a98c27acaa630b6b0403594c615c645318be59e4c6105659318f199a4c62e66493186799c4c62c16513184b9984c61816413184359f8c62f925e319a809b8c62c264e318fd09d8c616fa77d0ab18d18c4cc6316290ff4518c62cda7a318b1a968c63f366a31842d928c618b672318eb5948c616d662318bb5908c63ff67c318683970c6190e5fd0b618c5714986308293a18c2854a8630d3b3218c5dac88630c5b0ff45e0c65a220d3aac18c2544140968318b1a920c612767031859d940c616d660318fb5900c61a0e7fd1854391342bfa31efd37e8c24749fa30c0305c15df46133257d18f4c99f4618720c18a3e8c5da4f7a360d12de8c29b4d7a30ae325e8c58f4e7a30c8529e8deb44c7a3562121e8d2344fba35bc12ee8ceb7cdba309b926e8c212ceba30c4b2ae8c592ccba32d0922e8c78ccf3a30d332ce8c22ccd3a316ab24e8c5eace3a30af328e8c76acc3a3161320e8c774cfda309632f68c558cdda31f232768c230ceda3095d2b68c5ba4cda30ae92368c58e43f917ad1857196b4677a26ad18b1992b46166672d18f1994b462e6637dcb168c58e485a315c90f745f3462c6a5cd18bc39b3463f0e) (ReplayFast.packedGroup 6 0x76598ffd95966148e665994809196694b27a598bff969663efe6a599078823fa94b31629362c5c966194a52598411989663d721578a12cc5ffcf8b30a7f2e2cc83c43cfd6c598b36931662ffe74598b1a95166b4326459907891166123a78598eff9616612ce6859861b921662d1e70598fcf9416610be60598eef901662cfe7f998f3f97e662dfe6f99867793e6610ba77998b9e95e6616ba67998bae91e663eba7b99851a96e66167e6b998f8292e662f1a73998bff94e66ae3263998f3890e6613e27d99b4cc97666b3326d9984df93666fd3275998f3b956663c9a65998400916662c827999964285842b3330cf50eba5a6662ffe4999a14c9c6663cee5199bf4c98666137e4199867a9e2a2fd330a6d2f4cc2b8cdd331f75274cd64a4ed3327ef2b4ccd284cd3309ed234cc7b0cf53315632d4cc574cd5331dd3254cc584ce533086b294cc5cccc5330b33064050a666b327c99867a9726618226c99a0e493266143674998b0d9526616d664998bb59126615367899869d96266be3268998bb292266100270998540942661282609984089026612127f198b528c642be330801378cc28549e3317c53b8cc2864a1115719840099c662ffe47198f789ec661a125b1986149ac662c824b1985979cc66198a5319ae8c98c661912431984c48bee2fa3317330435574662c226d198bf5934663ed6751985fd954662ffe6519bf0c91466a23279198eba96466137e69198fba924668ad271198696821b2a23315ad308cc26b482330bf506465f866ec325e198bba9b8668ad24e19869685eb2ec3317ff2b0cc75d4cc330c6d230cc26fcf4331f7522b45686610026a198b36928662dc672198bff948662cfa62198f7f908662bea7c198fc1970662d0e6c198475930663fd63e80ba0cc5ffca8330ceb320cc57ac88330c1b3c0cc326cb0331d5b340cc30ec90331e3b380cc7ceca03309fb300cc581c80331f073ff4d5fa4bfd31eff37f4c7dfc9fd30a333bf4c57d442a157e9840099fa62ffe47e9bdd49efa616e25be986849afa63ce24be98b149cfa6aed253e98bbf98fa611fe43e9867f9f7a63f4e5de98aeb9b7a62e1e4de98f4f9d7a615be55e985df997a62ede45e984de9e7a641e259e98f1f9a7a6100e49e986039c7a6140e51e98f82987a616d641e98bb59fba63ed65ee985ed9bba612b64ee98f239dba63db656e9948099ba62d7246e9ad349eba610025ae9850a9aba68d524ae98b089cba62e2252e984b098ba6191242e984f09f3a62bc25ce9a9449b3a62eea4ce98bfc9d3a63b5e54e9855f993a6184a44e9840f9e3a6128258e984c99a3a63e6248e9863b9c3a6189a50e9b6e4983a61a4240e985ca9fda63ea25f698ad49bda6f4e24f698fe09dda6687a1fb2abb4c5ffcced36a6923b4c5634f6d376692db4c2314d6d346a925b4c5c44e6d3177529b4c57d4c6d31ef521b4c259cfad30c372eb4c5a3cdad31f9f26b4c777cead3167f2ab4c33bccad30b3f22b4c5ffcf2d31f052cb4c7934d2d31e7724b4c3254e2d31f9128b4c270cc2d331a920b4c21e4fcd33ab72f34c2a2cdcd336f10eea539a68ce250a8bb34c2004acd37a693334c28548cd31dad1f405e9a610025a698f4498722d4d308012534dfea4e4d316412934c59b4c4d316112134c5c44f8d30c892e34c7a24d8d309892634c5784e8d315f52a34c7bd4c8d30a152234ca404f0d30c332c34c591cd0d315bd2434c2dace0d3175d2834c7a6cc0d30abb2034c7decfe217fa98b7197ea62bca6fa9a35493ea62c2277a984c495ea62f5a67a98f2991ea618520c24bdd4c5ffcb7536ec935d4c77fc9753096739d4c30dca753168f31d4c7e7c8753085f3ed4c777cbb53167f36d4c79fc9b5316ff3ad4c23fcab534e2932d4c27c48b5349a93cd4c2cfcb353178d33545a6a614a216b0a4d4c59b4e3531ef528d4c5cf4c353171120d4c2474fd5316092f54c301cdd53176b2754c791ced5329012b54c293418d966a98eaa9eaa28d53164104005eaa62ffe5aa98fd19aaa62b7a4aa9842e9caa6a95252a98f8298aa6160a42a985429f2a619de5ca9860f9b2a63cee4ca985289d2a63ba21f30aa54c5ffcc9536f292254d07243ced78a98f16825d2b15337653454c5b0c91530ae33854cef2448f550a98536982a65a1240a99d829fca619025f29854a8b742de5308012794c29b4ee5317ff2b94c58a4ce530c292394c5904f6530cef2d94c2cbcd65317112594c5dd4e6530cf52994c26fcc65359292194c3204fa5316332e94c32ccda531e332694c2accea53162b2a94c28acca5309ed2294c2a54f2531ec31ce4564a6172a69298690924a62baa71298425944a62c9661298f19904a611667e298b39978a618e66e299c1b881429c5308013b14c59b4ac5316e33314c5ffc8c531ef13d14c2c6cb453171b3514c7c6c9453089b3914c2daca453176b3114c7dac845308eb3e14c27acb85308db3614c301c9853155b3a14c351ca853091d3214c5cf488530b5d3c14c2cfcb053178d3414d072490531e773814c2a14a05342c13014c30a4805316413fe4c2864bf93161137e4c5c449f9317753be4c33d4af9309bf33e4c20448f930bd93de4c5a94b7931f2535e4c7a4c97930c1f39e4c264ca7936dc931e4c2e5487934e493ee4d1924bb93092314ea5b72615c64dc986409d726dc9255c9859999726124645c98b999e72610d61612ace4c2b8cd39317ff24e4c2694e3930c1f28e4c354c86a161c98b208584283931e4d3e885fb2612825ec98f2685ac2dd9316e32764c26f4ed9320f12b64c201ccd930c072364c2dacf593176b2d64c27acd59308db2564c5c6ce593095b2964c791cc59329012164cd99cf99364c92e64c7bc4d9930acd2664c5b34e99317bf2a64c57d43f5964c9a864913262f8a78c98b3096326f49268c9850a923262c2270c9856c85862a1930a193064c3184819316113fa4c5c44be930af537a4c57d49e9316833ba4c5dfcae930cff33a4c575c8e931e9f3da4c2b7cb6930bbf35a4c78fc9693178d39a4c2004a693))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x60458ac49011615122fb8bfc2cefbcbf0b1ef137c2c31849f0b5b850b085de162f4257858b0899e16b30a47858f789ee16cd0a5b85a9c29ae162f8a4b85850a9ce1615b21798a9c2c5b8cc70b163521c2c2864fb0b16fd2ec2c2f64db0b176526c2c5a94eb0b1e932ac2cc644cb0b095322c2c2424f30b1e510611566162dc669858bff926161a1271858f449461613126185850a906163da67e85846297a163d266e8585e293a163ca67685867795a168ad217acb342d8224100146858b369ea16e10a5a858bd09aa162e224a858af59ca1617d652858ff598a163ad642858bb59f21611d65c858ffd9b216148e4c85862d9d2163c0e54858b4399216520244858af49e2163f465885846e9a2162b7a488590a882472e10b75052842c7e8cc00960858b71902162c6a7f058ffd97c16180e6f05b37c93c163ad677058bb595c162bd667058f1d91c1615f67b0584fd96c163c8e6b058b8892c1616227305948094c166cce63059bd490c1618c27d05b45c974163d126d0584c48d8629a0b3a190fd65d4162ffe55058fbf9941611fe45058aeb9e4162e1e590584cf9a41615be49058bdf9c416f4b25105984c9841668ca41058ffd9f816180e5e05b37c9b8162e224e0585889d8166f525605863b998163ad646058bb59e8163b5e5a05855f9a816d1724a058f1d9c8163c8e52058fba988163d12420594809f016142a5c0585309b016118a4c0584979d0161872540584cc990162c1644058f059e0163c66580586999a0162c66480586259c016756e50059cea83202c00b16e32002c5ffcfff316352ffcd17e4dff375f927fcc5a4ceff31eff2bfcc344ccff30a3323fcc8544f7f308872dfcc2a1cd7f3168725fcc2dace7f31f6b29fcc23acc7f316fb21fcc2fecfbf31feb2efcc5c44dbf30c6126fcc9c84703175f9b47c957e6a3f265f9bb3c955e28bf317ff3cfcc79fcb3f3425934fcc28cc93f31ffb38fccfe54e97151f98b36987e62ffe41f9b37c9fbe6123a5ef990789bbe611ba4ef9842f9dbe62bd256f9a43c985e2cdf31ffb237cc301cf5f31d6b2d7cc5dacd5f315eb257cc78ece5f3171b297cc791cc5f31711217cc2c44f9f329012e7cc2784d9f336671cc0533e63ff674f98603953e63ad664f98bb5913e613f678f98f23963e652022bc0b47cc59b491f317ff387cdede4a1f31d6b307cc346c81f31ffb3fbcd0964bef3091d37bcc83c49ef308dd3bbcc217caef315e933bccae048ef32d89062d5ede62cda5b798af59ade63f364b798f1d9cde613f653798b0398de62bd24379846e9f5e62b7a5d7985199b5e64cd24d799b339d5e6e9722b80aabcc59b4caf317ff22bcda2e4f2f342592cbcc2474d2f320f124bcc2374e2f3085f28bcc57a4c2f31f9b20bcc316cfcf31d6b2f3cc5dacdcf30d1b273cc2fac6b1176798b36959e62dc6667985b8919e62ee27a79a43c969e6123a6a798ffd929e6180e72798eb5949e62ed662798af5909e63c767c7984fd971e63c8e6c798588931e6520242b8ba3cceadc2ba954798ba5991e61796447986959e1e610ea58798eae9a1e61a46162ca43cc59b4e0f316e3283cc2d74c0f3175d203cc2374ff7315e92fdcc7e6cdf730c5b27dcc75acef73176b2bdcc291ccf7308c723dcc2facf7730d3b2ddcc77ecd773290125dcc2c44e7731e8929dcc2624c7730a1521dcc7eb4fb731ed31a4b576e6f6726db9ab9c936e6897275b9bb5c956e63ff665b98603916e63ad679b98bb5966e62bd669b98f1d926e613f671b98b8d946e63c8e61b98b88906e652027eb99b3397ae6e9726eb9863093ae6b5721ef0bb5cc59b4ad7317ff335cc24748d7320f13d5cc5cf4167d5ab98b719aae63ff64ab98eb59cae62bd652b98f1d98ae6162242b98f449f2e613125cb9850a9b2e63f5a4cb98f298d142e97316e32a5cc2b34c97316cd0fd6512e62ffe78b98f7f962e6137a0d3eb45cc200491731ffb385cc201ca1731d6b305cc2dac817315eb3f9cc7e6cbe7309eb379cc2c449e7315e93b9cc3084102157398bff99ce62bea47398f7a82cfaf67317ff2d9cc23fcd67309bd0f1f52ce6100273398b3694ce62dc663398f6490ce613d27d39b4ac974e614fa6d39a01c934e63d067539984c8fa02aa731613329cc5ff42eb1453984259e4e612965939856a9a4e619024939865a9c4e6126651398ada984e61a66413984f99f8e616165e398bd485d62dc731d95271cc2ff4ec73324d056a558e63d6266398571918e62e9a7a398666968e62dae6a39855a928e66e6e094ab91cc7ac4a4730ae3311cc591484730d453e1cc595cb8730bcf361cc7a64987337370b055d0e61696543985598242ac8731759221cc584cf073346b0585560e6153a68398ab1920e62c5670398ae9940e63c6660398b5587c8a807317ff3fecc77fcbfb3096737ecc30dc9fb3168f3becc7e7cafb3085f33ecc777c8fb3167f3decc79fcb7b316ff35ecc23fc97b34d5939ecdc364a7b30b3f31ecc5ffc87b367593eecd7364bbb34dd904df5b7663d121ef0a6ecc58d4ebb37d592aecc59b4cbb317ff22ecc58d4f3b30d1b2cecc7eecd3b30a7b24ecc25ece3b3177b28ecc7fecc3b30a3520ecc2474fdb3085d2f6cc2d74ddb3175d276cc7d74edb316292b6cc33bccdb31f05236cd4b64f5b31e772d6cd0724d5b30a1b256cc2dace5b30d0736ac54b662ffe62d9867790b66ae327cd984f89fa62b9b31635366cc33d499b348d93a6cc75aca9b30d1b326ccae0489b30c293c6cc77acb1b316fd346cc2dac1a0d48d98b1a93d62e1b3166d286cc58d4c1b31ef5206cc5cf4feb3091d2facc7fecdeb31d6b27acc57aceeb309072bacd65642e2167598b3691d662ffe7b598ac696d662f1a6b59859f92d663dea73598b9e94d66123a63598ffd90d667f2a2bc0beacc75acbab3090736acc30a42df94d598b1a9d56652025559841999566148e4559857e9e5663ad60906acacc76642df96959ba0c925663ad671598f75945661a3661598f2d905663eb67e598fdd9796614f66e5984bd939662ef6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x92f21cac2a04fb2b75952ecac2854db2b0aa526cac229416d1759585369565615c665958bb2916562fb27995bb8a966563b5e69958612926562ede7195861c946561326619585e49065613da7e958fe597a5610566e95851593a561a6676958b9995a5615666695858591a5610d67a95865996a562c266a95864092a56164a72958bfe94a5616c21758b14ac29b4852b0ae33e4ac2b84b92b1e89364ac3224992b09e13a4ad4a24a92b0b69324ac2854892b092f3c4addc54b12b16b9344ac3094912b176f384ac2014a12b0993304ac7c14812b0bc93f8ac288cbe2b09ed378ac5f2c9e2b33d504155dc562dc6571585e299c5694921e92a38ac7ac4f62b0a6d2d8acd194d62b66f9258ac5c44e62b0b11298ac31dcc62b1daf218ac5e84fa2b09612e8ac2b84da2b0a85268ac2da4ea2b0a612a8ac7de4ca2b092f228ac30e4f22b5a152c8ac2e54d22b0d21248ac5754e22b084b288ac592cc22b1e33208ac22ccfc2b16732f0ac5f2cdc2b0c73270acd404ec2b09ed2b0ac7e24cc2b0a95230ac34c4f42b0bf110f85685614da6a1593f7928566942721586409485613da62158b1990856152a7c15844e970563c666c158ab1930563f4a4538ba0ac2bd46f5154158afa9905614664fe4a20ad0f94f02b166d2c0ac5b8cd02b167d240ac79f4e02b2151280ac7afcc02b1f07200ac9c84ffcb15e12ff2c75acdfcb0a7b05ba53f962dc677e58b1a95f96a7ca67e586898a54a8fcb15953df2cb424b7cb4e6935f2c575497cb0d2339f2caed4756d53e58b7198f962c6a43e590789f79652d25de58ffd9b79616224de58eb59d7963d1255e584c4997963c7645e5857d9e79613f63618acf2c87c4d3cb1eb524f2c2e54947171e585369479613da61e58be4907962f967ee58f19833cabdcb1eb13772c5a849dcb09a13b72c5684adcb0ba73372c7e9c8dcb0a673d72c57d4b5cb0a333572c83c495cb51f93972ca5a4a5cb68f93172c7fec85cb09273e72c5c44b9cb0b113672c569c99cb68b93a72c75aca9cb1e893272c262489cb1f753c72c78ecb1cb09fb3472c285491cb1fad3872c2984a1cb08c53072c273481cb16273fb2c2ad4becb0c3937b2dd0e42d314f658f589dd962ffe5765ad3299d962d42476584d09ed962b425b6585d39ad963f4e4b6585339cd9612ce5365907898d963d7a436584de9f5962bea5d6585199b5963ff64d658f539d596a3f2556594b499596d1f245658eb59e5962e22596585889a5962b4e4965b45c9c5963c76516584fd985963d12416584c49f9963eea5e65850a9b9963f5a4e6585309d996118a566584e6999962c4e4665855a9e996e8721e98ad32c59b4d4cb17ff2532d76e4e4cb1d552932d1a14c4cb17752132d7314f8cb1ffb2e32c201cd8cb0c072632c75ace8cb0b6b2a32c5dacc8cb0ceb2232c57acf0cb0c1b2c32c7e6cd0cb1d5b2432c30ece0cb1e3b2832c7cecc0cb16072032c27acff4b0b9b2fd2c236cdf4b171b27d2c256cef4b1e472bd2c57a4cf4b290123d2c7ca4f74b08dd2dd2cd99cd74b46a525d2c5efce74b15f50f3f54e96114a63a5854082da2874b773904005f6962c6a5da5a9449b6963f8a0afca6d2c2004eb4b16e32ad2c58d4cb4b09e122d2c21a4f34b0aa52cd2c5844d34b1eb924d2c2854e34b0a6128d2c2904c34b0a1920d2c5f64fd4b0b032f52c784cdd4b1f2d2752c3094ed4b1d792b52c2d8ccd4b082d0bd651a963f467aa58ade96a962bea6aa5857a92a962d0672a58f4194a962efe62a58fbf90a9619fe7ca58aeb972962e1e6ca58f4f9329615be74a585df95296157e64a5a0e2912961a1278a5a112962963b2a68a5a692922962c2270a58bd094296d78a60a58400902962c327f258ed797c968b8a6f2585fe93c96125e7725854095c961872672585b491c96114a7b25850a96c96118a6b2584cc92c962c1673258f1994c962c666325869590c9619027d258eae9749616c26d258b11951e29a4b09613a92c7a24aa4b52893292c27848a4b0a153c92c24bcb24b1daf3492c2314924b0c393892c2ff4a24b76253092c2664824b160b3f12c78ccbc4b0d2b3712d51e49c4b16230eae5d8963d6256258fd0998962ce246258b399e8963ce65a258f199a8961a664a2584259c8963e965225856a988963c6a17b4a112c7ac4f84b0a6d2e12d1f14d84b16112612c7a24e84b52892a12c2784c84b0a152212c24bcf04b1daf2c12c2314d04b0c392412d9f14e04b09992812c7e84c04b16712012c59ccff8b09732fe2c78ccdf8b173327e2c212cef8b0b332be2c20acd08967c5a622829b28f8b17a13de2c3044b78b53c535e2c2a94978b17d939e2c2984143153c5840098f1614da43c58b0c9f7163b5e5dc5a2e29b716125e4dc585409d716187255c585b499716114a7c44a2e2c5b8cf38b1f992ce2c5714d38b1fc524e2c5d94e38b176f28e2c7a4cc38b0d5321c4507163de27ec5863097b1610026ec58b7193b162c2276c5975b95b16184266c5840891b1610d27ac58f6c96b16103e6ac5850a92b16160a72c58ee294b16104a62c58bb790b163d267cc586a997222b98b08013662c59b4998b17ff3a62d0964a98b7a593262c33d4898b15f53c62c7e8cb18b1dff3462c30dc918b168f3862c7e7ca18b085f3062c777c818b167f3fa2c5bfcbe8b1eff37a2c26fc9e8b091d3ba2c2174ae8b0b5d33a2c5d748e8b1f5d3da2c2374b68b15e935a2c7e6c968b085b39a2c316ca68b1d6b31a2c2dac868b176b3ea2c7bacba8b0d1b36a2c796c9a8b1f5b3aa2c25ecaa8b177b32a2c291c8a8b08c73ca2c2a6cb28b0b5b34a2c341c928b098738a2c5d1ca28b0beb30a2c34ec828b1dfb3f22ca404bc8b77853722dfe149c8b17af3b22de914ac8b1ef13322d8224b49146458f2682ac2f48b0a6d2d22c5ffcd48b59852522c5844e48b0a612922c2cbcc48b0c392122d8114f88b0a152e22c2314d88b09992622c582ce88b1e0b2a22c78ccc88b0d332222c58ccf08b17cb2c22c312cd08b0c812422c27b4e08b0b952822c2a5415a9) (ReplayFast.packedGroup 6 0x7e8d948097a3618666e8d852393a363ad65d0cbb46c7e8cad1b166d3346c5ffc8d1b5d0d3d46c75acb51b1eeb3546c346c951b1e5b3946c7d6ca51b1ffb3146c291c851b1ef13e46c2474b91b09f13646c2174991b0b5d3a46c2374a91b15e93246c216c891b0c5b3c46c296cb11b0b6b3446c5dac911b1f6b3846c2baca11b0a9b3046c2d6c811b08bb3f86c341cbe1b09873786c5d1c9e1b0beb3b86c34ecae1b1e1b3386d7e148e1b5a493d86c2854b61b16193586c3044961b1dc53986c2024a61b7d093186c33bc861b1e773e86c7c14fd315d0d8b369b4363f364d0d8b039d4362bd2550d846e856f2ca1b166d2286c5ffcf21b0d092c86c79c4d21b61f52486c2474e21b1fa32886c2174c21b0b5d2086c5d74fc1b1f5d2f06c2374dc1b15e92706c7e6cec1b085b2b06c316ccc1b1d6b2306c2dacf41b176b2d06c346cd41b1e5b2506c7d6ce41b0cdb2906c776cc41b097b2106c5decf81b0a472e06c231cd81b0a9b2606c2d6ce81b0d072a06c261cc81b17472206c2facf01b0d3b2c06ca404d01b7f852406c5ebce01b60452806c2854c01b5bf52006c2f14ffeb1fc52ffac5ae4dfeb0cef27fac2cbcefeb1ff92bfac7c14cfeb0c3923fac307cf7eb162539fa56fd62dc66bf58f4992fd651421ed2b9fac29b4a7eb0ae331fac5ffc87eb09933efac2f14bbeb0cef36fac2f249beb09ed3afacb9f4abeb1fcb32fac20ac8beb0c813cfac34ccb3eb173334fac2d8493eb15a938fac2c2ca3eb086b2a9c587d6100241f58b369fbd63ff65ef584039bbd6180e4ef585039dbd63ad656f585b599bd62ed646f58fb59ebd62bd65af58fcd9abd613b64af5861d9cbd63c7652f5857d98bd613f642f58b039f3d617365cf5846d9b3d617b64cf58b839d3d6198e54f584ad993d63c8e44f58f6d9e3d62bd258f594809a3d611ba48f58ade9c3d69b4a50f58f81983d682ea40f58b089fdd62f425f75a9d29bdd6142a4f7585309ddd6100257758f5899dd62dc647758bff9edd6165e5b7585409add616d24b75a6ba9cdd63d265375baba98dd63b2a4375864a9f5d6b3ca5d75856a9b5d63b9a3ec4a6bac7cb4a4e975758f58955d614da65758bff915d6178a79758677965d617926975864a925d613da7175acf2945d6105661758ee68c71282eb16e33f3ac3224bceb0ae1373ac7a249ceb09893b3ac2da4aceb0a15333ad49d48ceb1e933d3ac794cb4eb0bc5353ac5eb494eb16b9393ac758c10095275855187b4ac4eb166d213ac5b8cf8eb17ff2e3ac58d4d8eb3465263ad47e4e8eb1e772a3ac5ebcc8eb5ab5223ac26fcf0eb47b52c3ac79c4d0eb4879243ac2474e0eb1ffb283ac301cc0eb1d6b203ac5dacff6b15eb2fdac78ecdf6b0afb27dac27ecef6b1e472bdac2c44cf6b29012e8251ed62cda7bb58bff96ed6f3aa6bb5bb5c92ed6123a73b58fba94ed6150a63b5842e90ed611ba7db58af4976d63f366db5862d936d63ad675b58bb5956d61a3665b58b1d916d6148e79b585f5966d61a7669b58f78926d6520271b58b88946d6162261b584f8906d614127eb58b3097ad62f426eb584b093ad6b25276b5850a95ad6165e66b5ace491ad618727ab58fbc96852b56b52b5355addae4956b1d55395ac7e8cd1f152b58ffd98ad6710237a8a15ac7af4f96b0b3d2e5ac26f4d96b7c35265ad98d4e96b77352a5ad22d4c96b1f7f225ac267cf16b7a592c5acc264d16b37a93cea522d6d86a6f34b85ac7c1ca16b1687305ac75ac816b08eb3f9ac346cbe6b1feb15c05bcd641e24f35b47c9e752ee6b16e32b9ac58d4ce6b0b71239ac79c4f66b41352d9ac28ccd66b5935259ad12e4e66b7de53b5c54cd615c663358ab190cd613567d358ad5974d63c666d358699934d62f5675358f35954d62f261612b29ac2b8c8a6b1fa53c9ac774cc87159358b719a4d62c6a4935af729c4d6b3aa51358fba91052c26b1dd317b2504d63efe7e358fd3978d6f4b26e358f1f938d661327635acea958d6e82a378eb31ac5dd48c6b15f53d1ac2bd4b46b1f7f351ac7e9c946b15d7391ac2b7ca46b1e3f311ac2afc846b59d53c1a5f0d62f7e5c358afa917e2d86b16e3261ac5a4ce86b1f7f2a1ac57d4c86b0a33221ac8da442a178359078960d63ff668358403920d6180e70358eb5940d616d660358bb5900d619d67fd58af597f5618366fd58fcd93f563ab677d5861d95f563c7667d58f9d91f5613d67bd5846d96f562e366bd584ad92f563c8e73d58af494f56520263d59b3390f563de27dd5bcea977562bea6dd58b41937563d0675d58bbf9575619fe65d58f4f91756177e7ec4bcead9be4d17159d585369a7562dc649d585b89c7562ee251d58684987563ce241d5aa0a9fb562efe5ed58fbf9bb5619fe4ed58aeb9db563d3e56d5856f99b56177e46d5bd2c9eb563ff65ad584039ab56180e4ad585039cb563ad652d585b598b562ed642d58fb59f3562bd65cd58fcd9b3563ab64cd5861d9d3563c7654d58483993563e0e44d585cd9e35611b658d585ed9a3562e0e48d584ad9c3563c8e50d58f6d983562bd240d594809fd563e525f55ba0a9bd56157e4f55b3ca9dd563cda57558eca99d56a2aa4755b37c9ed562e225b5585889ad563b5e4b5584b09cd563d12535585fe98d56142a435585309f556d2aa5d558fc19b55611064d5586a99d5563c265555aa3c99556184a45558f199e55613725955867985f22d2ab16e324aac58d4e2ab16530f7e545562d0661558f4190556b8aa7e558570979563d126e5586449395613c27655a94495956142a6655bb8a9195616d27a558b5c96956184a6a558bb792956100a725584c9949563e0a625585119095653aa7c55864a82b52b8ab0801362ac584498ab0a613a2ac2864a8ab0a81322ad5e5488ab0b693c2ac2294b0ab0a15342addc5490ab16b9382ac3094a0ab176f302ac264c80ab1f053fcac3254bf2b0ad537caca7549f2b17d13bcac288c10095795855285f62cf2b471523cac5a0cf72b1e832dcad8a54d72b161125cac2984e72b080129cac2864c72b))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17d10bf3592763ffe449d8f829e276160a589d85429a27617ce489d8bf39c27615ce509d8f68896a2c13b1fff204ec3204fe3b0b952f8edec74de3b1f05278ec2c14ee3b0a852b8ec2f9cce3b17e7238eda92415cd7b1d8fff96c761a5a6b1d8ec492c762fa2731d84e894c762fce631da1e482b9a863b0a6d3e8ec2b8cba3b1fff368ec5fa49a3b35293a8ec7ca4aa3b17e7328ec2c148a3b2e7d3c8ec5894b23b4e1d348ec2da4923b085d388ec3204a23b09ed308ec2d84823b1fcb3f0ec20acbc3b0d33370ec5ccce3e94e1db20e82002ec3b5bed2b0eda074cc3b1d6b230ec7fecf43b20f12d0ec310cd43b0887250ec321ce43b0a87290ec2dacc43b176b210ec7dacf83b0a3b2e0ec316cd83b0b3b260ec2fece83b1fe92a0ed10741429641d8b108984a883b16e33c0ec58a4b03b426d06125a0762dc6481d8b1a9c07615f6501d84fd980763e0e401d8fc19ffb618865fed90789bfb6167a4fed84039dfb616d657ed8b8399fb6110647ed8f099efb63e5a3818adf6d87b4d7db7ded25f6c75ace7db1f0729f6c310cc7db20f121f6c34b4d5d97ded8b36977b63cb66ded8fad937b63ff675ed8523957b6143265edabca917b641e279ed8b01967b6556e69ed848e927b6190e71ed8bb5947b612524430b0f6c59b483db09893f76dabb4bddb20f13776c310c9ddb0c873b76c5dacaddb0c5b3376c7fa48ddb17e93d76c24a4b5db0a69048e5abb62dc64aed8ffd9cbb6180e52ed8eb598bb62ed642ed8f1d9f3b613f65ced8f839b3b63c8e4ced850a9d3b63f5a54ed8fc1993b63ca622b6a276c57d4f1db08b93476563b65f322034b476d45b491db436d3876d03b4a1db6f6d0621583b652d23f00a076c5a1cfedb08eb2fb6c7fac7e016f6da65693db67e02776d8b3695db62bd6676d8ef591db63ad67b6d85b596db63cb66b6d8ffd92db616b6736d8b0c94db6123a636d85309024286db16e33eb6c2784badb288136b6c2c449adb0a153ab6c57acaadb1feb32b6c7f148adb1d6b3cb6c23acb2db0a4734b6c5a1c92db1e9338b6c240c3f05516d8b71985b6b8da416d84f09f9b616225e6d8af59b9b62fd64e6d8ff59d9b63ad6566d8fb5999b611d6466d85239e9b616765a6d85fd9a9b62d0e4a6d850a9c9b63f06526d8481989b63d26426d8f299f1b61a5a1facae36c5b8cd8db16352636d8cb4e8db2f052a36d3cb4c8db4cad2236d81b4f0db1d6b2c36c57acd0db1e3b2436c2bece0db09fb2836db4141621606d8b36901b619767fad84bd97eb62ef66fad8ffd93eb6160e77ad848e95eb61a3a67adbed691eb62dc67bad858896eb63fd66bad847592eb62d0e73ad8fc194eb6110663ad866990eb63c263c04bed6c29b4bb5b0c8936d6c2b849b5b09893ad6cf364ab5b5aad32d6c27b48b5b1d953cd6d9ab4b35b61ad34d6c22dc935b1f3738d6c2df4a35b0c851fea586b6150a41ada3569fab6576a5ead85be9bab6756e4ead8bc79dab62b9e56adb22085752cd5b0a2317dc51ab6576a7aad94ea9d1e2b55b17cb3556c28ac955b1e333956c2acca55b084b3156c32cc855b0c813e56c9754b95b0b953656dd1e43e6d4cad8b369d2b62dc654ad85ae992b62eba44ad8fc19e2b63e0e58ad85439a2b64e4248ad8eb59c2b63ed650ad8523982b6118e40ad859d9fcb617f65f2dadfa9bcb644d20a14a796c5b8cee5b16352b96c310cce5b08872396c2a1cf65b27212d96c2dacd65b1f6b2596c5bece65b0b3b2996c2fec6c31632d94b490cb616227d2d8644974b615c26d2d84c4934b68a5a752d8621954b64c52652d90b48321a8a5b16e33c96c83c4b25b0b3d3496c7fec925b08073896c281ca25b1d6b3096c2dac825b1f6b3f16c7c1cbc5b0abb3716c7dec9c5b17073b16c2decac5b1f833316c86d48c5b08833d16c234c5f715a2d8b719a8b62ffe4a2d8eff9c8b612ce522d861b988b62d1e422d8fcf9f0b610be5c2d8eef9b0b62cfe4c2d8f3f9d0b63dfe542d847f990b6fa9a442d84df9e0b69e9a582d86849a0b63ce2482db0169c0b6ae72502db53c9dae2c05b1d552016c7dd4ff9b7e8d2fe6dcf34df9b1fa327e6c59b4ef9b5d0d2be6c75accf9b097b23e6c5decf79b1ffb2de6c2474d79b175d25e6c7d74c08973cd8b3694f362ffe63cd8b1a90f363f467dcdae86977363ad66dcd868d937363cb675cd8fad9573619b665cd8eed917363f7679cd853d9673612f669cd8bbd927363ff671cd852394736118e61cd851a90736123a7ecd842e97b3616ba6ecd8bae93b363eba76cd846e95b36b7ea66cd8af491b3610b67acd862d96b3616d66acd8bb592b36153672cd85ad94b361a0e62cd84c390b362e8e7ccd85f5973361a766ccd8efd93336ff0a74cd850a953362f5e64cd846291336178a78cd8fe2963362d7268cd867792336165e70cd8ffc943363e0a60cd861c90336183e7f4d8b1297d36e7ea6f4dacc2954629e9b4b4d3ba6c7554ae9b7e8d33a6d6d348e9b1fa33da6d5a3486995b4d8bb29ad363f46534ca5a6d5ce4e69b79d53b5c54d363aaa634db92690d36a3f25578bea6c33d4b5695d4d85369b5362ffe4d4da7b29d5361692554da15a995363bfe454d84b39e536186e594d8fcf9a53610be494d8eef9c5362cfe514d8f3f985362dfe414d8f7f9f93611fe5e4db13a9b9362eea4e4d8f7a9d93619ea564dab9c99936137e464db2869e936fd1a5a4dbb469a9362eca4a4d8fd19c9361002524d8b36989362dc6424d8b1a9f136ba1a5c4d8eb59b1363dd64c4d868d9d1363cb6544d8fad9913619b6444d8eed9e1362c76584d8ffd9a136148e484d8f789c136123a504d85ae981362eba404d846e9fe362bd25f8d842d9be3618b64f8d85b59de362ed6578d854d99e3616b6478d86839ee36130e5b8d8ba39ae3617d64b8d869d9ce36bf0a538dad2498e362c32438d84089f63618225d8d8fa09b63610424d8d8bcc9d6362dfa558da8c699636180a458d86529e6362d72598d98c89a6363d26498d84849c63614f20952a8c6c5ffcc31b0c1f20c6c2c14b391) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x730394b494c0e3d2663038b8890c0e3e5a7d03b4819740e3ad66d038ffd9340e51527503842d9540e18b6650385b59140e2ed679038b7d9640e3bf63818b481c98a4920746a93881c32f4ba99510385719840e2dc64103bbfe9f80e2bea5e039f8c9b80e2d6e4e038f9b9d80e156e560384529980e5932460394b49e80e2e225a038bd09a80e642a4a03850a9c80e178a52038ae29880e3d264203845b9f00e1aa65c038b099b00e2f564c0386359d00e3c66540384599900e19e644038b059e00e14165803bbe89a00e3d924803a0019c00e3ad6500393149800e197a42b4a001c7fecfffb28a92ffec83c4dffb463127fec34742f9177fd8fff95ff62fce67fd84f391ff615ce7bfd8f6896ff68c8a6bfd860d92ff63c3673fd8eb594ff63ed663fd8ffd90ff614b623e4befec7ffcbbfb097d36fed25f49bfb08e53afec7a24abfb0aa532fec2a248bfb15893cfec7a94b3fb08a534fed47f493fb17e738fec2c14b5f951fd8b36987f62bea41fd85889fbf62bd65efd8ff59bbf63ad64efd84759dbf6160e56fd8b4399bf6188646fd8fc19ebf616ba0882ad7ec29b4d5fb0ae3257ed63f4e5fb4f7d297ec212cc5fb164b217eca754f9fb1e332e7ec22ccd9fb17cb267ec5eace9fb1dab2a7ec584cc9fb1623227ec574cf1fb663d04f6563f62dc668fd84c9923f616fa70fd8f49943f6148e60fd8eb5903f62bd67f7d860d97df6f67a6f7d8afa82c429efb463d3bbedcdf4aefb15f533bec2c448efb30993dbecbc14b6fb16b735bec7cdc96fb61bd1fea5cdf63ffe537d857398df68c8a437d860d9f5f63ad65d7d84bd9b5f62ef64d7d8f269d5f617ea557d864a995f6151a457d84ca82b52f2fb0ae32cbec2cccd2fb65c915da525f61002717d8b36945f63ffe617da276905f6a0fa7e7d841c979f643126e7d849c939f6190a767db15e959f63bce667da41e919f67faa7a7d8511969f6c37a6a7d8bf3929f6e0fa727d8573949f68c8a627d860d909f63ad67c7d8b4d971f63bb66c7d865d931f612f6747d8bbd951f6140a647d8696911f65f72787d8ec4961f62bba687d85108555290fb56212c765c1f65f32463ca83ec29b4c0fb0ae3203ec7ffcff7b50bd2fdec279cdf7b0c8527ded20f4ef7b62bd2bdecff54cf7b0a2323ded86f4f77b17e72ddedb6f4d77b464525dedecf4e77b0ae729dec75f4c77b463d21dec212cfb7b1e332eded6ab493b96dbd860d936f62c3675bd8eb5956f62ed665bd8f75916f62d3679bd866d966f63bb669bd8523926f6118e71bd869d946f69d7a0a14b0dec2b8c837b09233f5ece92cbd7b1613375edba4477a14ebd84009daf62dc656bd850299af6100a46bd8b5c9eaf64b525abd85e29aaf618424abd8f499caf6b7ea52bd848187f82c57b0a6d215ec2b8cf97b157d2e5ec764cd97b1dd3265ec558ce97b09ab2a5ec76acc97b1e33225ec22ccf17b16332c5ec5f2cd17b164b245ecef44e17b244f04f6542f63ffe60bdbbee902f63c327f3dba1e97cf6f67a6f3d858293cf6150a773d8bf395cf615ce673d8f68919128e7b169b0ec45ecf615c65b3d8fff9acf6907a4b3da3229ccf615ce533da29e98cf63b26433d8ee99f4f62ac65d3d8ed59b4f64fde4d3d84599d4f6172a553d8690994f62c9615d4a29ec29b4f27b0ae32c9ec5ffcd27b463d249ec212ce27b0c4b289ec592cc27b1e33209ec34ccfc7b08b32f1ec5eacdc7b0cab271ec76acec7b16132b1ed30f42ef9663d8b8e8558a8c7b6a3d3d1ec2e54b47b0d210aea5a8f614da4a3d85719c8f64fde523d8640988f61666423d8b999f0f610d65c3db0ee9b0f62c264c3d8b8e8e1eae87b0c1b2a1ec786cc87b1d6b221ec7dacf07b1ffb2c1ec296cd07b20f124d8520f63ffe703d84e8940f615ce603d8be8900f62fce7fdda9e497f7615c66fdd8f7193f762afa52f0bbeec7ffcafbb15e733eec2df48fbb1d7d3deedd874b7bb7a5d35eed197497bb6cdd39eed6b74a7bb695d31eec29b487bb0ae33eeec7ffcbbbb464536eec2b9c9bbb61dd3aeec2e54abbb0d2132eed1ab48bbb15d53ceec212cb3bb1e3334eec5f2c93bb17ab38eec27b4a3bb16230b095877614da41dd85719fb7619025edd9a509bb76dc924edd85999db7613da56dd8b9999b762c4679c8a36ec7654f5bb0b951ee856b7618366add8b0d92b763ad672dd8bb594b763ff662dd864390b7641e20b82be6ec5654b9bb2d093e2a5b3763ffe4cdd8b419d3762c0654dd848199376fcba44ddacae9e376d6ba58dd8bf39a3765cfa48dd86409c376172a50dda1e49837615ce40dd86969fd763c9a5f5d85589bd7618364f5d8eb59dd761976575d84bd99d762ef6475d8ac39ed762aaa5b5d8bd18bee2d6bb16e325aec21a4e6bb17e929aec7e6cc6bb0c5b21aec75acfabb176b2eaec336cdabb1ddb26aec291ceabb0d3b2aaec5fe4cabb1e9322aec2854f2bb0bc50b5c565763ffe695daa4e925763ffe715d973e945761902615d85ca9057613a2631cbf2ec31a4bcbb0be1372ec5fa49cbb1f9b3b2ec75acacbb1e5b332ec7d6c5f19465d8fff9bc72f4bb1fff2d2ec779cd4bb0c39252edc174e4bb20f1292ec201cc4bb0b6b212ec27acf8bb1e9b2e2edbc74d8bb0801262ec7ffce8bb0a812a2ec7f84c8bb0d2d222ec7624f0bb17d12c2ec2744d0bb17e7242ed4f2415cd705d840094176cb3a605d8eb5901763dd67f9d84bd97e762ef66f9d858393e76f53a779d864495e761312679d8ff091e7614427b9d861096e762fd26b9d862d92e762ed6739d864394e76db3a0b82b1cec59b4873b16e33ecec234cbb3b0cdd04415b6762cda4d9daace9d6767f720882aacede8b42dc5659d8b36916763f36799d861d966763c76699d8f83926763fd2719d8bf494676142a619d85c1906762dba7e9d8b3697a762dc66e9d849493a762c52769d848e95a76184a669d840391a763c262fb0bd4ec7ffcb53b169b354ec766c953b1ffb394ed0c74a53b0c5b314ec5dac853b0d3b3e4ed9274b93b0d2d364ec7624993b609d3a4ecb9f4a93b) (ReplayFast.packedGroup 6 0x49138b519c44e2ed64f10a889c7ac4c227084b2089c592cfc271e332f09c22ccdc2716332709c59ccec270c732b09ceadccc2716712309d5d44a8257a13846883202b4271ebd3509cb264942726293909c75aca4271ffb3109ca2a484270c5b3e09c296cb827176b3609c7dac98270c873a09c211c5d09541386279904e2c9a441386969e04e1346581384369a04e48624f10a409c29b4e02716e92809c2ba4c02716392009c7f24ffc70a952ff1c7c743d696fe38f5893f8e15c677e38fff95f8e2e9a67e38fa691f8e199a7be38ad896f8e122e6be38afa92f8efac673e38fdb94f8ebac663e3842590f8e18967de38f199778e1a666de38b399378e2e9675e38be59578e1a9665e3b5b19178e2bd679e385f59678e3fd669e38eb59278e2ed671e384759478e3ff661e385239078e3f0e7ee38b438ba12bdc71eb13771c2b8c9dc71fff3b71db98cadc7174d3371c7d348dc70ccd3d71c56c4b5c709173571c57d495c708b93971df58ca5c71fb73171c2a1485c75d633e71c212cb9c70c4b3671c592c99c71e4b3a71c78cca9c70d333271c22cc89c70ab33c71c58ccb1c716733471c5d2c91c717cb3871c352ca1c70c733071c7fcc81c73ab73fb1dad8cbec7309937b1c5d3c9ec70c813bb1c2e54aec70bb533b1c27048ec71ec13db1c5ba4b6c7096504985ad8e16224b638b889cd8e12c253638bd098d8e176a43639760822d2fac7359917825758ee00a6d638b199358e12667563ab109558e3c66656386999158e2e42796384a59658e3e9669638ba79258e52d2716385889458e2e22616384b09058e2f427e6385da9798e16aa08b4b731c7ac49cc70a6d3b31c7ffcacc77dfd3331dc20c8cc744c33d31dac8cb4c70ae73531d1f9494c749433931c9624a4c709e73131d7a8c84c770053e31c58ccb8c709333631c2ccc98c70cb33a31d5884a8c72bb53231c78cc88c70d333c31c5cccb0c70ab33431c348490c71fb33831c33cca0c7160b3031c26ac80c717b33fd1c25ccbf470c0b37d1c28ac9f4716713bd1d860caf471f8933d1c5f9c8f4716d13dd1c2294b747163135d1c764497470b9139d1c2fc4a7471df131d1c57c487470be73ed1d6794bb470a9536d1c27b49b4717c93ad1d8774ab47162332d1ddf448b471dd33cd1d4cd4b34715e734d1c7d0c9347082938d1c5714a347177930d1c2854834715db3f51c2dac12755ea38f589ba8e3ffe4ea384259da8e189656a38b2599a8e3c6646a386999ea8e11665aa38b199aa8e2ce64aa384059ca8e2f9652a3857998a8e3c1642a386399f28e3b565ca39d5b9b28e2ce24ca3b5119d28e3f1254a38bf39928e1a6244a384529e28e172258a385f89a28e3be248a38af89c28e17ce50a3acf29828e152a40a38be49fc8eefa25f238af39bc8e2b8a4f23850a9dc8e3c765723869d99c8e3ad647238bb59ec8e3ff65b23862d88f92d6471fff2591dc88ce647084b2991c592cc6471e332191c22ccfa4717cb2e91c76acda470d2d2691c7934ea4709d12a91d1914ca470c1b2291c586cf2471d6b2c91c5dacd2470a472491c34ece2471dfb2891c5eb4c2476a232091c5f9cfc4708a52f11d988cdc4708392711c8624ec4709392b11cbe643bcd66238b719188edb7a7a23850a9688e3b463496b511d192494476f912ee45c88e2cda52238fff9888eb786422392c49f08e13ce5c2386969b08e13a24c23a3229d08e183654238f0d9908e3ad644238fb59e08e12f658238bbd9a08e3ff64823852d9c08e41e250238bf49808e3fd2402398949ff0e2cda5fc38aee9bf0e13ba2fb8a7e1c78cc119577c3869695f0e3c9a67c384e891f0e15627bc39f94821b2b787080135e1c7ac497870a6d39e1c7ffca787176931e1c975487870c813ee1c58ccbb870b3336e1c32cc9b872bb53ae1c78ccab87173332e1c2acc8b870a233ce1c582cb38709ab34e1c25cc93870c0b38e1c28aca387618330e1c59c4838717e73f61c2294bd871ed13761d19149d870c1b3b61db6f4ad871d6b3361c24e48d870b393d61c766cb5871ddb3561c25ec9587177b3961c579ca5870a053161c7b1485871fa13e61ddf44b98715c93661c27b49987085d3a61c55a4a9871e213261c34b45f7144c38afa9e30e117258c3bd419a30e5e0a48c3b8219c30e928650c3aea19830e4baa40c3ad569fd0e19025f438b199bd0e12664f4395da9dd0e3c665743869999d0e135647438f559ed0ec3065b438b069ad0e14da4b43bea19cd0e13da53438f9198d0e2ba643438b618558afa871d953e2a5750e1a5a6d43baa19350ec8820cb6baa1c5b8caa87163532a1c2a948a8709e13ca1c2c44b2871deb34a1d6cb42fd549438f589c50e8fca51438b909850eac424143901a9f90e10965e4386259b90e2c964e438f259d90e3c66564386999990e1166464385599e90e17665a438b399a90e15e64a4386a59c90e18e652438ff99890e2ce24243bfa89f10e3f125c4384989b10e1a624c438b689d10e1722544385f89910e2be244438ee09e10e3d6a58438b749a10e15d24843854a91b42e0871eb12821c7cdcc08747e52021d2e0cff07084b2fc1c592cdf071e3327c1c22ccef0716332bc1c59cccf070c7323c1ceadcf70716712dc1c7e24d7071791069852e0e3d627383ad5694e0ee00a63838b1990e0e12667d8385999760eac426d838f199360e1a6675838b999560e1a4265838fd99160e135679838bd99660e12e669838b389260e3f127183a0c19460e189e6183b7c89e5f283071f793f41c5b44bd0717910b185ba0e2dc64e838f499da0e3b465683adfa99a0e5f724683860185552f50716e32d41c58d4d50717692541ca5a4e50732152941c2c44c50717112141c7a24f90709892e41c2854d90769032641c75ace9071ffb2a41ca2a4c907085b2241c316cf1070b6b2c41c5dacd10716fb2441c77ec9a09708384329420e3ffe608386429020e3e0a7f03858297c0e150a6f0392c493c0ea206770384c995c0eaffa67038b7191c0e2c6a7b038afa96c0e7e326b038f9b92c0e5932)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d8530a95f02e10025c0b8fc39b02e108e4c0b8bb59d02e3ed6540b85f59902e14b6440b8b089e02e2c821fe8ac05c5b8cd01708e32405c338ce0176cd32805c314cc01761532005de0c414297ff3869697fce2dc66ff3b2f993fcedbe677f3847195fce19c667f3b03991fcef7667bf38eb596fce148e6bf3981b92fce2dc673f3842994fce18a663f38bd690fce142a7df38bfd977ce11d6173ab6f9c2e1c9be71d6b3af9c291cabe774332359597ce2ffe45f3841c9e7ce4b1259f38f1c9a7ce2f5e49f3b8b99c7ce2dc651f38bff987ce11c641f386719fbce3e865ef3b1799bbce10a64ef38be19dbce2f5a56f3867799bce3bf646f38b829ebce192a5af38bb59abce2c364af38b589cbce3b2252f398d4963b2c5e716e32179db3ccf9e71d6b2e79c291c606d6cf38b1a933ce15f674f384fd99a92a9e716e33279c7ffc89e716353c79c28ccb1e75ee33479d19cc91e725893879c22e4a1e709173079c593481e74ab33fb9c2b9cbee7417337b9c34b49ee76b733bb9c75acaee70afb33b9c27ec8ee70b873db9c5eb4b6e7515306715adce2dc64b738b1a9cdce3ff65373852398dce8ae643738f499f5ce96a25d738bc39b5ce3f0e4d7385b59d5ce2ed655738b7d995ce3bf666a4a2b9c59b4f2e771732cb9c338cd2e76d1124b9c2f0c123971738623945ce11d66173848d9984282e71d833f39c89c4bce71ffb3739c75ac9ce70c1b3b39c27ecace70ab13339c5a2410d946738b719e9ce3ffe5a738b1a9a9cedfc64a73a3c99c9cebfa6527384f3989ce2c9a4273a5599f1ce15ce5c73b8399b1ce44e24c738ffd9d1ce3ad65473860d991ce3c764473857d9e1ce13f6587385589a1ce2d12487385449b14ae0e744532839dbeccc0e70a892039dd0ccff670ab12fd9cb324148d6fb3b5d993ecef76677b38eb595ece3bb667b38ffd91ece148e60b2bdd9c5b8cb767163531d95aece2dc64bb38b1a9cececb6653b38eb598ece3c7643b3857d9f6ce13f65db385c39b6ce142a4db38bd69d6ce19c655b38629820b2cb67166d22d9c5b8cf36716352cd9c7fecd3670a4724d9d1acce3670ce328d9c2f0cc3671d9d20d9c7a4cfd6767112f59c221cdd670a872759c2daced671f6b2b59c5beccd670bfb335251ace2dc67ab38b1a96ace2f0e6ab3a92987e1a95671eb13959c5c84a56708853159d5884856720353e59c212cb9670c4b3659c592c99671e4b3a59c78cca9670d333259c22cc89670ab33c59c59ccb1670af33459c352c91670c733859c7fcca16764930b38582ce3d6240b38b369fcce3ffe5f33848e9bccec2664f3385739dcce2e425733844299cceac424733901a9ecce10965b3386259acce2c964b338f259ccce3c665333869998cce1166433385599f4ce2ce65d3385799b4ce1a964d3386399d4ce3fe655338b38994cecf264533a6499e4ce3f1259338bf39a4ce154a493384989c4ce12d251338f51960c2c26716e32099dd0ccfc6759512f19c7a4cdc675a332719c7e1cec67176b2b19c34eccc671dfb2319c2854f4671e530bd6568ce2cda6a338b71928ce11c672338671948ce19ba62338629908ce3f267c33850a970ce17066c33859d930ce3ed60a86ba19c5b8ca8670a893219c7a9488670ab13c19c7a4cb067161b3419c246c9067176b3819c23aca0671dfb3019c311c806717ad3fe9c214c19c55fd38f5e9bf4e2c9a4fd38b369df4e2dc657d3a76999f4e170e47d38fc39ef4e108e5bd38eb59af4e2ed64bd38fb59cf4e3ff653d3869d98f4e3bf643d386439f74e14b65dd38ff49b74e2fd24dd3a4e99d74e2f5a55d384949974e123a45d38b6e9e74e185259d385c19a74e14a67cd0a4e9c59b4e3a716e328e9c5624c3a728a120e9c2854fda716532f69c2e0cdda716dd189453b4e2dc676d3847195b4e19c666d3a46991b4e3e5a7ad38ac496b4ed9a66ad3b0a992b4e3f3672d3862d94b4e3ad662d38bb590b4e51427cd3869d9734e18a60a14b669c5b8c99a71ffb3a69c301ca9a71d6b3269c5dac89a71e3b3c69c791cb1a70a153469c314c3d2548d38b369c34e2dc650d3b6a99834e3ad640d38fcd9fd4e3c765f5384fd9bd4e120e4f538f839dd4e3fd25753b0a999d4e2f5a47538fce9ed4e180e5b5384299ad4e2ed64b538f239cd4e3d2653538f5298d4e11a64353850a9f54e18525d53b4aa82e0adaa716e326a9c58d4eaa71ffb2aa9d854ccaa7085b22a9c316cf2a70b6b2ca9c5dacd2a716fb24a9c77ece2a717ad28a9c214c105961538b369054e3fd27e538bf49794e13ba6e538fce824729ca708013b29c5b8caca716353329c2ac48ca716b13d29c2a24b4a709413529c7fa494a7085b3929c316ca4a70b6b3129c5dac84a716fb3e29c34ecb8a71dfb3629c285498a73a190bd65d14e3ffe545386409914e795a1f20a229c5b8cf0a716892c29c5624d0a70ab12429c306ce0a7161b2829c246cc0a71d6b2029c5dacff2708eb2fc9ca284df270d3b27c9c311cef270a152bc9c314c19c56793868295d428f2715f53dc9df58cb7275a1335c9d824c9727439339c9c7cdca7274b1331c9c3414a82543938f589f64e8e265d9384259b64e18964d938b259d64e3c9655938f199964e1a66459384599e64e156659938b199a64e2ce6499384059c64e1a1651938be59864e15e6419386a59fa4e18e65e938ff99ba4e77a24e938b389da4e992656938f3299a4e3b4a469384429ea4e196e5a9386409aa4e14da4a9386549ca4e16c25293867498a4e12b242938bac9f24e10325c9385fe9b24e2b9209eca649c7ac4e92765612a49c32dcc9271f892249c24c4f1270d312c49c2e44d1270bf12449c57c4e1270c812849c770490256093b37c9024e13c27f13858897c4e2bd66f1385f593c4e3fd677138eb595c4e2ed6671384759878a8e275aad3d89c3254b6270a6d3589d744c2cd94b1385369cc4e2cda53138f9b98c4ea2264313ad569f44e192a5d13856a9b44e3b2a4d1384f69d44e2c9a551386969944e1a3a4513a67c9e44e10da5913848e9a44e3bf6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2e7d25c559fae100a47eb85ed9efae2fb65beb8fed9afae16d64beb8fb59cfae11d653eb8abd98fae3d7643eb867d9f2aafbd716472ef5c791cdbd70b6b26f5c5dacebd70abb2af5c7deccbd71d7b22f5cf364f3d72fb92cf5c288cd3d72bb524f5dc014e3d7164b28f5ca754c3d708b320f5c76ac6ec97eeb84c997bae178a6eeba97593bae142a76eb8eb5878eaadd709c33375c7e448dd722ab3d75cc6a4b5d71dcd3575ceadc95d720513975cbb143ba952eb8b4d98bae197642eb84bd9f3ae2ef65ceb8ec49b3ae15c24ceb9e6c9d3ae5f7254ebb0ee993ae144644eb85ca91ab2f1d717ff2c75c2a14d1d71e4d0f3b523ae985670eb86969fdaaa1d7166d3075c7a7481d7169d04a95fdae2dc65f6b8bff9bdae8c564f6bb1d59ddae2eca576b855299dae1512476b8f529edae114a5b6b8bd79adae183e4b6ba5359cdae2d9e536ba55998dae120a436b851c9f5ae11525d6b8f3b9b5ae15624d6ba43e9d5ae1836556b850d995ae2c36456b9de89e5ae3ad6596b85b59a5ae2ed6496b8b199c5ae19b6516b8523985ae2bb6416b8efd9f9ae3c665e6b8f5c9b9ae3d264e6b8bd69d9ae2be6566b8429999ae11d2466b8f649e9ae192a5a6b84bc9a9ae40ca0ceea535c5da4e4d7426b2935c2af4c4d70b053e35509ae96725a2cbe35c5b8cb8d7746b3635c7a4c98d709932ae55d1ae2ffe546b8523991ae2c8e446b8f239e1ae3ad6586b85b59a1ae2ed6486b860d9c1ae3f36506b85cd981ae3ef6406b8ec39feae3af65fab85589beae3cee4fabbfee9deaecf5657aba59c97532cf57080123d5c59b4f75715ed2dd5c5674d75717a325d5c57a4e7572fb929d5c788416d163ab8b7190eae2ffe7dab8b1a976aea2566dab8f3b936ae956675ab8b67956ae150a65abaf95916ae995679ab8eb5966ae3c7669ab857d926ae13f66c52b8d5c5b8ca35717ff30d5c7624835716113f55c7a6cbd57099b3755d1aa49d570b6b3b55c5dacad5715e93355d74348d57157b3d55c591cb55716bb3555c23ec95570d1d3955c7a4ca5570d533155df2ac855752f1060f5f2ae2cd25cab8ed19b2ae79b22fb8a655c5b8ce957169b2a55c32ecc957097b2255c5decf1570b072c55c291cd1577f112455d0cace1570a232855c7a4cc1572bb52055c264cfe5729d5380257cae19126f2bbe9593cae3ad6772b8b4d95cae12f6672b8bbd91cae160e7b2b852396cae2dc66b2b8bff92cae2fa2732b860f94cae8656632bb9e487a4a86570d5326255f4ae15c65d2b8bff9b4ae2bd64d2b8b089d4ae8d52552b8fd1994aeba1a452b868e9e4ae2fa2592b860f9a4ae5cfa492bbd659c4ae3dc64b8aa895c2744c25716352095c2ac4fc570a1b2f15c586cdc570b6b2715c5dacec5716fb2b15c77eccc5775cb3352518ae2ffe7a2b8472968ae4b126a2ba559928ae3cee722ba115948ae3ad6622b860d998428457169b3e15ddf0cb85709d13615c28443b114c2b8bff9d0aeab16542bafe5990ae11ca442b92c49e0ae9566582b8f3b9a0aecc22482b860d9c0ae1a5a502bbbe1980ae13a2402b8eb59ff2e1422473cafe5c34b4df9716e327e5c5ffcef975acb2be5c784ccf97099323e5d572cf79775cb2de5c5dacd797161b25e5c316ce7970c0729e5d9844c7971e7721e5d2accfb970a852ee5c5b3cdb97352926e5d4f24183d75cbab1985b8aab97166d32e5c5ffc8b970a893ce5c2294b3970c1f34e5c2c149397797d38e5deb2ca3971e7730e5c2ac483970c1b3f65c75acbd97097b3765c5dec9d9715873b65c2fd4ad970a8d3365c5a348d971edd0bd15eb2ec42243c8ad65c2004d59716e32565c5ffce59768cb2965c7a24c5971ea52165c7a4cf9970a472e65c75acd99715eb2665c306ce9971f9b2a65c5844c99766112265c79dcf1974ab32c65de02c2d9d68cb8bff9232e8e9670cb8eb59432e183660cb8fcd9032e18767f4b8f1d97d2e142a6f4bb30893d2e3cee774ba55995d2e2d9e674bbd8587fa28e97166d3da5c5b8cb69717ff35a5c5a6c96971d9b39a5c25eca697177b31a5c7fec86970b073ea5c291cba9708c736a5c7a4c9a970d533aa5d312caa971e7732a5dc92c8a9716cf3ca5c3214b29709d134a5c7624929709e138a5c5ebca2970a3930a5d63b482972bb53f25c288cbc97778b2dfa5b92e14da4e4b8aca9d92e5a12564b9db89992e61aa464b854a9e92e19665a4b95da9a92e15664a4b86918fe62e4974e532925c586cc4971e1b2125c5dacf8971f6b2e25c2facd8970a5b39c55312e2ffe744b85429512e8096644b8be89112e183e784ba3249612e9c92684bb8029212e172a704bbcbe9412e6942604b93f79be428097166d3fc5c7624bf1709e137c5d9e2c9f1749913bc5cbee4af170add0f8159e2e2ffe478b85119ee2e3b465b8b95da9ae2e183e4b8ba3249c012e7171fe929c5c5fa4c717352921c5d1aa4fb1716112ec5c3224db170ae126c5c2784eb177fc305b45562e1002658b8b719162e2ffe798bbff99662e3cee698ba5599262e4b12718b8b679462ecc16618bbc459062e3d127e8b8f5297a2e85166e8b8f4993a2eb816768b8b7195a2e11c6668b867191a2e10a67a8b8bd696a2e13f66a8b8efd92a2e3ad6728b8bb594a2e3ff6628b862d9854a85170a473e45c791cb9171d6b3645c5dac99171f9b3a45c2e1ca9170c073245c238c8917615306715e22e2dc6588bad859a22e2f0e488b8fc39c22e108e508b85b59822e2ed6408b8fb59fc2e14765f0b869d9bc2e3bf64f0b852d9dc2e142a570b8bd699c2e3fd2470b8f299ec2e2c5247a8ad85c58d4d61708e32585c338ce6174bf32985d342cc6171d6b2185c7fecfa1761532e85c216cda174d73062d5342e2cda750b8af59542e3f36650b8ead9142e1876790b8f1d9642e120e690b93149242e3fd2710bb0a99442e142a610ba3549042e3f3a7e0b8b3c9782e180e6e0b86129382e2c22760b8bb59582e12b67da4b305c26248c171f2d3d05c5624b4177c0b3505c238c94170ce33905d602ca4176cd33105ca2848417) (ReplayFast.packedGroup 6 0x16e330fdc58d483f717693f7dc5c84bdf74efb377dc75accbc94efb84009dbee3ffe56fb8b1a99bee3f7646fb853d9ebee146a5afba17d9abee3bce4afbb26d9cbee2fce52fb854098bee2fa2617aa17dc5f84f9f70d0305ba573eec1b66cfbb91d933ee146674fb8afa953ee117264fbbeb1913ee1a5a78fbad5d963ee2f6e68fb845f923eeeaf670fb85a7943ee52d260fb964c903ee642a7f7b858897dee3d126f7b850a93deef6f6777ba5bd95dee3ad6677b84fd91dee92f61facbdbdc58d4b6f70bc535bdd740c9b754b7b8ffd9cdee5152537b907898dee10b6437b862d9f5ee16d65d7b8bb59b5ee14764d7b86438cc12eaf7172134bd555ee2c66657b9522915ee3c66797b8ee9965ee15862f64b4bdc3254ccf5497b8b719c5ee3c76517b99738d142c2f7166d20bdc766cfcf70cdb2f3dc776cdcf716b9273dc5fe4ecf708052b3dc27742ad1667bbaa1919ee135e7a7b851c969eec9b66a7b85f7929ee114a727bbf5d949ee1912627b8570909eed3767c7b8b88971eef3766c7bb43d931ee2ade747b84e1951ee3f22647b9155911ee6352787b8ae6961ee530e6560b43dc200490f7166d383dc5904a0f70a41303dcbe6480f709d53fddc2654bf774dbb37ddc75ac9f770cbb3bddc25ecaf77177b33ddc7fec8f770a473dddc231cb7776e8335ddcbee497770bc539ddc2e8ca7770a1531ddc24748777093b3eddc7f0cbb770b6b36ddc576c2ef14dbb8f1d9d6ee13f655bb850a996ee3f5a45bb85e28d142f3772d092cddce3947cc969bb8b71926ee2fd671bb9e02946ee3ed661bb859d906ee17f66f2cbf5dc5b8cbd770b11375dc5fac9d773c053b5dc7dacad771e13335dc2fec8d7751fd3d5dc294c3f595abb8b369aaee2dc64abb8b1a9caee2bc252bba95a98aee162242bbad6d9f2ee2bd65cbb8ef59b2ee17d64cbb8bf59d2ee3fd654bb984c992ee2eca44bb85529e2ee3d4a58bb84529a2ee3ad648bb85b59c2ee2ed650bb8fb5982ee11d640bb868d9fcee19b65f3b8fdd9bcee14f64f3b85239dcee2bb6573b8f0399cee3f0e473b85fd9ecee2d0e5b3b8f5c9acee146a4b3b8f499ccee3f5a533b96a298cee5d0a433b98a09f4ee16ea5d3b84299b4ee139a4d3b85ae9d4ee3b7a553b84ca994ee2b3a453b8b069e4ee12f2593bbd1d9a4eec276493b8fdb9c4eedc7615aea89dcbe6413a9613ba71d904eedc767e3b8b5b978ee640e0ab6b71dc5c84ac754e3b86579d8ee640e08aeab1dc28e4cc772f99231dc325413a97a3b8ba7968ee109e6a3b864a928ee138622aab91dc5ffca477167f311dc26fc84770cf53e1dc5784b877172d361dd90ec987708153a1dca404a87736e10588590ee2cda443b8b1a9e0ee8fb6583b92c49a0ee1622483bad6d9c0ee2bd6503b8552980ee3d4a403b8eb59ff6e3f765fdb853d9bf6e160e4fdb851a9df6e16ea57db8aba99f6e15ba1702a3edc2004f7b717ff2dedd336cd7b75adb25edc7b94e7b71e3929edc5ebcc7b74edb21edc75acfbb715eb2eedc276cdbb70afb26edc27ecebb71e112aedc7eb4cbb7164122edc2904f3b709cd2cedc5b8cd3b717ff24edc58d4e3b7160d28edc20b4c3b70c9520edc8aacfdb708532f6dc270cddb71779067753b6e2ffe76db8b4d95b6e3b1266dbbe1591b6e2fa27adbba6d879dab5b71635356dc2c4495b72595396dc57aca5b73f2d316dc75ac85b71fbb3e6dc29ecb9b70a35366dc7c342ae94cdb847296d6ae9b70c1f2a6dc5c84c9b74d11226dc57ccf1b717f32c6dc78ccd1b708b3246dc58cce1b71673286dc31ccfea160db86429036e150a7f5b92c497d6eb6b66f5b851993d6e2bea775b9f8c95d6e3e6e675b8bdb91d6e52d27b5b8af082c42b6b717ff35adc26fc96b70cf51a645cd6e2ffe535b8fff98d6e136a435b8fba9f56ea9e65d5b8b3f9b56e112e4d5ba8cd9d56e13a6555b85729956e102a455b94809e56e2fa6595b85239a56e2c8e495b8f239c56e128e515b8eb59856e16d6415b8bb59f96e3ed65e5b8af59b96e18364e5b8fcd9d96e3d36565b85cd9996e11b6465b855d9e96e3ef65a5b8b839a96e3af64a5b86039c96e2ab6525bb1cd9896ed8b6425bbc759f16e150a5c5bb308879dad8b7166d262dc5ffce8b7719b2a2dc79dcc8b74ab3222dc5b3cf0b7426b2c2dc34b4d0b715ed242dc5674e0b70b03282dc57a4c0b77b9b202dc5f44ff3716692fcdcf364df372fb927cdc288cef372bb52bcdc258ccf37700523cdd64243b557b9bb4cd96e6e19126b9b85e892e6ee622739b85b494e6e143217d8b1cdc2004873717ff3ecddc66cbb371e7736cdd2acc9b3716cf3acdcd4a4ab371fe932cdc5fa48b370d2d3ccdda66cb3370c8930e45a66edb161d88a4cdc32549e35719b8f2699842a33717ff30cdd23ac8337571b3f4dd63acbd3716e3374dc5ffc9d371e4d3b4dc79dcad374ab3334dd1f948d3725893d4dc5b3cb5370d2d354dc3254953756eb394dc33bca5374f1b314dc307c853708a53e4dd426cb937709b364dc285499370bc53a4dc7a4ca937789b324dc75ac89371f9b33185e26e2d36589b84bd9a26e2ef6489b858390caae13716292a185426e148e609b8f239026e3ad67f1b8bb597c6e3f366f1b86038d4a29e370ae33b8dc90f4c235571b8bff99c6e1a5a471bbc759ec6ed6365b1ba5599a3aad637166d258dc2b8ce63717ff298dc9624c63716cf218dd09acfa370d1d2e8dc2af4da37159d268dc2674ea371e4d2a8dc79dcca3747e5228dc3254f23756eb2c8dc33bcd2376e1b248dc2294e2370c1f288dcb9f4c2373ab7208ddeb2cfc371dd52f0dc7b8c8c916e1b8b719386ebe56761bbf759586ea436661b8eb59186e2d367a1b84bd9686e2ef66a1b85839286e148e721ba19587a4aa43716e3310dc58d484370ceb3e0dc57acb8371f9b360dc78ec98370afb3a0dc27eca83715e9320dc28548837082d3c0ddc6acb0371fad340dc2b8490370c11380ddf7aca0371e93300dc354c803717ff3ff5c5d04bfd7678b37f5c31e49fd767eb3bf5c307cafd7))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x54e78ffd9939e148e44e78b439e39e41e26d66ac73ddd9cd1cf7f672473d039ce1cf17852873c5edcc1cf1f753e6e5039e84ce1f36bfb3c5da4becf426737b3c5edc9ecf1f7537255dd9eface5767b9b399d9e169e47678b909ed9edcce5b6785f79ad9e2d0a4b679826855bae6cf1d8529b3c7a14c6cf156f21b3d109c17dd7d678fba91f92bacf227136b3caadc10854d678fba92acaeacf17ff2ab3c7ffccacf09b522b3d189cf2cf09172cb3c225cd2cf7a2724b3c5da4e2cf526728b3c5c84c2cf7c6720b3c7ffcfccf6a672f33c5f9cdccf57272733c5c8ceccf0cd12b33c24c4cccf2bb52333c7594f4cf5fc73fa85699e708a1672b533c7ffc94cf16853933cc13417cd52678fff9899e15ce426785c289e5af8cf1fff2e33c5c84d8cf6ca72633c5f9ce8cf16852a33c5614c8cf17d12233c2f9cf0cf76a72c33c779cd0cf0a392433c3254d74d70678f589419e198a60679aaf9019e6a6e7fa78af997e9e17e66fa78ae993e9e164a77a78f1995e9e2e6667a78b3991e9e17167ba78b3896e9e3f120b64b5d3c59b4974f6ea739d3c27eca74f0bfb31d3c75ac874f1f6b3ed3c25ecbb4f177b36d3c7fec9b4f0a473ad3c2a1cab4f2d4532d3cbe648b4f09d53cd3c2654b34f2fb934d3c288c934f175d38d3caed4a34f091d30d3c3204834f0d1d3f53c86fcbd4f31f131a35ba9e3f5a4ea784e6928eaed4f16352b53c5f84cd4f0d032353c7624f54f169b2d53c7a6cd54f159b2553c75ace54f0b6b2953c7dacc54f16072153c7c1cf94f087b2e53c79ecb24d6ca78fff9329ea9b674a78ef39529e2fc264a786819129e3f4678a7b1939629e3f5a68a784e69229e192a70a7921e9429e455660a78b619029eae4e7f27bfa897c9e2ce66f278f1993c9e2be67727b02892c9aae4f0a733393d31c48e4f0ab33d93c574cb64f09233593c2eac12c54b2786409cc9e4f5a53278fa89a49ac64f16352193c27ecfa4f1dfb2e93c2fecda4f1d6b2693c5dacea4f1f6b2a93c7eecca4f0a7b2293c781cf24f0a872c93c28d4575169278fff9249e4556712799039449e2d866127bb139049e3c667e278b599789e3b666e27b1a39389e19c21fc0bb13c33ccac4f15f33313c7f2415d146278af096b6af44f17ff2d13c7ffcd44f09172513c225ce44f09e72913c5e14c44f1d852113c7a14f84f0ae72e13c2f9cd84f17e72613d1f1ce84f1fad2a13c2734c84f6a3b2213c7ac4f04f557b2c13c5c8cd04f0cd12413ceadce04f4fc72813d9e4cc04f09312013c59c4ff8f1d652fe3c59ccdf8f384504b153f1e14e677c7a63895f1e156667c785d5881c28f8f09fb3de3d681c17f55bc78bff9af1e3ffe4bc7b9ad9cf1eb9f653c7848b98f1e112e43c78f0b9f71e14665dc78b969b71e11ea4dc7a2e39d71e3ffe55c7bbe19971e150a0ae6a2e3c7ac4f38f1fff2ce3db51cd38f083924e3c9624e38f093928e3c2ce4c38f1de720e3c579cfd8f160d2f63ddf0cdd8f0ae72763c5c84ed8f5cc72b63c3204cd8f21bf2363c57ccf58f17f32d63c78ccd58f08b32563c59cce58f0c732963c59c4c58f1f892163c34c4f98f0bf138635731e14da6cc78b199331e196674c78f199531e156664c78af99131e145678c79c279631ec5a209ecb463c7a4c918f1e032dfa5c31e3ffe50c7bbe19831e15ce40c78b909fd1e192a5f4791559bd1e2d864f4797cc9dd1e13aa5747b1a399d1e3c6647478af99ed1e437e5b479c279ad1e19024b47862a9cd1e12665347869987e2ac68f0a6d21a3c58ccfa8f17cb2ea3ce5b419016d478fff9351eaa8e7547bbe182b9aaa8f080132a3c7ffc8a8f16353ca3d0e1cb28f1e8934a3c2a94928f1ea538a3c2294a28f1de730a3c5f9c828f54db3f23c279cbc8f5c473723c75ac9c8f1d9b3b23c7eecac8f0a7b3323c7fec8c8f0a353d23c2dd4b48f20f13523ca114948f15753923c280ca48f0c873123c5dac848f0c5b3e23d4eac2fd15c478b719b11e3ffe4c478b1a9d11e3f36544784fd9911e3e0e44478fd69e11e508a5847acfd9a11e139a484784039c11e180e504785299811e16d640478bb59fe1e3f065f8785cd9be1e2cf64f87863d9de1e192a5787850199e1e146a47878aba9ee1e2c1a5b8784aa9ae1e45564b8785b49ce1e138653878af498e1e2c520be6a1c3c7ffcfb0f16352ec3dffecdb0f560726c3c279ceb0f17212ac3d7a1ccb0f1d6b22c3c78ecf30f0afb2cc3c27ecd30f0a1524c3c7eb4e30f0bc504165461e2cda618784219061e3f067e878b4e9a552bd0f08013743c5b8c9d0f1fff3b43c58d4ad0f1d9b3343c796c8d0f1ddb3d43c7eecb50f0a7b3543c7fec950f0a473943c231ca50f0a353143d0bec850f1de73e43c5864b90f0a393643d936c990f17e73a43c2a04a90f2f993243d221c890f0bc53c43c7a4cb10f1e033443c768cb7e948878b1a9c21e142a5087849d9821e167640878b9d9fc1e16d65f078fb59bc1e11d64f0785759dc1e2dd6570785ad99c1e2df6470785439ec1e2ff65b0796a29ac1e3f5a4b0784169cc1e2cda53078b7198c1e2c6a430785299f41e3f065d078be89b41e192a4d0785019d41e13aa5507848e9941e2ad2450791d99e41e133a59078ace9a41e140a49078f309c41e2e82510785119841e3b22410795da9f81e19025e0785e09b81e437e4e078f189d81e8f6217f2ab03d881ccc0f0a152303c78ecf40f0b3b2d03c75acd40f1f6b2503c7fece40f0a472903c2a1c7fc9620785e29081e2b8a7c07ac039701e3ad66c0784839301e3e0e7407acfd9501e3c06640784219101e3f067807865e9a552b00f1ffb3403c291c900f20f13803cb514a00f0c873003c5dac800f0c5b33185ffee2dc65ffb8fff9bfeea3f64ffb84f39dfee8bf657fb8eb599fee3ff647fb85239efee41e25bfb96a29afee110e4bfb86439cfee150e53fb85b598fee2ed643fb8fb59f7ee14765dfb862d9b7ee16764dfb85fd9d7ee3fd255fb850a997ee8e161faca2fdc5b8cf3f7163532f2567ee2dc669fb8f49927ee508a71fb9baa8791aa3f7) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8b6aebbcd2dc2ce16d778fba935deac427577a6b3955de406a65778bc4915de2c9679778640965de1166697786a8925de18e60930b8bbc29b4a2ef355f30bbcd4dc82ef15f33f3bc5fccbcef2987373bc574c9cef1e333b3bc22ccacef1ec3333bc5f2c8cef1dab3d3bc27b4b4ef162304b15a9de145e4a77bcab8773ae4ef1f83293bc2d7418856277850a909de3c767c77849d971de3ad66c7785b5931de1a3674778ba3951de3de264778be68254a88ef09733c3bd3a44b0ef1673343bc78cc90ef15f332b05c1de2f1250778ba8824c2c0ef1fb3203bc31ccff6f1e332fdbc22ccdf6f163327dbc5fcccac177b78b1a95ede2bd667b7848391ede3e0e7bb7868896ede3f066bb78b3087bf2976f166d39dbc5b8ca76f16351f5858ede9a2243b785719f6de2be65db78bf99b6de3c664db784599d6de2f9655b78bd5996de3b5645b7b7c89e6de2c2659b784918ab52d36f098524dbc2114e36f0b8528dbc5e14771561b78b5c85fe2836f7a4b05365fade2ef25eb784e18213add6f1e85275bc761418dd76b7857195adeb56e66b7a29e91ade3ba67ab78ec98558ab56f0a6d355bc2b8c956f1d7d395bc2df4a56f463d315bde77453a942b78b719f2de2ffe5cb78fff9b2de2c6a4cb7b45b9d2de3dfe54b78689992de3e2e44b785199e2de2bea58b7845c8a54ad16f1fff245bd6f1ce16f1e05285bc7794c16f17e5205bc7d94fe6f16e52f9bd4f5cde6f1775279bd6f5cee6f50372b9bd8cdcce6f4d67239bd5f5cf66f1e852d9bdccdcd66f15f5259bde55c2fcd73378bff94cdef2ae0c1eb19bc5ffc866f1fff3e9bd54dcba6f57d7369bc5e149a6f1e773a9bc57d415cd55378571994de2ffe4537ad1b9e4de2bea59378f3b9a4de130a493785c29c4de183e51378677984de6a9641379de89f8de16425e37bcbe9b8de5e024e378f719d8de3ba656378561998dec57a46378b629e8de179a5334ad1bc2b8cd46f1fff251bc2b9ce46f0985291bc2e14c46f17e7211bc2f9cf86f354b2e1bcef44d86f1633261bde5f4e86f2e7d2a1bc78ccc86f1ee3221bc774cf06f0ac32c1bd8af4d06f16c5241bc2a54e06f3ebd299a540de2ffe60378fff900dedfae7fd7844b97f5e11ea1e16b7ebc5ffc9faf15f53bebc33d4137d57d78bff99f5e3ffe47d784f39ef5e2bea16ceadebc5ffcd7af1fff25ebc59fce7af15f5048b54f5e1a5a63d78f5890f5e15c67dd7bab39775ee1ae6dd78fa69375e119a75d786669575e2bc665d7845f9175e3eea79d7a76b9675e2f0a69d78ec29275e3f6e71d78eb79475ebdae61d7864a9075e3f227ed784e183032bdaf16cb376bde0143d954ed78ba79db5ecdae56d7a13387edacdaf17ff236bc7ffcf5af17212d6bd5884d5af2035256bc212ce5af164b296bc792cc5af1e33216bc22ccf9af0ab32e6bc76ccd9af174b266bc2aace9af0c732a6bc7fccc9af6561226bddd8cf1af1f612c6bc2ed4d1af1fb5246bc7654100570d7ac739435ec22e60d784189035eb32e5f56bfabdc79c10015f578bff9bd5e3ffe4f57a92b9dd5e3b0a57578f4299d5eb2ae4757bcab9ed5e3c2e5b5784df9ad5e2ade4b57a9739cd5e85ce535784fd98d5efd7643578eb59f55e19125d578b4d9b55e3b364d5784bd9d55e2ef655578ffd9955ed336455790789b95af2af1f7524ab5655e3ffe6957ad2b85f9a92af5e5738abc58cca2af2e7d30abde5f482af1e333f2bc230cc2695e57a49582b8adcaf0801272bc77ececaf0bfb2b2bc5dacccaf1f6b232bc316cf4af17eb25735695e10026a578bff9295e183e7257bcf3831baa4af17ff312bc7ffc84af0b4f3e2bc5b3cb8af09e7362bc7dd498af45973a2bca654a8af0ae1322bc278488af7d973c2bc313cb0af1685342bc213c90af6057382bc75aca0af09fb29735815e2cda40578ecd9fe5e19b65f978eed9be5e19764f9784bd9de5e2ef65797852399e5e118e4797b7419ee5e2d725b9784c99ae5e872e4b9785119ce5e2c0a539797dc98e5e2bba1568a1cbcaed4fe557d9785719765e97066d9784259365e8c9275978f199565e3dc665978b199eb2a8b2f17d13ccbd266c189d59978b369a65e2dc649978bff9c65e3ffe51978bb49865e2e424197a6b39fa5e3c2e5e9784df9ba5e3f464e97b58b9da5e2ade56978b4299a5e17de4697aa6d9ea5eae4e5a9784d79aa5e13c24a9785889ca5e532a52978af598a5e3bd6429785f59f25e2fd65c978ff59b25e12a24c978eb59d25e16d654978bb59925e3ed6449784759e25e3c625897866d9a25e3ff648978aed9c25e3c0e509785fd9825e2d0e40978ec89fc5e780a5f178f5c9bc5e3f5a4f1784299dc5e14a657179e2699c5e16f247178fc19ec5e16ba5b178b94876f2d62f09b9258bd945ce62f0bef298bc5f44c62f2995218bc2784fa2f09af2e8bc28e4da2f7067268bc28bcea2f52e72a8bcc20417f565178fbc9145ea9b67917a2c89645e135e6917841d9245e13c271178bb59445e17d60b10b08bc5ffc822f63e73f0bc5da4bc2f4267370bd499c9c2f17b73b0bc79dcac2f1f75330bc2b8c8c2f1fa33d0bd505cb42f0ab7350bc5a14942f16b7390bdf05ca42f4649310bc7b8c842f09231fea5f05e50ee5c1786409b05eb55a4c178b199d05e708a6182aa0bc26e4c82f52e7220bc27ecf02f1dfb2c0bc2fecd02f1d6b240bc5dace02f1f6b280bc32ecc02f097b200bc5decffcf0a472ff3c231cdfcf083b27f3c5facefcf0a872bf3c3114cfcf0b1123f3c5f44f7cf0ae12df3dba0cd7cf21b525f3c264ce7cf2fb929f3c288c7fa963e7840090f9e2ffe7de78fff9779e81ce6de78bc29379e3b0a75e78f429579e3cee65e785739179e156e79e7a1739679efd7669e786449279ea5ce71e784fd9479e3bf661e785fd9079e3ad67ee78bb597b9e3ed66ee78b4d93b9e3b3676e784bd95b9e2ef666e78ffd91b9e18b67ae78bf596b9ed3366ae7907892b9e2e2272e78b2082fa2a5cf1fad3173c2734d47542e784f09f39e16225ce78af59b39e3fd64ce78eb59d39e11d6) (ReplayFast.packedGroup 6 0x546f84ea991bec5a26346a237c2344f0df1f950486561be192a686f84ea921bec68e706f842a941be2f82606f85e0901be3afa7faf8ae497ebe2d866fafa6a093ebe3cc677af8ab195ebeb07267af865c91ebe3f4a0af8bdd7c29b4b75f15f335d7d8b44975f16e939d7c27b4a75f155d231d58ebe106243af8f268f95afb5f41b72ed7cb1c4db5f1d7d26d7c2714eb5f08c32ad7c774c2f2565afb957916be77a279af8b19966be166669af8f19926be2e6671af84d5946be10d641aeb0d7c2aa413d941af85369fabe15c65eaf95da9babe6eca4eaf8b099dabe16a656af8b119e4bacd5f09fb2357c2fecf55f1d6b2d57c7dacd55f0d1b2557c5fac570172afb05794abe2be662af8bf990abe3c667caf8459972be3b566caf864a932be6eca74af84ea952be530e64af8b6198d1a895f38373dc15e2be13020800ac57c5ffcd15f1fff2457c79fce15f3e57068b542be44e22d44b057c29b4815f62d13f97c5ba4be5f09ed3797c26a49e5f4ecf06405dcbe14da572f842599cbe3c96472f8f199ecbe15665b2f8b199acbe2f964b2f8ff99ccbe77a26e4ea997c5ba4c65f1dc12197c24c4fa5f17892e97c7e242ce16d2f84f6934be2f2a463aba97c7b142d31552f9034994be60ca0ab0a297df58c6509792fa1a1827b2b25f17ff3497c7ffc925f092f3897c579ca25f4c4f0597584be2ffe412f8fff9f8bec59e5e2fa9179b8be105e4e2f8fbb9d8be3c4e562f8497998be2bce462f85979e8be3e5e5a2f85179a8be1a924a2f845c9c8be14667c4ea917c5ffcc45f1fff2117c58e4f85f5e4f2e17c769cd85f0ad72617c583ce85f0b5f2a17c76fcc85f0cbf2217c327cf05f0abf2c17c7afcd05f1e172417c26fce05f0d492817c22e4c05f0a332017d133cff9f16e52fe7c5d94df9f554f27e7d2d3cef9f7e4f21e755f3e1a3667cf8b8d91f3e11367bcf8eb596f3e2ed66bcf847592f3e3e0e73cf85c394f3e180e63cf86a38ba12879f16e33ee7d073cbb9f156f36e7c77149b9f0bc53ae7deddcab9f0d1b32e7c226c8b9f1d6b3ce7c23acb39f090734e7c7c1c939f0d4738e7daddca39f1e9330e7c334c8bf541cfbbc782b8afd9f0d1b2f67c75acdd9f15eb058853b3e14da76cf8b1995b3e196666cf95da91b3e3c667acf855996b3e2be66acf851592b3ec5a272cf8b7494b3e12ba09ecb167db33c859f16393e67d793cb99f5037055f5b33e2ffe4ccf8fff9d33e125e54cf8af39933e2bea0b2ea267c5ffcf19f1fff2c67d853cd19f60cf2467c20bce19f1f772867c789c949d60cf8bff9033e3ffe7f4f8b1c97d3ebc9e6f4f8ed393d3e15ae774f8b0795d3e16be674f8edf91d3e157e7b4f8f0b96d3e137e6b4fa9a792d3e2f6e734fa1bb9583aa69f7e4f31a7c2fbc869f404f3ea7d543cba9f09af36a7c7c949a9f0a153aa7c834c1675554f86849953e3ce25cfaa2a7c27ecf29f0bfb2ca7c75acd29f1f6b24a7c346ce29f17eb28a7cb0dc3de1614f84009053e1742664ebf27d136cc0a15e4fa47b829b2dc9f62d12727c5ba4ec9f235104f65593e50ee0c80b327c5ffc8c9f1fff3d27dd13cb49f082f3527c7ddc949f092f3927c579ca49f0b2f3127c7cbc849f0a2f3e27c7dd4b89f56213627dd5dc989f69f7045b5d13e2c72544fa4c79913ecb1e444fa0279e13e3eea584fb6bb9a13ecf1e484fa43e9c13e2e6e504fa1c79813e170a16f6a027c2b8cff1f63772fc7d0ddcdf1f168527c7c55bcef1f35372bc7c7b8ce2ed678f8fba91e3edaee7b8fa43e96e3eb46e6b8fa1c792e3ec71e738fa5bb94e3e2d0a0ab6b1c7c2614bb1d438f94659f63e3afa5510aec7c5ffcdb1f437726c7c207ceb1f0c1f2ac7c587cd3ed658f85af9163edaee798fa1bb9663e3b6e698f84c2857ba931f1fff38c7d223ca31f530f30c7c5d5c831f0b1f3f47c2d7cbd1f0cdf3747c5b7c9d1f0a173b47c7dd4ad1f6d773347d0ddc8d1f487d3d47c76dcb51f15ef3547c7abc951f1e4d3947c7744a51f09e13147c7c94851f0a153e47c78ecb91f0d3b3647c5cec991f1d6b3a47c5daca91f08eb3247c346c891f161b3c47c5fecb11f1ef13447cb1a41961488f84009c23e2cda508f85649823e2d92408f8b079fc3e3eea5f0fb6bb9bc3e86ee4f0fa43e9dc3e2e6e570f84fb99c3e19ee470f8ee89ec3e3e4a5b0f850a9ac3e2ff24b0f8f1d9cc3e3ad61ddaa987c7ffcc61f420f2187d343cfa1f1e172e87c779cda1f1f75243e5343e8c1e750f84d79543eb98e790eb287c34248a1f1e71215b5e43e192a590f86409a43e5f32490f90df9c43e13aa510f8af99843e2fe6410f842a9f83e3c665e0f84599b83ec68e4e0f8ed59d83e2b9258a8ab07c20c4cc1f1e4d124b5183e2ffe7a0f8fba9683edaee6a0fa43e9283e196e720f84379483e3b5e620fb4fb85eba841f17ff3e07de03cb81f57f73607c775c981f0a373a07c34dca81f0ad73207db5dc881f69f70f4b5e03e3ffe580f858b9a03e3c2e480fb6bb9c03e15ce500fa1bb9803e2fce400f8f929ffde3ba25ff7850a9bfde1a764ff78bb59dfde2c364644abfbc5ffccfef09e123fbd73dcf7ef36672dfbc2854d7ef15d925fbc7c94e7ef637729fbc7dd4c7ef6d7721fbd2ddcfbef4ef72efbd27dcdbef75f726fbd0ddc183d75f78b71957ded6ee65f78489917de132679f7b4fb967de7496081eb4fbc7934452d49f78b719c7de150e51f791b4987de3ed641f785669fbde2d9a5ef78bdf9bbde17f61faca77bc2004edef09072b7bc341ccdef1d6b237bc2dacf5ef0d1b2d7bc77acd5ef0a1b257bc5c44e5ef0a41297bc3184c5ef16b1217bc7bc4f9ef1e4d0bdf573de14da6cf78f1d933de167674f78eb5953de3ed664f7868d913de2fd678f78b88963de18c268f7bdbb923de3eea70f7ab10943de190260f7943b903de10967f778f2597dde3c666f77855993dde2f9677778ff995ddec5a267778b7491dde135209ecbdbbc32fcb6ef0c9f0f785adde42a27376a5bbd0ddc2d6d73778b3694dde2c6a2bd0b1bbc2fbc86ef43b730285f5ded4ee)))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17df31dfc7804877f1f6d3edfc2754bb7f084b36dfc312c9b7f0a4b3adfc592cab7f1e4b32dfc78cc8b7f0d333cdfc5cccb37f08b334dfc2acc937f167338dfc7bcca37f080b30dfc342c837f0aab3f5fc5eacbd7f1e0b375fc352c9d7f0b8b3b5fc31ccad7f1dab335fc7fcc8d7f16e93d5fc7ba4b57f44bf355fc3464957f0b19395fc2464a57f0c19315fc5ad4857f1e593e5fd32fcb97f1671365fc7e24be3d4cbf85719d2fe2f1254bf85b2992fe2b2635d4a25fc7ac4f17f17ff2c5fd5cfcd17f553f245fc7e84e17f1719285fc59c4c17f1789205fd2cfcfe7f09312f9fc7ff4de7f0b09279fc2d44ee7f17093a9f55cfe3d62673f857191cfe16fa7b3f8f8c96cfe2c266b3fbdc192cfe3d62733f857194cfe2f12633f8b9290cfe12627d3f85b2974fe16a26d3f8584934fe2ea6753f85ac87ea2aa7f1699329fc5ad48a7f0a653c9fc5994b27f0d31349fc5fd42ac5493f8f589c4fe14da513fbaaf984fea07e413f85a49f8fe3e925e3f8afb9b8fe3c1e4e3f8b009d8fe11da563f8f74998fe2be6463f8ef99e8fe2fe65a3f8ff99a8fe3c664a3f86999c8fe1166523f8559988fe2ce6423f8bc59f0fe3c165c3f86399b0fe3c964c3fa41f9d0fe2ce2543fb83b990fe18aa443f8aea9e0fe13aa583f849a9a0fe1a6a0a98a41fc7e84e07f1ec5044c540fec9be603fb7ef900fe15c67fdf850997f7e3f7e6f6eb7efc7ac49fbf0ae33befd377cafbf164533efc567c8fbf772f3defd18ecb7bf73df35efc5ba497bf62d1246f5cf7e2be653df8ef998f7e3c6643df86999f77ec68e5ddf8f059b77e3afa3d10a6efc29b4ebbf0ae32aefdbdbccbbf17bd22efc25b4f3bf7edf2cefd237cd3bf16e924efc57cce3bf1e3328efc58ccc3bf167320efd517c19017edfaa6f97b7e3c666edf8b1993b7e2ce676df864095b7eb5be66df863991b7e11667adf8b25918eab5bf1eb1356fce0dc95bf1671396fc7e84a5bf1ec5316fc7e2485bf16993e6fc24c4b9bf1e0b366fc770499bf0d333a6fc77cc2dd154df8425918eac9bf1eb1226fc29b4f1bf0ae32c6fc3514d1bf0c7d37b75237e3d6270df85369437e15c660df8aae9037e2f827f5f9a5097d7e19026f5f84f693d7e6682775f8b1995d7e1266675f859991d7e2f7a7b5f863e96d7e3c666b5f869992d7e2e66735f8fd994d7e2c16635f8fc590d7e12e67d5f862a9757ee0ee6d5f8b389357e3f42752ebaafc29b4aabf0ae332afc7ffc8abf16ed3cafc590cb2bf1e4334afc57fc92bf0c9738afd057ca2bf1e3330afc26ac3cc5415f8b199f97e19025e5fa82f9b97e2dd24e5f9aaf9d97e437e565f8f949997e2d52465f85779e97e3f5e5a5f850f9a97e2d0a4a5f86819c97e3bc2525f8f929897e3fb2425f8fad9f17e3ad65c5f8f1d9b17e120e4c5f8f839d17ea30e0a14aa2fc7ac4c8bf0bc1222fc5f04f0bf16e92c2fc5fccd0bf08b3242fc31cce0bf38373ccf5417e6fe217f2b02fc29b480bf0ae33fcfdc67cbf3f0aed37cfc5bb49f3f16433bcfc790caf3f17e333cfc7f8c8f3f16373dcfc56fcb73f1f7535cfc7ac4973f699f39cfc5754a73f084b31cfc592c873f1e4b3ecfc78ccbb3f08b336cfc2acc9b3f16333acfc59ccab3f0c7332cfc7fcc8b3f532f06405e67e2ce2599f8fc4824c2d33f0b9524cfc9fbc3cc5719fa08f9467ef53e619fab4f9067e3fe67e9f855997a7e3c966e9fbb4f93a7e3eea751ebb4fc283ce23d569f853699a7e2dd2469f8ba491c7af53f1eb12d4fc29b4d53f1615254fc7854e53f0915294fc787cc53f175f214fc757cf93f09d52e4fc7dd4d93f084b264fc312ce93f164b2a4fc78ccc93f0d33224fc22ccf13f16732c4fc5d2cd13f0d4b244fc31cce13f6f1f284fc59c4c13f1fa1204fc7e24fe3f08b52f8fc2fc41a616f1f8f5893c7e2f12771f849895c7e1612671f8f8482ed28e3f0a6d3d8fc2b8cb63f711f358fc7dd4963f5e4f398fc7ef4a63f087d318fd547c863f17c13e8fc3204ba3f1633368fc78cc9a3f084b3a8fc32543ba9551f8aea9947e1096451f8f199e47e2c66591f8ba59a47e1902491f84e085ed2e23f089f288fc5afcc23f08bf29175047e3d627e1f85369787e2e026e1f8f809387e1122761f86489587e17ae661f866b9187e3c627a1f8fba9687e3f666a1f86399287e3c66721f84599487e2f96621f8bf99087e2c967c1f8b749707ec5a26c1f8aea9307e2aba09ecba0fc7ac4a83f17ff320fc7ffc883f6f6f3c0fc5a84b03f09a1340fc31c4903f0ac7380fc5f1ca03f0ca7300fc259c803f0c013ff7d7dbcbfdf172137f7d33bcefdd4fef8aca85752efdf0a6d2bf7d4bbccfdf79ef23f7c5f2cf7df1fcb2df7c20acd7df1e3325f7c34cce7df173329f7c57ccc7df084b21f7c26acfbdf1f8b2ef7c21acdbdf16e926f7d9dbcebdf095d2af7c3254cbdf09d522f7da6443ba979ef8536967be13da69efa377927beedde71ef8425947be3c9661ef8f19907be15667eef8bd597bbe3fe66eefb3b793bbe12ba16e8bb77c29b4addf7cef3377c79748c7546ef85369ebbe3b565aef84599abbe2fe64aef8b259cbbea75e16e8a977c29b4c5df2d092177d13bcda5d7cefb3b7973be2f566cef8f199eeba99df1d7d3a77c5724a9df62d13277cb914153144ef8be59e3be105658ef8f199a3be2e6648ef8b059c3be135650ef8435983be58e240ef84e29fdbe16fa1698afb7d0ebc2b8d6f6fbb9793dbef6de436ebbb7c3154aedf1e5d33b7c2b8c8edf351504b15edbe2f965b6f9a509adbe3c664b6f85909cdbe2be6536f8b7498dbe2f82463aa1b7c7ac4fadf0ae32eb7c5ffcdadf1fff26b7d96bceadf1f4d2ab7c2334cadf0d0f22b7c237cf2df167f2cb7c245cd2df63af24b7c7edce2df17213d37545be3c5a616fb357821b282df1e2d3f37c21b4bcdf09fb3737c2fec9cdf1d6b3b37c7dacacdf1ffb3337c291c8cdf0a8728575e9bef75e5a6f8f199a9be2c664a6f8f859c9be3d16526f8ee5989be1902426fa2379f1beb0de5c6f8ed59b1be11664c6f864a9d1be2fe6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd5418eb2a55061a12e5418498a950612a2c54185a8a15061612f941850fae5063d0ad941cf80a65075a02e94184beaa5061086c94184fea25068272f141860cac5063f5ed141864ca450610d2e1418b01a85063e4ac1418f64a05063bd2fe4196c296bfb7c8317ff6f20c7ffd3c838c417720c5dd55c831f756720c769d1c831dbf7b20c2afd6c83089f6b20c22fd2c830a2f7320c785d4c8309bf6320c22e50c830a337d20fd1057483ea416d20e5105348369ff29ff7a90614daaa41859ab29061a6a8a418640bc9062c66b2418499b49061666924195dab89063c66a2418699b09062e6682418425bf1061356bc418b35b71063f169c418435bb10613aaac41bed7b31063cba0c54c620ed105e88334a16fc06d1066942d441ecc0b9103288317694fc0791077082a441b9ffb110614da84418eeabe106f7fe2f8adc20db7fc117dd8418f58a610614dae8418448aa1061922c84185eba21062c6ef041866bac1063c62d0418fbaa41063f66e0418639a81063c66c0418459a01062f96ff818b25afe06e442df8198d8829b33f038f8177c0c5cbd5f030d2f67c0d77fc145d8f818536bde0615c6b781ea80b5e062f7a978184beb9e0616faa7818ebeb1e074d0287818f64bee0614dabb818571b6e062ffe9b818fffbae07f302ab818f21b2e061a868b818effbce0619feb381864bb4e06146693818afab8e076602a3818eeeb0e0618868381d180bf606190ebd818f42b76062ed69d81850fbb60618b6ad818640b360617d28d818b19bd6061266b5818f94b56063c6695818699b96061356a58184c5b1607ac0285818fd285be3f303c9815cc0e6605b3036dff044f6660614dae9818640aa6079e022dd0e4c0c5ffd13031fff78c0c5dd563031f7568c0c769d23031dbf70c0c2afd43030c9f60c0c32fd03030ad77f40c7afd7d03089f6f40c22fd3d031e177740c583d5d030b5f6740c26fd1d030a337b40e32056d03a3016b40c77752d030cbd7340d553cde69a6818bffb1a063ffe8681dd00bea070902ba818bbab6a063eea9a818ed3baa063b7eaa81855fb2a06193e8a81865fbca0615aeb2818f5fb4a062b7e9281845fb8a063c2ea2818b07b0a0616be828184dfbf2061466bc81c640b720746029c818eeebb206197aac81aaa7b320696726f34c640c7a15e9030bef5a40c3205a9030a6d4a40c32cdc903797d5240c2acd89030bdd1fcc6120614daf8818571ae2061902d8818b19a62061966e8818f19aa2061566c8818645a22061356f0818515ac2072e02d081cf80a42063b0ae081e780a820613dac0818b21a02061a86ff01eb00afc0615dedf018b3285ee33e030a6d7780e3c055e0309ed6780c2f7596018f018bffbdc063bfeb701867fb5c061466c700cb80c7ffdce030c975380d37fc3c2dc7018536a1c062ffefb01e580aec063bbadb0185eea6c0613daeb018effaac062beaa300e580ecc0516034dff7980c22fcc3b9b3018536b4c0615c693018b21b8c063c86499ed180c310d86030c874180c5a1dfa03176b5e80c23adba030c5b4e80c7fac5451ed01a59c922d35a03652d0f83734062ffe8d018fffbd4062d8eb5018afa8559baa03c6014a80dc8e5ca030a6d5280c2b8d8a03e9014280c31f5f2034c395c80c7a65b2030c65054c664062aca0962f480c29b552030c816480c58cd12030b337880c32cd62031e336880c5ccd22030ab37080c582d4203162b6080c26ad02030c0b7f00c21ad7c030a2b6f00ddf453c0316657700c32555c03d6016700d27fd1c0309ed7b00c2f756c0351ff20d77580614da96018571b98062c86a6018f218598b8c03e8014300e6805f403159f5d00c317db4035dff044f6680614daea018571aa8074402ca01843ea28062d7ef2018fbaac80642aed2018f19a48061296e201864a832d3440351ff6100c29b504030ae37e00e3005780309436e00c55b5380337377600c33cd580316cb6600d875c2f918c018536bd0061902b4018b19b5006166694018659b90063c66a4018b99b10061566840184d5be00610d6b8018515b600613da9801841e906bbd0030a6d5400c2db59003176d4400d77fde003089f5800c22fda0030bdd4800e00041901e0018fd9a80061356c001960a834c3000316333fffc2cccbfff0cb337ffc78cc9fff17333bffc2accafff09ab33ffc21ac8fff0a2b20d75effe14da5bff86409affe2baa4bff8f2e8aed2e7ff3737042554ffe169e63ff8bcb90ffe199e7dff8f67977fe3eea6dff8640937fe14da75ff8659957feac4265ff8559917fe17ba79ff841e8fe62b3ff163d34ffc58e4ccfd49ff841e9c7fe2d860a9ca8ffc22fcc3ff1f752b1c507fee4ee166cbf7fc78b4bdff0a0323c85bbfe2cda4eff846e9dbfe2dba0842ab7fc5b8ccdff086d237fc31b4f5ff092d174856bfe2cda6aff8b7192bfe1a3672ff8f2d94bfe3eb662ff866d90bfe3bb67cff8ffd973fe148e6cff8f78933fe143274ff85ec953fe2ff264ff848e913fe120678ff8b5c963fe3d2668ff8ee2923fe3f8670ff8fbe989daa1ff0a6d307fc59cc81ff09733fbfc78ccbeff173337bfc57cc9eff0b333bbfc20acdc9d577f858899dfe2e22477f85268a702f6ff0b6b0aed56dfe3d626b7fbebf92dfe2be6737f8f1994dfe2c66637f8b3990dfe895e0c80bebfc7ac4baff0a6d36bfc5ba49aff62d13abfd3b3caaff0c8132bfc26a48aff1dc13cbfce0dcb2ff09ed34bfc24c492ff082b38bfc7e246389517f8536985fe3f66417f86399f9fe3c665e7f84599b9fe2c664e7f8be59d9fe2fe66e4eab3fc2934796d667f8eaa919fe3d627a7f8536969fec0be6a7f84da929fe9f7e727f8b80949fe3e02627f8448909fe19227c7f8bd8971fe3f626c7f85eb931fe2c6e747f8f18951fe3f66647f8639911fe14e6787f8f19961fe1166687f8559921fe2f96707f8bf9941fe2c96607f85d5901fe2dd27fbfb16897efe13da6fbf84ae9f3ba9f7f1eb13bdfc29b4af7f493f33dfc58548f7f1e153ddfc2454b77f1eed35dfc787c977f175f39dfc7b7ca77f) (ReplayFast.packedGroup 6 0x1e336b30c59cd2cc31f0b7330f9c854cc316316330c21cd0cc30d337d30c2a2d74c3b7a16d30c21e534c30ab97530c2c7554c3d4616530c29743c798a618b95bc9863e56b2618f19b4986116692618b39b898618e6a261f390858c384c30a6d4130c5ffdf8c31fb35e30c322db8c3172b4e30c26add8c316315630c21e598c31d654630c2c75e8c316635a30c31743c79d4618536a51862ffee4618fd9a918610e6c4618639a118614e6f8618f19ae1861a66d8618459a61861566e8618f45aa1861516c8618f95a21861756f06184e1ac18610f2d061858ea41863c7ae061862ea81862bf2c0618fd28598b00c3df817fd0cd744756dbfa18536b7e86163a17c8cfd0c7ecddf43160b57d0c58c59f430965044c63e863ffef7a19156832836f4309c30fdc75e863b9a17f0cbd0c7e85cf431f8953d0c5e456741c7a18b36a1e862dc6fba18af5aee863fd6dba18eb5a6e8611d6cda0f5d0c7bc557432c9965d0cf814bef58ba18f58bce863f423300d9d0c7735a7430d3149d0c5fc5c743087351d0c34cc16e5c3a18b36a0e862dc6fda18af5af6863fd6dda1984ca76863ad6eda18475ab6862f1ecda18ffda3686148ef5a18b43895536b43a3016ad0ca5a52b43266972d0cc8554b43171162d0c2c450b430b997cd0c598573436dd9050a766861a1699a18585ba6863c66a9a18699b26863f6689a18f39bc687ce420d30d8d0c30e5a343335148d0cfcc42d31e1a18579a86863c16c1a18be487a6303431d8511f07fa863e4af6a0df50c5f2dbd43082b4f50c78cddd4317335750c7ecd9d4309734750f9c841261f6a19440828536d430a6d6b50c2b8d2d4317ff7350c7ffd4d4316ed6350c290d0d4316437d50c790d754309436d50c350d354317e37550c7f8d55431d676550c5d9d154309377950c763d6543165f6950c20fd25431d7f7150c57fd4543156d6150c77fd05430cff7e50c325d79430a336e50c3525394308b97650c57d55943f8a16650f52842e7d8ca18f58bd28611a2b4a18ba88cc03a9430a4d4a50cde0dc9433a955250c21b5894335e106366128612420c80fc50fa285714309776c50cd1953143163d0f677a286150ac720d450e0285914309734450c5ccde1430b335850c58f5a143bc214850c7b3dc14309315050c7a1581434751050f602862c7aff218f67afc863d0adf218ec2a7c86143eef218577abc863d62cf21f390a3c861a62f7218498adc861722d72185a8859c32e4336c57390df4bc3d61a7218fc29684b8e43163d4390c7b3df643bc215d90f7885b6430aef4d90c7615d643a3015590c25f59643d1214590f9485e6431fb35990c21cda6430a734990c78cdc6430d335190c2acd8643080b4190c2bcdfa431e0b5e90c2eadba4317c94e90c598dda4316655690c99a59a4329694690c5c45ea430b115a90c5e85aa43c0214a90ddf442e5de5218498a94872242c5218640a14863ea2f921850fae486642ad9219334a648652d2e9218b88aa486a136c9218630a24863de2f1218452ac4861a5a6f7ae890ceadd224326697090ca5a5424317116090c2c45024317a17f10f00857c43b0210b9777887ec429e21d110bb886756eae218b19b38863c668e218b659875bec431eb15b10c7ecdac4308734b10c29cdcc43ec215310c78cd8c430d334310c2acdf4430a1f5d10c59cdb4430a8b4d10c2eadd4431e855510c598d944316654510c7ee5e4430b915910c59c5a4430d094910ceca5c4432fe51ac4688863f220d30e110c58cd044316737e10ea0841901bc218f58b70862f129c218fc4b6083d8431fb35610c29cd98431e334610c2acde84316335a10c7a2da8430bab4a10c3205c84316635210c7d4588431fa50f7c610875a02f8218421ae0863c062844ec10c7595304316717410d699dac01a8218f58b2086706e88218698bc08617221670d810c58cda043ffc14810c78cdc04316655010c26adac01c0218b30a0086dbb26c30ffe0c58cd7f830b336fe0c78cd3f83173377e0c33cd5f83160b67e0c302d1f8317c93be87df072f82b7c1d3e0b5f062e9ee7c0cbe0c2efdcf83df8120d769f063ffec7c1efc0a1f073782fbc1a0d7aef062f4edbc1d5e08245b378317ff75e0c59fc835dabc18519b2f062bea8bc1d9e0bcf062afe41aed9e0c2005a7831e8149e0fe705c783cdc151e0d06bd87831eb141e0c2b8dfb83174d5ee0c7d35bb830ccd4ee0c343ddb8308df56e0d758c117dcdc18b36a37062dc6f5c1860ead706143ad5c1853ea57061526e5c18b49a97063bdac5c1b287a1707da02a300fce0c7a1573831d856ce0fa705338317ef20d77a7079382a9c18eb79860b93831eb144e0c2b8de383618358e0c2334c3add1c1d680a470652d2e1c1d180a87061086c1c18588a070612fafec184feafb0612c2dec18f5aa7b0610eaeec184e6abb06185acec18fd6a3b0613f6f6c190b4877eb6d831d856b60d875c3add96c18536b9b0615c6a6c18bffb1b063ffe86c1ec20beb07d182bac18fdeb6b0610fa9ac18409bab061826aac18b33b2b062dfe8ac184ffbcb062efeb2c18b8bb4b062d7e92c18697b8b061466a2c18afab0b06117282c18fbabf3073982bcc1ca20b7306b3fe0ccece60c7ac5d9831fa15660c3205998316334660c24cde9830b335a60c78cda9830d334a60c5ccdc9831fb35260c7d2d898309734260c59c5f18317895c60c24c5b1831f094c60c2c243f69e8c18f58aa30614dac8c18571a23062ffef0c18fffac3077c82d0c18521a43062fc6e0c18ff1a83062ecec0c1849ba03063b1eff418b2fafd06107edf418ebfa7d062bfeef418ab6abd062edacf4184f1a3d063bfef741867fadd06192ed7418adfa5d062e5ee7418519a9d062beac741845ca1d063eeafb41d980aed063bbadb418b1ea6d06a7feeb41c7c0aad063f42cb418640a2d062c66f3418499acd061666d3418659a4d063c66e3418699a8d062e66c3418559a0d063f66fd418b05af5061356dd4184b9a75061816ed418515ab507ac02cd418b38a35063f4af5418b32ad5062aca))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9c5195c0bb1463ffeac518b1e8279b98a3166d4628c5b8de8a31fff5a28cae05a8a309e74a28c3255c8a36ea75228c2f9d88a3ff914228c5715f0a30a155c28f4145b0a30d034c28c780dd0a30a035428c586590a31e934428c2475e0a30cfd5828c34a43f31d051a3c8a414616eae051847ea81461a52c0518f44a01467d820a58ffc8c7ffd7f2369ff0af377e463d629f918571bbe463ffeaf918ba6b3e463e9a8f918466bde46199ab7918ad8b5e46176297918af1b9e46122ea791cf88b1e46136a87918f16bee47fe22bb91e048b6e462e9e9b91df48bae463c32ab91d6c8b2e478f428b91c9c8bce463e0eb3918eb5b4e461a362b80c9c8c59b5c72316e351c8c310d8723084341c8c33f5fb2308fd5ec8c780dbb230a034ec8c7a4ddb2371fb048e6b6463ffecd91b85aa3647bd22f591da48ad6462b5ed591b03ba5646437ee591851ca96461952c5918af9a16463be6f9918f19ae6461a66d9918405a66461a16e9918ad9aa6461a96c991840ca264610c2f191e0c8ac64613fad1918aaca46463ab2e1918bd2a86463d820930e0c8c7e0d0323097d7f48c32542d69be91b4ff858bbbd231fff4f48c7865dd2334a15748ed2459d2315af4748d81dded230a395b48e4a45ad2309fd4b48fca45cd231e335348c76cd8d230bb34348c202df5230d0b5d48c2385b52308194d48c7565d5230b595548c22a5952317a54548c5b441261f29184d9aca462be6d29184a5b224325230a6d7148c59b545231f836148c5a75052347917e48c75ad792316076e48c76f53923085d7648c27b559230c956648c5b0d19231ff57a48cdcdc2d95b4918b36b52462c6a94918681b92463bc2a4918fc1b1246c64e84918b4ebe24619fab8918fd6b62468f2298918eb5ba24615f6a891bbdb820b391230a6d4448c7ffde123384f5848c28e5a12309ed4848c7ba5c1230c9d5048c7c749b21c091dbb0a0246a56a20f0ff88c77757e23163d6f88edd842e9d9f11845fbbc463eeaaf11a6ffb3c4619028f118536bdc46172ab711e188b5c46cf369711b802b9c46cdaea7118425b1c462c9687118ba7bec463c66bb118459b6c475a029b118ba5bac462f96ab118639b2c4645228b118edabcc46176ab311854ab4c463d82931184f6b8c461262a3118b2e8b05386231ddd4188c58f5fa23df815e88c5d3dba231fcb4e88eb405da230d335688c210d9a231f4b4688c27f43b69f5118f38ad4461a5ad5118452a54468bf6e5118eb5a94461976c51184bda14462ef6f9118583ae446436a6d9cec88c5f2d3223082b7488c78cd522317336488c7ecd122309737888f9c855041b11185dfb4446f1a2df80c888ee0454221e1118542b610342231eb16088e75850223c6117f08e98457c231e056f08fd8453c231d857708dbadd5c231f6f6708c315d1c230d2757707d8463d62b6118bcbb5846199e96118613b98473dc2084ed308ee8450c21c6118f0ca20430c23178f7d08f0e847e01ba118f58b68465c529a1194b4ba8476ec2aa11d390b28476b428a11990abc8462e22b2118588b4847102292118bd0b8846125ea211842bb08461a5e82118b13bf046150abc118626b7047bf029c118be5bb0461056ac118515b30463c668c118b99bd0461566b4118fd9b504612e694118659b9046756ea411cfc0b1046706e84118b38be04613e2eba0dc08c59b5b02316e34c08c29f5d0230acf5408c23bd90231d855180620463d62f011c7f0ac0462d42d01184d0a4046184ee0118633a80461a4ec0118ec2a00474602ffe184beaff86107adfe185eea7f87bf02efe1b8f2abf862f96cfe1941887a631fc3a3e17bf0f07856fc317976bf0c575d2fc30c5773f0c76154fc3296963f0edd850fc317117df0c335d77c30a856df0c313537c3df8175f0c5e8557c31f7565f0f610517c317cb79f0c335567c3175569f0c78cd27c333b171f0c252da381a3e18536b0f8615c683e18bdebf7863f7abde1843eb778618fa9de184b6bb786199eade18fb7b37874e428de18ec2bd78652d2b5e1dbb0b57862e2295e18588b97862d7ea5e18542b1786189a85e18bd0be78612c2b9e18fbab678713c299e1cb60ba7862eaaa9e1f0d0b2786462217b4c4f0c2e55e3c317b558f0c5d2da3c31e3348f0c33cdc3c3160b50f0efe843d31c1e18f58a0787bec2fee18427afb87d5c2dee18f02a7b862d0aeee18627abb87bf02cee18626a3b862f96f6e18415adb861456d6e18f19a5b862e66e6e18559a9b863f66c6e184b9a1b861966fae1f390aeb86756edae18498a6b86cf26d720f570c7ac555c380616570c2a1515c3083d7970f7e0565c30c4d6970c5f2d25c3082b7170c28ad45c31e336170c5ccd05c30ab37e70c7ecd79c30cf36e70c582d39c309737670c302d59c3086b6670c32cd19c394e17a70c5f2569c377d16a70c7e84baed94e18571b93862dc6a4e184beb138616fa84e18621be3862c26b8e18f83b6386150e98e18b43ba3861aa6a8e18eb5b23863ed688e18475bc3861a36b0e18523b4386167690e18ff5b83863d26a0e18b88b0386162280e185e2bfd86142abf618f448e603bec3806167b067d861966ef618559abd861456df80e7b0c2a15aec18f619318bae83eec30c893fab6dd86a56a8420ebb0c7ac52ec3083d73b0c2f754ec3df8163b0c31350ec317cb7db0c20ad76c30a2b6db0efa8536c31e3375b0c5ccd56c30ab365b0c582d16c3097379b0c302d66c30cb369b0c320526c31f5171b0c354546c371e561b0dbadd06c316717eb0e8c057ac31fa16eb0c25f4efa19d618f58bb58615c6ad618ba6b3586199a8d618fdfbd58610feb5618ba7b55863ade95618ec2b95874602a56194b4b1587bf02856184bebe5862e22b9618be5b65862f4299618f19ba5861296a9618b5ab25863eaa0ab4c4b0c793de2c334650adb6c586184ed1619a328571b22c335150571785862e9ea1619a3287edb82c30a6d40b0c2b8dfcc30aed5f30c2f8d6d41de61b0eba7986543ab7a0f730c29b55cc317ff6730e29851cc309c37b30f09856cc3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1da15838c2e85a0e316c74838c5e9dc0e31d815038c344580e315eb4038c5fadff631feb5fd8c75adbf631f6b4fd8c23addf630cbb57d8c25ed9f63177b47d8c7fedef630b075bd8c291daf630bfb4bd8c5a1dcf63b5b153d8c32558f63abb143d8cd285f7638f315dd8fef45b7631da74dd8c2735d7631e2d0fd66aec614dacbb1864aa2ec7d062f3b184e6acec62b9ad3b18fd6a4ec723a2e3b18f16a8ec63cdac3b18b61a0ec63b4efdb1c458af6c63eeaddb1ab10a76c6cf36edb1bcabab6c6172acdb18f19a36c68d5af5b19c3d980e36b631ddd6ad8f7e052b63b35172d8f1e854b63084362d8c7f2d0b63bea17cd8c769d736321b56cd8e5b05336309fd74d8caadd53630d3364d8c254513631f7578d8c2f0563631ec168d8d8e7523631f4b70d8c21d543630c2d17dc706c7bf2281b1fa98bfac70d62beb1d758bd103bd630a6d4f58c7f75dd630a3d04f66bac63d62ceb1efc0a3ac62f96f6b18415adac77d42d6b18f19a5ac62e66e6b186a8a9ac63f66c6b184b99ee0b0d63c0b17d58c7ac575630a6d6d58fe2c535631f757558d58855563679b6558ddadd15630b957958dc0156563084b6958c592d25631e337158c22cd456316736158c5f2d056317ab7e58c31cd7963e7216e58d9dbd39630d317658ce0dd596309316658c59c519631dc17a58c7b05696315f16a58c2fc5296359e57258c2a55496309ed6258c588d0963165d2a3c7e2c6192ab8b1f418b62c63b9a98b18ae6ba2c723a2a8b18b61b22c7ee6288b18fd9bc2c61096b0b184d5b42c613aa90b18ab1b82c61782a0b18eb2824c381638f314058c3255fe63efd15f98c855dbe631e334f98c26adde630c815798c2ccd9e637d1920d763cc63eea3a8efb98c78cd6e6316736b98c5ead2e6320417398e45854e6338376398c558d0e630a737d98c2acc1755bb318fbab6cc6ac429b31b9ff880d3d6630a6d5598c7ecd9663084b4598c26ade663e0015998c34c5a66309d54998c7595c6631e5d3c9768cc614dac3318640a0cc62c66fd318499af4c7f262dd318f19a74c61a66ed318f36ab4c61096cd318fc5a34c618aa09d4fa98c26d56a631e2d6a98e5b452a631ddd7298fc0c54a6317696298e99450a630c9547187e4c614dab9318571b64c62c6699318599ba4c61966a93195dab24c63c6689318b99bc4c61566b1318679b44c62be6913184d5b84c610d6a1318515b04c722c2813184f6bf8c62ac6be318b11b78c612ba9e318b09bb8c62dd2ae318574b38c6158646d0c718ed8c5ec63ced177e86d8c7b862d631f318a58c6cd5ec630f318ffe454c63fa316318c7eb50c6309cd7de87e8c62cdaba318b71b68c613f69a318afdba8c63ad6aa3185b5b28c63cb68a318ffdbc8c6148eb23185adb48c729a292318b4eb88c63f06a2318681b08c63c0682318b0cbf0c63d26bc318fe288ecbb863166d4e18c7ffdd863f8315618e90c598631de74618c340de8631f835a18c5a75a86347914a18c75adc86309fb6218690c6cd5ec4318fd6a10c6139ae830fc18c28e5706398316c18ef544b0ed9831851ca20c3d06322ab5418c5b0d90630cc348e8620c6a8be513af818c7ffd6063f3d16818c279d20630c957018d9abd40631fad6018c2735006322ab7fe8c5b0d7fa30cc36fe8e47453fa3fbd177e8c29b55fa317cb67e8c7f2d1fa3082b7be8c78cd6fa30d336be8c5ccd2fa3084b73e8c26ad4fa31f8b63e8c21ad0fa3776f04ea7ef466e6ebbd18425b6f4613aa9bd18536baf464556abd18b61b2f4613da8bd18f2e9b923e7a316e359e8c7ffda7a3163549e8d1f1dc7a3c09151e8c83c587a31fad41e8c7fedfba30c075ee8c2735bba31d6b4ee8c5daddba309db56e8c2bed9ba3090746e8c7c1deba31e475ae8c3255aba322ab4ae8dba9dcba31f4352e8c2f9d8ba3c9d142e8c784df3a31e035ce8c20b5b3a36b774ce8c7825d3a30c0954e8c20a42ef1c9d18b71a27463d26f1d19818ac7462f9ad1d1868490adb23a30a6d70e8c2b8d43a3ced160e8c27b503a308557f68c27557da3084b6f68ca7553da31e337768c588d5da317ab0b0973b462f968ed1df50bdb463c66b6d185e0b5b46109609d4cb68c7ac5cda3a0d15368d1f1d8da3c0914368c7eb5f5a309cd5d68c3255b5a3a2d14d68f7e05d5a317cb5568c20ad95a30a2b4568c78cde5a317335968c2acda5a31fb34968c25cdc5a30cb321bf68b463ffec2d1b753a0b464556fcd185f3af3463e86dcd1d268a73463e0eecd18643ab3463ad6ccd18bb5a33463ff6f4d1862dad34729a2d4d18f1487fa329a3166d7268dfbfc1239a4d18b36b13462dc684d18b1abe3461886b8d1c9c8b634766a298d18529ba3463ad6a8d184edb234615f688d18483bc346105ab0d18f7eb43463c1290d18604b83462f3a1778d068c59b581a316e34068c58d5fea3a6515fa8c310dbea308434fa8e4e45dea309fd57a8c340d9ea3b15147a8f4d45eea3b3515ba8c75adaea309db4ba8c2bedcea309fb53a8c241d8ea31fad43a8d2eddf6a309cd5da8c294db6a3082d4da8c7bf5d6a30c9555a8c8aad96a31e0945a8c3025e6a3179d3f5b6cd463ff69150e9a8da7fd26a315cf71a8c28e546a3607761a8f154506a334a17ea8c32057aa30a6d6ea8c58cd3aa30b3376a8c78cd5aa3173366a8c57cd1aa309ab7aa8c21ad6aa3384f6aa8c7ba52aa3916172a8c27b54aa3089d0ab171546437e85518654be5462be6b9518f19b65462ce699518405ba5461a16a951f390b2546103289518498bc5463d821d58d8a8fb145a2a3163d70a864546148e2d44f0a8c5e3d42a31f8f60a8c30e502a3df817f28c7f2d7ca30a2b6f28efa853ca30d337728c2acd5ca30b0b6728c32cd1ca30c817b28f64456ca31dc16b28c7b052ca391117328c56942eb1a6518b1ab19463e0e86518443be946150eba518b43b69463ad69a5185b5ba9463ed6aa518475b29461a368a518f2dbc9463f76b251853db49463ff692518523b894616b6a251859db094617f682518ff5bf146146abc518fd6b714798a2) (ReplayFast.packedGroup 6 0x9d898b36bb6262fd2ad898ff4b3626ddfe8d898bce82473eb130d4d5ac4cca5dab130ab14ac4cf1a459c5e589bd09824c34b130a2b62c4efa850b130ab37cc4c23445d41b9898f16b6626149a086cccc4c7ffdd313161754c4fb145b411c989df84a2626730ef189fc44ac6261886d1898421a462612fae18984fea86263c06c1898681a06270912fe89fe44afa271112de898f58a7a27d912ee89f444aba27f512ce898617a3a261a9ef6898fabada262e7ed689851fa5a26127ee6898b1ca9a272212c689f568af4230d130d510b387ea273512ba898bcbb6a26b3fe0856cd44fca25d513163d5544f058595130ccf4544c5d3dc2a1f289e944aca277d22174ee944c29b525130ae37144f0425451316436144c790d05130be36f047f2261622bc8995c0b72263cea9c899f3187eb3d9131eb15644c2b8d991316454644c7915e9130d455a44c2f3da9130aaf4a44c2c45c91317115244c2585891317a158d061226682a2b80fc44c7c1d71131d6b5bf876226149e9889acff82f3bd113080f5444c75dd911359ff0bbb622263c9ef08984afac2263f9ed0898b1ca42262c7a467ef044c27ed41130bfb6044c75ad01131f6b7f84c2a1d66a1bf09c9c8b7c272e129f098543bbc263ed6af0985fdbaec39e1315eb4784c7fadee131d6b5b84c23adae13168759a865c278f42e709c9c8a9c263e0ec7098443a1c263ad6fb0985b5aec261a36db098b7da6c279a12eb09f984aac265702cb098b1aa2c2612e2082cf984c2005661317cd6984c7a05da1193098645b8c261516a3098f19b0c261a6683098b39bf42610e6f1a0de84c29b5ba1317dd4e84c30f413d9ed098f78ab4262bc222eee684c20051a131da17a84c2e841a21b5098fffb54262c2e9509d4849bdbbca131ec54bd0694262f96c5098515a14279212f9098f19ae4261566d9098fc4a64263f66e9098659a39c35213c1616f58724263d6289098415bc4277d42b1098b99b44262ea221c4c884d45fcb6fde109b85aa84274fe20b10e084f682502130d2f7f04c333d7c13163927df7782792e29e09de10bb8263cc6ae0984d5b382617568e098f19bd8261566b6098b19b58262ce696098539b98278442a6098577b18263b0a86098b42be8263d9eba09bfa88287bb4131fff4d04c58d5d413650f5504e1fc594131e174504c5835e4131e2d5904e87c5a413d6714904c7d95c41390095104c279d8413ff914104ee025f8131f075e04c2a1db8131d6b4e04c7dadd8130d1b5604c7eed98130a7b4604c291de81308c75a04c2feda8131ef14a04c28d5c81356ff5204f602588131e034204c7b4df013170d04ba6e0270a629390ec04c5b8d30131f077404c2a1d50131d6b6404c7dad10130a477804c2fed60131e936804c5f343f5990098fffb80262ed2a0098ec2b00263d0a8009bd13bffc617cebff18bf3b7fc62f129ff18fc8bbfc6ae4e0d30d7f8d07fd9fe30d0347f8c2475efe3161911d96dfc61a36d7f1d9a8a5fc62d0ee7f1847597cd34fe315eb63f8c75ad66a187f18b06befc7b7e2bbf1a160af7c3b7e3c1b14df8f0fc5d7e30c9555f8f0bc597e334a145f8e8cc5e7e30b4f59f8c7615a7e3215749f8c55bdc7e31e3351f8c7e45d661c3f18f16a40c307e3a4f15c387f7c691c279b6def8c5935bbe3a7214ef8d05bddbe30b4f56f8d84bd9be399f146f8c21b5ebe30c6d5af8c24b5abe331914af8c5dadcbe30c0752f8c89c58be30a6142f8f1e842e21f9f1868dae7c6148ed9f1ab7f87bc333e309fb74f8c2fed53e3454f64f8c75ad13e31f6b78f8c7bad63e31ffb68f8c291d23e30a8770f8d759c1021a1f18b26905bb83e316393a0f607c62ffefef18fffafbc61072def192c4a7bc7ade2eef1844babbc61a72cef18f1ca3bc6192af6f18597adbc775e217aeeb78c7ffd2de308b97378c24e54de30b396378c579d0de31de77d78c325575e350ff4c1876bc62ffe9af18fffbabc611feaaf1845c82c5b95e317ff4578c7ffde5e3085f5978c22e4102dd2f18bffa4bc63ffee2f18b63a8bc611721566e178c7ac505e30c957e78fa0c579e31dcd6e78c573539e391d17678c5b0d59e388b16678c78cd19e316737a78c5ead69e3e7310b38753c6cd5e1facca78c7ac5c9e39ab10536693c614dac4f1d9b8a13c610aaf8f185e0ae3c77d42d8f184f6a63c6152ae8f1d078aa3c63f66c8f18539a23c63c66f0f18559ac3c62f56d0f185d5a43c722c24342f078dbaddbae1a0f18498b03c7ce4280f18b39bfdc63c66bf718b61a22c3bee31eb14fb8f9c85dee3205157b8fa5c41a61cf718fd9a3dc618e6f7718539addc63c66d7718459a5dc61566e7718be5a9dc62f56c7718b25a1dc61756fb71c8b0aedc613aadb718ab1a6dc612c6eb71854aaadc62de6cb718ff9bd1c316e31f5179b8d5c9c1261b371b36fb4dc786e29371f390b8dc62ce6a3718f199537b86e338376ab860dc62be6fd71bb13af5c62c7216e8eeb8c313d3ae3168504277b5c61782ad718be0b35c612628d7184b2bd5c7ce42b571912685ba3aae31eb14ab8c34c5cae3093152b8c2f058ae30c9542b8c2755f2e3084b5cb8c78cdb2e316734cb8c59c5d2e315f154b8c77c5cf41c9718536a25c615c6f171eb38ac5c62c86d1718f21a45c62fc6e171de10a85c702e2c1718eeeada8302e31e637f38c76ad7ce30bab6f38c22cd3ce30ab37738c592d5ce30a736738fd9c412618e71909483203ece3b3015b38c2f048c75d6718b71a59c63ffee671f438a99c6168ac6718fa2a19c63e4efa718b4fae9c62ae2da7185b8a69c6102eea719b33aa9c63c76ca71849da29c61676f2718eb5ac9c616d6d2718fb5a49c61a36e2718ffda89c616b6c2718543a09c6642afc718b27af1c62c7adc71e638a71c64766ec71ca68ab1c6daee7b76e638da7fc2f9d8c71ca38a91c3e8e30a6d5a38c2b8da8e3be3104f6651c63f2ae471864a8c8a348e30c816238c58cd08e341b77c38d055c5489b8718640b61c746629871854abe4c3d0e308015438c7ffd90e3160d4438f06c5e0e3)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f6b70d4c23ad435315eb60d4c276d03530c3b7f54c78ed7d5309076f54cc6053d530adb7754c591d5d5317db6754c5e6d1d5317117b54c29056d53ca296b54e9aa52d531f8d7354c58f49565a6a9a133831db8d5308014354c2955f553f5295d54c5c45b5530b114d54c5e85d5531e415554c2585955309e14554c2625e5531e895954c3225a5538ca94954c75adc553097b5154c5ded85530b074154c2fd5f953639d5e54c5a35b953158d4e54c2535d953f4295654c31dd9953d3290bb7632a63c76f4a98addad2a6186ad4a98ac6a52a6129ae4a9fa14a92a618eec4a9e85485dbb09531ef17c54c2c6d7153171b6c54c226d31530b6b7454c5dad515308eb6454c27ad11530c077854c351d61532ab70408742a63d6290a98684b82a613c2a0a98ed7b02a7665280a9972abfca6103ebf298b42b7ca6142a9f298462bbca73652af298699b3ca63be68f29e394bdca62e66b72984b9b5ca62ee69729f390b9ca62ce2a7298bc8b5e838e530b334394c20adf6530c815d94ef425b653092110df66ca63d62eb298499aaca63ce6cb298640a2ca62ce2f3298490a5e836653a6290f5874ca63d6293298b71b8ca61a36a3298ecdb0ca63bb683298ffdbf4a6148ebd299ea8b74a63de29d29955bbb4a615a6ad298684b34a63b5e8d298ab4b58a3ea531eb15a94c5b8daa5315eb4a94c2fadca531d6b5294c5dad8a530d1b4294c5a6df2531d9b5c94c776db2531ffb4c94c2c1dd2530a475494c2eed92531ef14494efd25e2532ab75894c30d5a2530d094894c76bdc25315695094d8e75825308834094c5635fc530d0d5f14c7c35bc53094d4f14c2b4ddc530c775714c76259c5308854714c2585ec53f4295b14c5dbdac53ba294b14c207dcc5334555314c2c2d8c53da294314c34cdf453179173c46e8a62d0a0a04ed14c2c2d3453d9a17514c34cd545309211a04728a671b20a14c514c5b8de453d4a15914c55c5a4530b134914c2005c45316355114c293584533a954114c31b5f85332d35e14c20b5b85317114e14c5bedd8531e415614c2dad98531dbb061a630a62d0a1eb8fa14c56356853094d6a14c31dd28531f917214c270d4853f8296214c272508530cc5043c7e0a61916b829c984b60a63c66982984908855bd05316e35414c2a4d905316934414c20dde0531f7f5814c8545a0530d494814c7c1dc0530a875014c5a1d80531d6b4014c7dadff9308eb5fe4c346dbf930bfb4fe4c7facaefdefc98400abf262cdacfc98b71a3f263ffef7c98bb4adf26137ad7c9c6e4a5f26143ae7c9853ea9f262cfac7c98549a1f262d26fbc9841baef262fdadbc98fbfa6f263e2eebc990a8aaf261a92cbc98f83a2f26190ef3c98b43acf274602d3c98eb5a4f262ed6e3c98475a8f263d0ac3c98ecda0f2618b6fdc98ff5af726b432ddc985f4a77261622edc98610ab72616d2cdc984f0a53231b9308017ae4c5b8d6b931fff6ae4fdb252b93c6c972e4c267d4b93157162e4c2dc50b930b137ce4c205d73930d496ce4c2a0533930a4d74e4ccb4d5393171164e4c2c451393164178e4c790563930c3568e4c56ed23930bbb70e4c5eed43931d6b60e4c5dad039308eb7f64c7bad7d931dfb6f64c321d3d93165b7764ee6255d9308436764c2fa51d9309d904087db263ffeb6c98587b5b262f7e96c9868bb9b261a92a6c9f9c49d2e38d931fff4364fd925f593177f5d64c33fdb5931fa74d64c575dd5931dd75564c5c3d95931f0f4564c7a7de5930adf5964c2efda5930b174964e0b25c5930be55164c212585930a49412460b2668cafcc9863baf326150adcc9f7a4a73263d0aecc98ec2ab326103eccc98bb7a3326109af4c9e2f8ad326125ed4c98662be323299308437264c7c1d49931d6b6264c346d099379810f787e3263f22b8c984e1b6327119298c9e3c4ba3272f42a8c9f730b232619828fa0c464c3315e193c7895864fb985a1930b514864c7d45c19321575064ed12581931e334064c23e5fe930c8b5bd06fd262cdadf498b2aa7d262d2a091cf7a4e8c055e93b5a167a4ca5a51e93ad017ba4cc8556e9326696ba4c25f52e93092f73a4c5c454e930b1163a4c210d0e9317a17da4c2585769309fd6da4f4d253693158d75a4f2d25569336290ffd72d273b128b499e5bbcd262cb6b349847585eeba693263149a4c29b5c6930ae351a4c5b8d86931ef141a4c3425fa9326295ea4cb265ba9309e14ea4c7a25da931d6b56a4c76bd9a930a1546a4c30e5ea9308c55aa4c594daa934b7b4aa4c7a4dca9309b952a4d58c58a930d5342a4c3475f293ffc15ca4d94c5b2930c814ca4c27b5d2931da954a4d94d59293e14944a4c584de2930cc358a4c5735a293ee4948a4c3174a669e1498bd5a852618d6c1498f19a05261166fe498679af9262c16de498505a7926800677d0f724c330d5c9315cd6724c5e4d1c9322a90b317d9261002b6498b36b59263ffe9649d924b99261992a6498564b1926172e86498f73be9261a92ba4985f4b69263f369a49862dba9263ad6aa498bb5b29261a368a4985f5bc9263bf6577ed924c2005a4931e814924e3125c4930c495124c592584930be54124c7bc5f8930d1b5e24c5c6db8931d6b4e24c5dadd8931f9b5624c7c1d98930c077a2463127e7129048fa24e76241885b4498f58b51262ce2944990abb91262ae6a4498f19b11261566844984d5be12614d6b849c8b08598bb093179146506612614dae8498571aa1262f96c8498bd5a212613daf04984618584b60931eb16824c2e44660190498526b812618daa0498436b0126125a80498696bfe27f3e2bf8998c8b7e263ad69f898bb5bbe262b76af898f83b3e26180e8f898621bde26796e0842dbc4c58cdaf131e8b4bc4cf0541901e7898f39859c34f1342e71cc071e26ae4e8789cdc4bee261a62bb898b18b6e263ea28fa0cdc4c7595d713e72155c4d699c2ac5cb898b36a2e2652aa16e2f9c4c27ed67131dfb69c4c2fed27131d6b71c4c5dad47131f6b61c4c7fed07130bbb7ec4c2a1d7b130c436ec4d59fc1085) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xea998435aaa661456ca99ef58a2a672532f299e94caca66406e176ee94cc2e14650992998ac6906bbc533dc99514cc771585330b85414ccca15f933158d5e4cc58f4899ddc998bb7a72679932ec998ac6ab2662c7a2036e64cc58f498a18c99dc8cbd2675e32b4998eaab5267813294998467b92674e42a4998626b12678be284998497be267e132b899c034b62677c829899d278ba2676222a899efc0b22679ec2889985328b83be13370b5584ceb405a133be41484cc7615c133a4f1504cec4442eddc099e2f8a02677e32ff19b85aa01a37e330c4d6f8cc58f4c25d9f198ffdbbc66148ef9e8d78cc78fd9e339de9478cc233dee33c5f15b8cc3185ae3394c94b8cc24bdce331711538cc58e58e3315eb438cc77adf6330beb5d8cc7fadb6331d6b4d8cc2dadd633176b558cc23ad96330cdb458cc7fede6330a47598cc576da6330d07498cc2eedc6331687518ccaadd86330c43418cc76bdfa333cb75e8cd2eddba33158d4e8cc9cddda33a519568cc32059a330ca9468cc7da5ea331ec95a8cc2725aa33176f4a8cc7715ca331e514634694661966c519ae63a14661566f9198515af423723308016c8cc7ac532330a6d748cc59b5523316e3648cc58d51233a419788cc78fd62339de9688cc233d22330921708cf17c542330c61608cc3205023394c97f0cc24bd7c3317116f0cc24cd3c330b33770cc32cd5c3309fd670cc58e51c3315eb7b0cc77ad6c330beb6b0cc7fad2c33cf09730cc34cd4c331733630cc2acd0c331d6b7d0cc2dad7433176b6d0cc23ad34330abf750cc2c2d54330973650cc28ad14331ffb790cc291d64330d07690cc2eed24331687710cc59c544332ab7610cc310d04331daf7e0cc3495783317616e0cc5d6538330aa9760cc27b558330d1d660cda5551833091d7a0cc7bf568330add6a0cc294d28331fd5720cc350477e1a4199d5bb10662c6684198599be0661966b8198f19b60662e6698198559ba0661356a8198435b2066145688198626a5f03e033ede9580cc233da0333465480ce9c85c0330c77500cc2a1580339de9400cc7555ffd30c4d5ff4eafa5bfd33ab74ff4c58cddfd30b3357f4c32cd9fd31e3347f4c5ccdefd30ab35bf4c212dafd316cb4bf4c26adcfd3086b53f4c28ad8fd3df8143f4d860df7d3081f5df4c7a15b7d3b7614df4c2afdd7d31f757be06afa61002cbe98540a2fa78be2f3e9ccf4acfa6125ed3e9ecf4a4fa6157ee3e9f460a8fa729e2c3e9efc0a0fa76222fde9e7b0af7a614cadde98f628b83b3bd3efc90f1f7b7a61002ade98bb4b37a61502c1e8c6f4c346debd3171b5af4c226dabd31d6b4af4c5dadcbd308eb52f4c7c1d8bd30c0742f4c351df3d30c435cf4f2e241085d9e98af0b842333d394c974f4c7bc553d30d1b64f4c75ad13d31f0778f4e01a59751b1e9ae63b47a6a1fe91e9a8bfb87a61902a1e9f3908f8a383d3976940f4c210dfdd31f075f74c321dbdd316874f74c75adddd3176b5774c23ad9dd30d1b4774c766dedd31ddb5b74c32edadd30a474b74c2eedcdd31feb5374c7bc58dd30d094374f0da5f5d3b2e96eb46eba62f56dae98435a6ba63c66eae98b99aaba62be6cae98599a2ba61056f2e9ef589958365d308016974c29b525d30ae37174c5b8d45d3c5f16174dc2d505d317117e74c2c4579d3092f6e74c2afd39d31e417674c258559d309e16674c7a2519d30c897a74c58e569d31daf6a74e7da529d317fd7274c2ff549d3c0696274e03a509d349917c74c7a4d71d309936c74c584d31d317ab7474c21ad51d31e336474c5ccd11d315f37874c2ccd61d3082b6874c320521d309ed7074c248541d30ca96074c57243ed180e98b36bfda62e1abf698f6eb7da6186a1554cfb4f01a5ded387a957b4c30d59ed3165547b4c5635eed3f4295bb4c5c35aed3156970b465da613fae769cf34a9da63e0ec7698643a1da62d0efb698eb5aeda62ed6db698475a6da61a36eb698ecdaada63bb6cb69865da2da62ef6f3698583acda61776d3698ff5a4da63de2e3698684a8da77ad2c3698f02a0da6110afd699533831db7ad3ed696eb4c31dd3ad3c7a93eb17b5a61002ad698b36b35a78be28d69b85abd5a64e42b5698b88b55a6162295698497b95a6157ea5698f20b15a612c2856984f0be5a63d12b9698644b65a62c7299698ed7ba5a6c73aa969ff34b25a615ba89698ab4bc5a62aaab169861ab45a62b1a9169fa14b85a76652a1698bb7b05a668aa8169dd148207bfcd31e8d5f34c7f55bcd3158d5a34679a61886ee69f9d4ab9a78be2ce698497a39a73f52f6698442ad9a700d2d669855fa59a79752e6698684a99a728d2c6698588a19a62bd6fa698ef5ae9a617d6da698eb5a69a616d6ea698bb5aa9a619b6ca698aeda29a61a0ef26985ddac9a6976ed269f134a49a6106a87a8f134c563544d3b4696134c200504d3166d7e34fd0a578d31fd56e34c5dbd38d30b9d7634c2d0558d30d416634da55518d30b797a34e30a42ef1b4698f1fb51a63eeae6a8ca34c59b5c8d316e35234c278588d309894234c3225f0d3e8695c34d8e75b0d308d34c34c3375b751e869d834aa1a63ad6c86984bda21a62ef62fb8f834c5c84e33db0698400b41a62bd690698addb81a62e22a0698f20b01a63faa87a8c034f3c25ff5374155fd4cae05bf535d4116a267ea618eeefa9e7d4abea63c0ac7a8e7d4ca99d1f537d637bd4c226d6f53cba96bd4c23ad2f53cf0973d4dd0554f530d4716a271ea63eca69b6c3d4c78fdf7531f755dd4c3135cd51dba98b83a6ea616d6eba98403aaea62c8e2a70e5d4c7bc5175384a93f677cea62cdab3a9856eb4ea7bb5293a9e2f8b8ea6125ea3a98b1cb0ea75b5283a98f02bf6a6110abda9beb1831dbbb531ef14ed4dfb3ddb53167542546b6a61a12cda9e354a36a63c7ef5a9d2d4ad6a61622d5a9f084a56a62bd6e5a99d18855534b53080162d4c59d50b5309e17cd4c7a2573530c896cd4c2afd3353155574d4c7dd553530cbb64d4c2aed13531ebb78d4c26ed63531d6b68d4c2dad2353) (ReplayFast.packedGroup 6 0x88b9a470bc2e6cedeb0b98ab1b42e62c2690b98b118a7c3c173355f505cc272581730cc5405cc57cdfe73282f0ef96fce6171adf398668a7ce74b12ef39de84abce7c1b2cf39ab9396d8b1e730c957b9cf1ce56e731fdd6b9cc28f52e73deb1739cd43454e730b951a5071ce6ac428739a559bece6caee1dd4dd9ce9625b673a8394d9cc5655d673deb10aea6ace7fc7222e6e59cf3425167315eb799cc5fad66731feb699cf3c252673c7a1719cc75ad46731f6b619cc23ad06731e277e9cc291d7a730bfb6e9cc5a1d3a731639769cc310d5a730843669cf94e51a730a4d7a9cc269d6a7395396a9cc79343b8d95398442a1663ca7316e3529cc31b58a732a910436614e63f5af93985298f0137273d4a16c9cef8e53273158d749ce24e552730885649cc3135807189398f58bc4e7c272b1398bd8b44e62d2e913986428f95bc273c139509cc32156c71c13997f3a04e6190a2d16ff1cc5c147cadbe398571b78e70c729e39cb1cbb8e6190aae39db1cb38e7ec728e39860990ebbec73dfd977ec6d8e63d6ed639853bb0b632c731eb1731cc5ec54c731697631cc3214875d86398f58be8e614daba398442b68e780729a398b90ba8e711b2aa39ce1cb28e611228a398648bc8e617aeb239866bb48e63c6292398fbab88e63f66a2398639b08e63c6682398459bf0e62f96bc398b25b70e7bd627220ce1cf80e5d873c5f1561cc34bd9873163942cc630e6192af4398eeaad0e61096d4398625a50e62c96e4398f19a90e61a66c4398459a10e62c66f8398b39ae0e61a96d8398639a60e7e1b2e8398ee687cd35073084b641cc592d10731e33781cc22cd60731633681cc59cd20730c7370f4780e7dfb2a039e2f8b62238073171f401cc7d5dffb30a3f5fecc24fd7bb1dfd98f5ba7f663c9a3e96f7ecef7655fb3c7d967ecc7edd1fb33e577becc35356fb3158d6becc28fd2fb3163d73ecf17c54fb3b2d90b1771f6797b287d98626bef67a9420a3eddecc27edb7b30bfb4decc75add7b31f6b55ecc2a1d3e31cbd9e2f8a2f662c5ef3d98b1cacf67a942d3d9851fa4f662c7a403ef1ecc2fed47b31f6b61ecc2a1d07b30c437eecf33641085bdd9e56cb77663e0e9dd98543bb7662d0eadd98eb5b37663ed68dd98475bd7661a36b5d985fdb57663fd695d9d76cb9766e16aa5d9ed6cb17662b1a85d9e2f8be767a942b9d98b88b6766730299d98684ba7677db2a9d98617b27662c7289d9d72cbc7661242b1d9c250b476642ae91d98599b87663c66a1d98b99b07663ae681d984b9bfb67ce42a558df6cc5c85be31ded984d5a7b6610d6eed98515ae5635db3c5f1676cf52851db30b117b6cc5c456db329c16b6cc56352db3ead9736cf4b6446d1a6d98b71b1b6618da86d98436beb662e5abad985968e903b5b3086d4d6cc34b5f3e1ead9845baab662c72a2d8e56cd8ebd25b18ad98b1ebcb66b25eb2d98b1c9bdbba5b31e714eb464b6786b2c2d8f16cc58f4e83da2d9f66c82edb85b3c5f1416cf5285f9b308b75e6cc2eddb9b316394e6cc5e35d9b3163d37b76b3666e221eb4e66cc27ed19b3b4d97a6cc75ad3e31b4d984fdb53662bf694d98efdb93663ad6a4d985b5b13662ed684d98ffdbe366160eb8d98523b63661a0e98d98fc3ba366556ea8d9a5dbb2366c73a1762c46ce87c561b1f0d9aebb87ac361b309b5686cf3c2521b3e08964c47836788e2a0d98536b0367f6b280d9f390bfd67cb12bf598fd9b7d6618e69f598539bbd663c66af598459b3d6615668f598bd5bdd662fe6b75985d5b5d6722c297598b74b9d66cedea7599038b1d662ac6875984aea6123f6b30a6d5dacc59cdb6b315734dacc78cdd6b30ab355acc57cd96b309ab45acc29ade6b316e959acd9dbda6b32c7149ace4585c6b3095d51acce9c42ac5c359e2f8a0d6700d2fd59ea50af567b2b2dd59c250a75662c66ed598599ab5661966cd598f19a35662e66f5598559ad5661356d5598435a55661456e5598426ae5634ab31eb162ace2e850ab316717cacc7b154e51b959de84906bbb2b3084d6f2c665663d62e95984e4aa566198ac9599aafa25665196f1598af9ac5663be6d159ae63a4566b0eee1598f19a85661a66c1598b38a05661016fe598f05af9663f4277d0ef2cf7c653cb30c2f772cc58e55cb3b6597b2c7396610028e598540a67a3ecb3bd0948846d9661056d659df50a59662e66e65984b9a99663d62c659f284a19670d1234a0fd2cc5ffd74b31fff6d2cc5dfd34b31f7f752cc23fd54b30cff652cc7e9d14b30867792cc575d64b31dd7692cc5c3d24b31e9f712cc2b7d44b30bbf612cc2c5d04b3d9997e2cc2e2578b30ce56e2cc279538b30be5762cc792558b30849662cc292518b30c777a2cc7bc568b30d1b6a2cc2c6d28b3171b722cc226d48b38de9622cc75ad08b30b6b7c2cc5dad70b308eb6c2cc24bd30b31f9b742cc276d50b315bb642cc241d10b31f07782cc2f6d60b31707682cc5b6d20b30c07702cc351d40b30a85602cc310d00b308437fcccb5157f332ab76fccd2edd3f331daf77ccd8e755f330c3967cce76251f3308cf7bcce16656f331e3f6bcccf2dd2f33158d73ccf76654f33bd0963ccc5f2d0f330a2b7dccc78cd77330ab36dccc7ecd373315f375ccc32cd573384a165ccc24c517330d3179ccded456733095169ccc76452733176f71ccc5de54733157961ccc7b2507331eb97eccc7da57b331f29050277667db329d998490a4003db33166d56ccd23459b33437746ccd45fdeb3309315accc34c5ab33081f4accc2545cb331d9152ccc28158b33cd890bbc616663aaaf9998b1eae666189af068ecccfc06533331e7174ccc27c55333d19964ccfc66513330a85063b7c66668cab19986428233ba3338c9948ccc31ddc333346550ccc233d8333c5f140cceda65fd331e3f5f4cc3185bd3317114f4cc57addd331feb574cc75ad9d3308eb474cc5a1ded33094d1d986da6646d2d699c034a5a67c532e6999de8a9a662c66c6998599a1a661966fa998f19aea662e66da998559a6a661356))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc375582c7e7d960b1ddf4582c59fde60b16ff49826cc163eea5620e982c27cc3f5193058626b8c162c7aa305d278b0c16190283058b19bf4161666bd058f19b74162e669d058fd9bb41612e6ad05f390b341612628d058698bd417b092b505dd98ae1c3aa0b17cb4a82c20adca0b0a2b5282c78cd8a0b17334282c2acdf20b1fb35c82c25cdb20b0cb3795c664162be6e905cb90aeae3520b0ae96482c57cd120b17f37882c78cd620b08b36882c58cd220b16737082c31cd420be7216082d1d44146181058fffbf817d40abe05effcb7816178e9e058fe3bb8163b2eae058b73b38161a928e05ea50bd816101eb6058642b58174c0a96058ac6b9816189aba04d302fe8158c0b33254302f6814166dfa05ed02ae81782720b36ed02c5c85340bc5f174447a81614daaa058fffb28162c2a8a058f0abc816122ab2058453b4816154e92058eabb881616aea2058f0fb08162ebe8205860bbf0161a92bc05ea50b701612be9c058642bb0162c7aac05fa02b30177ff28c058626a5013e80b158d5a02e5015a80b1e4d0adb650163d62e4058b90a901711b2c40584eaa10163abef8058425ae0161896d8058b25a60163eeae8058f19aa0161a66c8058459a20162ce6f0058ba5ac0161a96d0058639a4017ce42e005b78fa80161a62c0058b38a00162be2fff985f8822d37ff33e570adb77fe63d629ff98fffbbfe7abf2aff98480b3fe615428ff98438bdfe6158eb7f98f63b5fe618ce97f98eb3b9fe61a92a7f9ea50b1fe63d4e87f9f5fcbefe6190abbf9cdfcb6fe6189a8df8cdfccf95c2b8debf98ac6aafe6190a8df8e5fcc775517f3084b79fcc312d67f3164b69fcc78cd27f30d3371fcc22cd47f317ab61fcc352d07f30cab7efcc76ad7bf391616efcc32d53bf3376576fcc558d5bf3171d0bbe737e783e21626c6fcf17c5ebf316275afcc58e5c5b1d5f98536a57e615c6e5f98fffa97e7b5f2c5f98b21a17e63c86f9f984a1ae7e617c6d9f98bf1a67e63fc6e9f98bb3aa7e62c6ec9f9849ba27e6192ef1f986a4ac7e7a942d1f98b9fa47e73df2e1f98ac6a87e782c2c1f98642a07e77df2fef98f26825db7df317216f7cc5935bc119ef9dd7cbbbe6110aaef98b90b3be6189a8ef9e0b0bdbe711b2b6f9ef04b5be7c7b296f98adfb9be618daa6f98fbab1be6139a86f9af6bbebe6192a1ff4dd7cf04e412eddaf98fffa6be7ab72eaf98473aabe619cecaf98ff3a2be6122ef2f98b8bacbe62d8ed2f98642a4be63ffee2f9fdbca8be62bcec2f9c6f4a0be777b2fcf9ce7caf3e61892dcf98b2487bc339f3e8f9767cc563559f30a4d667cc7ffd19f316177a7cc325569f384f96a7cc5c8529f3f8f9727cfb14549f39989627cf0bc5766184f98f2682b9bf1f3a5095c7cea0e5b1f3deb14c7ccec15b411e8f98fffaa3e6652ec8f98636a23e6139af0f9cfbcac3e615ced0f9d07ca43e72092e0f986268585b41f39049607cc7ffd01f316177fbcc5c857ef399896fbcc7dd51e719f79ce3cbbde63ffeaf79c824b3de62c2e8f79f628bdde72ef2b779b287b5de678d21ef0cbbcc7ffdcef3098553bcc2e158ef317e743bcc9fec17cdfb798f0caede62c72b378edbcf9c8536f3097375bcc5ccd56f30b3365bcc20ad16f384a179bcef425a571b379ecbcb4de62b1a9379febcb8de6149aa3798fffb0de62c2e8379c13cb49e3faf31fff5ebcc2525baf30c494ebcc5925daf30ae756bcc7bc59af30d1b46bcc5c6deaf3089b5abcc75adaaf3176b4abcc23adcaf31f0752bcc301d8af30d4742bccb515f2f385995cbcc29342c2dd9798fffa65e71cf2e97984a4aa5e61892c9798b24a25e615cef1798f78ac5e61a36d1798b8da45e61136e1798eb5a85e62ed6c1798475a05e62b76fe798f83af9e6180ede7986a3a79e61886ee798421ab9e65a8ace79c2cca11e31cf3a2797b3ce71e56cf31fff6b3ce49e52cf30ae7733ce19e54cf38a79633cecee564f186798fffbe9e6130aba7985c2b69e62fce9a7985f3ba9e686eeaa7984e4b29e718f2bd08c53cc7ffde4f3f589593cc585da4f3ec516bdc649e76cb2e279e63cad42344f39c79613cf31e504f31fff7e3cc585d78f3b5096e3ccd74477a19c798fffbb1e62f1aac798b0bb31e7bb729048c63cc5f2de8f30a2b5a3cc78cda8f30ab34a3cc57cdc8f30cb3523cc7da588f316a90640611e6796e1616fc3cc272570f30cc56c3cf01e530f3bd09743cc7ba550f39959643cc57cd10f30bf3783cc349560f31e33683cc5ccd20f317ab703cc2e2d40f3916105b2701e62f9680798415bfee63c66bfb98b99b7ee62be69fb98b05bbee63b16afb98435b3ee63ed28fb9864cbdee722c2b7b98f2c82d93af731fff4bdcc585dcf73741f53dcd48bd8f730c4943dcc5925f7731ef15ddcc346db773171b4ddcc226dd7731d6b55dcc5dad977308eb45dcc7c1de7730c0753d46cee613f6d3b98efda4ee617f6e3b98eb5a8ee62ed6c3b98fb5a0ee63ff6fdb985ddaf6e6150e8f88eedcc27ed3b731dfb76dcc75ad5b73176b66dcc7fed1b730bbb7adcc20d56b73bf49061a756e6100295b986a4b96e79672a5b98f40ae4e38b730ae342dcc5c95f3730d255cdcc584db3730c194cdcc2df41931e9b9dd5caa6e7bd72c9b98f19a26e63f66f1b984d5ac6e61262d1b9e0dca46e63b82e1b98640a86e66942af30e0dce0dc5037316e97f5cc5b0d7d7315650ab177ae62c669eb98b39bbae62f96aeb98bd5b3ae722c28eb9f95cbdae610e6b6b98539b5ae61a6696b98559b9ae615e6a6b985d5b1ae6cede86b98ab1beae62d86f470dd5cc57cdb57317f34d5cc78cdd57308b3555cc58cd95731673455cc31cde5730d31595cc5e45e1b1d2b98536a4ae63acae2b984b2a8ae7ce42c2b9cdc4a0ae62ce6fcb984b9af2e63c66dcb98b99a72e62be6ecb984d5ab2e61056ccb98f74a32e62dd2f4b984b1ad2e6113a52ceea5cc29b529731633725cc5f2cec9da4b98536b12e615c684b98fd9be2e614e6b8b98f19b62e6156698b98be5ba2e62f56a8b985d5b22e722c2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9ed6a92c31cd2a4ba4b97292c22cd4a4b0cef6292c5fcd0a4b16857c92d8b45724b0b2f6c92c5715fd4199258bffba4963aaaa9258b90b24976c4a8925869cbc4963c72b125845cb44963bfe9125861bb84962d1ea1258fcfb04963bbe81258b3fbf8962dfebe258597b78962f5e9e258626bb8962c7aae25b03bb3896b98e8e25ac3bbd896696edf70db12c29b5ac4b17ff4b12eef15cc4b08815312c2d258c4b17494312c7d25f44b09975d12c57ddb44b1e0f4d12c223dd44b0c8f5512c5a3d944b098f4512c563de44b16015912c23b5a44b81054912c7775c44b0ae95112c57cd844b17f34112c7fcdf84b1e335e12c22cdb84b0ab34e12c76cdd84b16735612c342d984b178b4612c2aade84b17ab5a12c31cda84b1dab4a12c792dc84be7215212c3135884b1eb14212c5b8df04b17ff5c12c7ffdb04b0d314c12c24c5d04b55ef5412ead15904b70774412c3345e04b0a0f5812c59c5a04b08e14812c7bddc04b09f15012c2e45804b0af74012d9dbdff8be8895fe2cb1c5bf8b20714fe2c5715df8b168557e2c288d9f8b099347e2c7ff5ef8bc7c55be2c2855af8b1e3b4be2c75adcf8b0a4753e2c231cd18dc7c58512a1f163e4afbc58fac823db778b0a6d6de2f6c15378bbec575e2c5855578b1e1565e2c755d178b1e1f79e2c5d7d678b1edf69e2c277d278b17df71e2c7f7d478b1e0161e2c75b5078b1f6d7ee2fa8157b8b1ddd6ee2c31353b8b09d576e2c212d5b8b0c4b66e2c592d1b8b1e4b7ae2c78cd6b8b0d336ae2c22cd2b8b0ab372e2c59cd4b8b1ef362e2c5ead0b8b0af37ce2c31cd738b1dab6ce2c7fcd338be72174e2c34c5538b093164e2e2225138b1e1978e2e4585638b676f68e2c558d238bfec570e2c2ba5438b1ee960e2c33e5038b0a390fd47fb163b721fc8df62c29b5bd8b0ae34f62feb15dd8b0a435762c590d9d8b1e434762c2f8ded8b17e35b62c7f8dad8b16374b62c57fdcd8b81055362c77758d8b0c4d4362fd515bc11fac58536aeb1615c6dac5dfa2a6b16177aeac58bdeaab1610facac58409a2b161826f2c585ebacb1613fed2c585b6a4b17020ae2c58eeea8b162c1ac2c5faa2a0b16189afcc5d462af317898adcc5a31da731650eeecc5f6b8ab3162d7eccc5f944a331618e6f4c58f16ad316e16ad4c58459a53176922e4c58bf9a9316437e0baee262c212d098b164b7c62c78cd718b08b36c62c58cd318b16737462c31cd0189a8c5c462b2316e7fe463ac462ffd15e18bd0c55862c7dd51871d0c5862aa43163f16e0c58699a83161266c0c58f39a0317ce42f2b8ffa2cdcdc3f65bf458f58b7d176a8a9f458448bbd161922af458bd8b3d163f628f458bebbdd163c6eb7458500b5d17020a97458eeeb9d17268aa7458ec6b1d163c6287458fd9bed1614e6bb458f19b6d1615669b458bd5bad161756cb44d5a2c7dd49fddcb459038a2d179ee2f345c8b0acd162f2ad345cc248558b268b0a6d71a2c3135468be11161a2c78c5068b09b57ea2c7ecd7a8b0a736ea2f3dc53a8b1e3376a2c2acd5a8b178b66a2c5ead1a8b0bab3bb77d5162c9a8f04daa2c58f5aa8b1eb14aa2c2b8dca8b9c8552a2c29c58a8b1e4542a2c2515f28b0d455ca2c767db28b09b14ca2c76c5d28b1de354a2c3135928bc24544a2e99156289f1458b1c9dcbb628b0c8168a2c58cd228b0b3370a2c32cd428b1e3360a2c5ccd028b0ab37f22c7ecd7c8b084b6f22c26ad3c8b09737722c28ad5c8b0c956722c27551c8b17957b22cfd056c8b16c36b22c798d2c8b15637322c78354161a645864ab191614da86459322be91676caba459ab2b691610969a458b25ba9163c66aa458459b291618e68a459094bc9163acab24584b2b49162ac692458b74b89163dd2a245844eb52e3848bf6854122c5935f88b0c955e22ea115b88b1f754e22d37fdd88b20355622c3205988b679b4622c212de88b164b5a22c792da88b0b954a22c78cdc88b08b35222c2acd888b33b14222c342df08b0bcb5c22c31cdb08b1ff34c22ff615d08b162d69426a116113ec8458f16a2117730af045eac2ac1163c66d0458685a41163d16e0458465a81162d56c0458efaa01175b0aff85fec2afe16155edf858681a7e16c64eef858fd6abe16139acf85cbc2a3e162d52f785ea5cade161352d7858b61b0e132f0bb38573c2c27554f0b0c4b63c2c792d0f0b0d337dc2c2acd770b0af36dc2c7b2d370b1ff375c2d875d570bfaf965c2c5ba5170b0ae979c2c5b0c8da1b385b1a3b4e1617829385842ab8e162d86a385857cb0e164e5683858f918798bfb0b0a395ec2cbe65bb0b0ca94ec2c2755db0b15c104ac6b61612c2cd858ef0a3616155ef585851cad61619520958eac2c57cd2b0b084b72c2c26ad4b0b88b162c2c27550b0b09c37cc2c5f058371b9858536b6616190299858b19ba6161266a9858f19b26161a6689858af9bc6161096b18584d5b4617fd0a91858fc5b861613aaa1858fc8b061618aa81858aaeb06e3fd0b0a6d5f42c212dbd0be0014f42facc5dd0b09d55742c79759d0b1fcb4742d4d1c18a9f685a8b7ada16113ed6858fbaa5a169bfee685901aa9a16cf36c6858425a1a162c96fa858f25aea163c66da858459a6a161566ea858ba5aaa161796ca858639a2a163fe6f2858b16aca16cac2d2858640a4a16172ae285b3b1a8a1614dac285bb48a0a1610eafc8584d4af2162cbadc85cc8085ba3390b1eb17642c2b8d590b90856642c5d35190b1f4d7a42c2335690b0ccd6a42c21fd290b157f7242c56c5490b0bb16242c578d090b81057c42c3135710bbe916c42c7865310b88857442c22fd510ba1f16442c5835e10988858fba99b5be10b08bf5842c78b55b21d0858be29e923210b160d5782782162e5a616ed042c3135810b6d776d04602161a5aff058436afc1613f6df058eb5a7c162ef6ef059f9685a335e0b0c4d6782db5dd07e18f05c082bdc1644e2b7058ffdb5c16180e97058eb5b9c162ed6a70584fdb1c162e3687058f23bec1610dabb05ab7f89e2bb60b17ff4d82c77fdd60b) (ReplayFast.packedGroup 6 0xf615ac3bad8563c66d6158b99a5857ce42e6158bd5a98561716c615c8b0a1857f0f2fa159fbf82d93742b1d556d0aea855342beee5750ad40dd4109aa158571b28563ffe8a15841cbc8561272b215859cb48563bce92158af3b885775d2a215b03bb0856198a82159aafbf0561392bc15ae63b70562be69c158ef9bb05617e6ac15ac3bb30563c668c158699bd0562e66b415f390b50562d6694158fb9b90561016a4158685b1056179684158f05be0561716b815eff2b6057c172981585c8ba0566042a815e110b205619028815e2dcbc0563b1ab0158618b4056195290158ab0b80563f82a01585b2b00562eb280158444bff96172abfe58ba9828b3bfcb0ae34ff2c5895dfcb08a957f2d536d9fcb0b6547f2ea415efcb1d8d5bf2c30c5afcbc3e54bf2c3205cfcbb78953f2c55858fcb759143f2c2d4df7cb0a2d04446ef962ffedbe5e772a6f96ae72ebe5adebaaf96a06ecbe58afaa2f962e42f3e58effacf96186ed3e58b47a4f963f3ee3e58eefa8f962dfeeee4e1f2c30c507cbb0497ef2c5aa5ebc9bde58b36b77962d3a9de58acebb796a1d6ade5852cb37963e8e8de58fb585d6bebcb1eb15af2c2e45abcb16714af2c59cdcbcb1e7352f2c78cd8bcb0d3342f2c57cdf3cb098b5cf2c5ba5b3cb0ae94cf2c2e95d3cb15b9057c6a7963b1abb38e4f2c2dad13cb0cdb78f2c576cc4b1b1e58f58b4796126691e58599b87961a66a1e58b99b079611e681e584b9bfb97ce42bee58b38b7b963c4a9ee585a882223ddcb163d5772c3134daedcee58bffa3b97a9caf6e5840aadb965202d6e58519a5b962fa6e6e58419a9b96148ec6e586a3a1b963bfefae585ffaeb96186edae58b47a6b963f3eeae58eefaab962cfecae58b7fa2b963dfef2e58eb5acb9611d6d2e58af5a4b9613f6e2e5844da8b9799cac2e58ac6a0b96149afce58bffaf396167edce58b90a73962c7aece5b6bbab396570209bee672c5c4519cb2ad17a72c2eb569cb0d2d1cc075397324a94e5d272b9396109ad8e4d272c5ffd89cb0c8f4272c5a3df1cb158f5c72e0394101dd8e5d932a6397a1cae8e58521aa3963c6ec8e5852fa23963fbef0e58abfac39613fe9764e872c5ffd21cbff657072c7d5d41cb17d76072c30dd01cb08b95b527fd962ffebf65d732b7d9732ca9f65ef32bbd962ffeaf65edb2b3d97e4ca8f658effbdd963bbeb7658b3fb5d962dfe9765c250b9d962c66a7658599b1d96196687658f19bed962e66bb658559b7b63b6cb17ff4db2ecd95d6cbad6555b2d33e596cb08b945b2c777de6cb167f49b26cd96147ed36584afa4d970942e3658b19a8d961666c3658659a0d963c66fd658b99af5961566dd6584d5a759610d6ed658515ac5935acb17ff66b2c8e051acb1ddf7ab2c59fd6acb84a16ab2c58cd2acb0b3372b2c32cd4acb1e3362b2c5ccd0acb0ab37cb2c26ad72cb086b6cb2c28ada2c999658bffba5963b3ea9658fcfb25962e3e8965845cbc59699f2eba4d8b2f2995a2cb17ff48b2e0595c2cb1dff50b2c5bfd72b1c1658b208242302cb08b97f32d33e57ccbe82975d2779963dfe9e65869fbb9961172e828d732fa9959ccbf6654732c293412bdf665c250ad9962c66d6658599a59961966e6658f19a99962e66c6658559a19961356fa658435ae9961456da65d532a6996149a171ef532c2934147daa658526b2996127e8a658b9fae563e4cb08b958326c9962ffed265c032a49963bbae265c632a89961a72c265845ca0996165efc658effaf196186edc658fcfa71963bbeec658b3fab1962dfecc65db2caf42318cb17ff7a32e419568cbc1616a32f619528cb1f9f7232c777d48cb167f6232c5bfd10c984659bc1a9283f0cb15eb5c32c27ec4b81d865d832a619614bee8658fefaa1962afec86584ffa21977a12f065edbcb541360cb81056832fa0a41a7d90658bffb81962faea065861bb01963c6e8104c032f9a95ff4b08b95fd2ebe95bf4b1f574fd2c5f5ddf4b1e375b526be976f4acfa584efa3e963fbef7a5db528257b6f4ba7a56bd2c290d2f4b15ff73d2eda942e7da7a5dad2b1e97b74a87a58b8fbee96147ebba5849fbce93b74baba54dd2fa0a56d49eba591c0a0413574b0a5f65d2c55fd174b09ff79d2c3205674b163369d2c24cd274b0cb371d2c78cd474b0d3361d2c2acd074b09ab7ed2c27cd7b4b0a2b6ed2c29b53b4b618376d2caed55b4bb4a566d2c25751b4b1fa97ad2c28e57aa1b5a5cf52b56978b4a95a5fcd2b969614bea5a584ffb3a938b4b171f42d2c24fd9d49f9a5ecd2ae6963b3eb6a4ecd2f3a95334b0bbd74d2e0415534b238164d2c7fed134b0c0778d2c75ad634b176b68d2c57ad234b171b70d2c2c45434b171160d2e6415034b0c617f52c86fd7d4b1ef16f52c2784175d9ea5843fbba962afeaea5db52828fb9d4bd2b94752fa6e5ed4ba4b951106da97020ad6a591c0a5a96149a4cf8f352c5ffd4d4b1dff6352c30dd0d4b1f9f7d52c777d754b167f6d52c5bfd354bd2b97552e7c95554bf4a56552e2dc5154b0c1f7952e6415654b16e96952c2ba5254b21bf7152c20e5454b16396152c5595054b17af7e52c2cbd794bfb256e52c33bd394ba4b97652f0885594b0d316652c78cd194b1db917b27d297614ab4a58536b5296190294a58b19b92961266a4a5e238b1296576a84a5fc98be2963c66b8a58699b62963cda98a58af9ba2961356a8a58f55b22963e4688a58574bc296113a387ad852c29b5a14b43b74852c5ba5c14b0ae95052c5595814b0c814052c58cdfe4b2e7d5f92c78cdbe4b089d17b267c97864aef25ed92abc961262cf25fb92a3c9619f26e48fb92f5c956e4b0a3941a875c9614da97258640b9c961266a72595dab1c961a66872584aeb4c13f64b15c55d92c5a15fd41db258536a6c963f66eb258539aac96ae4ecb25b03ba2c963c66f3258559acc963de6d3258bd5a4c961756e3258fd4a8c9612ba676ee192c29b5064b17ff7e92c32a57a4b09a96e92c77053a4b8b717692c5ebd5a4bbea16692c24c51a4b0c1f7a92c78e56a4b))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16e7411ac7b9df86b1fe75e1ac205db86b0c174e1ac285dd86b0917561ac345d986b1717461ac7c5de86b08975a1ac325da86b0a974a1ac2b1dc86b1ef1521ac5c6d886b176b421ac301df06be8355c1ac5bd5b06b50374c1aeed542c2de8358fffaa0d7020ac835f5d2a20d63bbaf0358b0bac0d62e429794e81ac7ffd206b16c7701ac352410cda0358400b00d62ffe80358fffbff5787aabfd58bc0b7f563f029fd58550bbf5619e2afd58578b3f562d8e8fd584e3bdf563f8eb7d58b93b5f56154e97d58bd3b9f5610cea7d58b33b1f563cce87d58ab3bef562ecebbd58fb3b6f579a029bd5e978baf579a12abd58519b2f57020a8bd58af5bcf563bbab3d58eb5b4f563ff693d5f5d2b8f56134ea3d58b90b715387ab1eb141eac5ffdfbab1fff5eeafc355bbab09014eeac3405dbab0b0156eac5a859bab15a146eac21c5ebab0c715aeac2b1dabab1ec74aeac5f1dcbab0b2752eac329d8bab0ba742eac7e9df3ab0c675ceac299db3ab09674ceac759dd3ab0b6754eac300593ab08b944eac28cde3ab15f558eaf7fe5a3ab1ddd48eaf0755c3ab172150eaeda943d4dc1d5da6aa07562b1afed5cf6aafb56149aded5e6fc87a9b3dab1e19776afd5155dab0a6d676ac5ffd1dab160d7b6ac29356dab1ea76b6ac32552dab98d5736ac29b54dab17ff636ac26d50dab1e2d7d6adc2d575abefd16d6aed24535abfa31756ac249d55ab1fad656ac273515ab22ab796ac330d65ab16c3696ac27b525ab384f716ac77cd45ab0d33616ac352d05ab0cab7e6ac5df42d69bcd58681b73563bc29cd58fc1bb3561a22acd5867eb33562b328cd58b30bd356f8221ef0da6af9355a9ab1ea74a6ad33e44701e4d58626a93579bf2c4d58f0ca135614daf8d58bffae356192ad8d5d46aa63562b4ee8d58fbab2fe351ab1e2d646adc2d511abfa3104367c3562ffeb0d58fffb4357e8aa90d58bbfb83563efea0d5847fb035619fe80d5857fbfd562baebf558eebb7d562e1e9f558f87bbd563d3eaf5584cfb3d5615be8f558b6fbdd56177eb7558bdfb5d56162e9755ed78b9d57d6aaa75584fab1d5615ea87558f1fbed56157ebb558b90bbb93b6ab0c594daac5b641705eb558400aad5615c6cb558b71a2d5738aaf355ed2aacd562e42d355c250a4d563c7ee3558b19a8d561666c355f92aa0d563c66fd558b99af5565202dd558b05a75563b16ed5584b9ab55610d6cd55fd2ca3557ce42f555c8b0ad5564702d555869ea55563ff6e5558403a9556180ec555a95aa15563ad6f95585b5ae5562ed6d9558af5a655613d6e95585cdaa55617b6c9558b8da25561622f1558b88ac5562f42d155de2aa45563b5ee155851ca85561502c1558530a05561022fe558ab4af956125ede558684a79563d12ee558644ab9566a02ce558f62a395616caf6558592ad9562c4ad6558b09a5956103ee65584c9a995616fac6558f49a195674eefa558ed1ae9577452176eed2ae4c1534ab1e3f752afc95554ab2901652afe96514ab1ddd4bca7c9561002b2558523b49563c8e92558eb5b89562ed6a2558af5b09562b7682558603bf15647022c82de2ac27847301dc558626a8c1338ab158d762ae5d9558abdb79662ae5e5518abd5055e847d1562ffeb4558fffb51576f2a945585a6b91563daea4558487b1156161e8455854fbe1563ebeb855866fb615618fe9855853fba1563cfea8558ebfb215616fe8855868bbc1561466b0558afab415611729055ba5cb815613f6a0558eb5b01563ff68055cfcabfe562e42bf958b1fb7e56149acf94cfcae3e55df2bcf9557cae66542c7dcf9591c0acee31f2b99957bcac29342c7db7958400b5e562b02db94cbcac21359d49e79585eaa9e562b76c79585dda1e563ad6fb958bb5aee563bf6dad8edcac5b8d372b17ff75cac7ffd572bf19565cac2915172b1e5779cac555d672b1df769cac5fdd272b0d1f71cac5a7d472b0b9f61cac5e7d072b085f7ecac597d7b2b1e5f6ecac55c53b2b0b1376cac205d5b2bcaf166cac28cd1b2b15f57acae96556b2b158d6acae5d952b2b0a4d72caea6543e3da595d8cab16563ad685958ffdbe657132ab9958f8fb66562e4299958fc6aa653d32b0d0364ca6a6562c7acea4e4cac77842fb1899591c0a28a3e32b78af70ca6c6562c6a2c12e8cac310d232be5390421786562ffea1958fffb0657552a81958f88bfa563b2ebe9584abb7a5616ae9e9584ebbba563faeae95841bb3a56146e8e95849bbda561a6eb6958673b5a56146696958afab9a561172a695c082b1a563bba8695eeacbea56109aba95edbcb6a57d52a9a95fb528295bd52b09b974dc6aa562ffeca958fffa2a5777caf2958473aca562dced2958ff3a4a56182ee295848ba8a562e2ec2958f8ba0a56112efc95864baf256152edc958519a7257bab2ec95c24aab2577a12cc958be5a32561056f4958515ad2563c66d4958b99a52561566e4958fd9a925612e6c4958659b6c53092b1fff7c4aea455712b0be76c4afac55312b8895744ac5635512b0a4d644af3c142c2d88958fffbc257c12ab0958b7ab4256a06e9095f7728585bc12b1fff504aedc15812bb715404ac585dfe2beee55f8ac3135be2bea154f8ac24e5de2b0b39578ac779d9e2b15e7478ad731dee2b81f106406dc563ffed715f5d2a5c561272e715859ca9c563bcec7158af3a1c56c0eefb15ae63aec56b0eedb15f390a6c56109af2b8f58afe455562b8d15658ac7ffd162bbf39798ac2e35662bc471698ac5f9d262ba589718ac5a15462ba0d9618ac20e5062b16397e8ac28e57a2beba56e8ac579d3a2b1de7768ac7fed5a2b15c5668ac7c949dd58d158fffbd4562c2eb5158ec6b5457810a9515841cb94561272a515859cb14563bce8515d8f48579bf22b1fff5c8ac5dd5b22b16f54c8ad40ddd22ba9e50b0b6a4563ffec915dd0aa24562c2ef1158b7aac45615c6d1158fffa4456149ae115db82a8457d74ac115841ca04561272fe15859caf8563bcede158af3a7856198aee159aafab856b98ece158af9a385617e6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe80d86288ccf3501b84756406c5dd5101b09f57806c2bd5601b1e3f6806c2afd201ba7757006c58f5401b97756006fffd5001b1e0559ba7ffd79deabff58462b7fd787ea9ff58f78bbfd61a36aff5844db3fd63ad68ff58475bdfd61836b7f586a3b5fd62d6297f58ec8b9fd62f1aa7f58b71b1fd7ceea87f58f49befd63f8abbf585e2b6fd6125e9bf58bb7bafd691a2abf58b82b2fd677a28bf58b19bcfd63e66b3f58f19b4fd6116693f58af9b8fd61916a3f58445a31d387eb16e341fac3425fbebaef55efac5e35bbebe5f54efac7a4ddbeb0a4756fac75ad9beb15eb46fac306debeb0c3b5afac2ac5abeb73114afad59441849e5f58536a97d63f8ac5f585e2a17d6125ef9f58bb7ae7d691a2d9f58b1ca67d62e0ae9f584e4aa7d677a2c9f58590a27d62c66f1f58599ac7d66942d1f5c5d0a47d63c66e1f58b99a87d62be6c1f58b05a07d61816fef58474afbd674eedef5844ca7bd63afaeef5b0d7830635deb178d73ba73bd6190a8ef58b71bdbd75eeab6f5850ab5bd7a5ea96f58eb5b9bd61836a6f58558b1bd6151286f58f78bebd61136baf58475b6bd61a8e9af58bc6babd7ceeaaaf58f49b2bd613268af58ee8bcbd67faab2f5b0de8207ba5eb0801497ac2b8dc5eb16e3517ac346d85eb0cdb417ac291df9eb1ef15e7ac7a95b9eb0a894e7ac2295d9eb1e89567ac2a9599eb1e93467ac2ac5e9eb081f5a7ac7ae5a9eb1daf4a7ac264dc9eb0a1b527ac586d89eb0a39427ac22a5f1eb0b6b5c7ac5dadb1eb15db4c7ac2fadd1eb1611547ac290591eb1641447ac2985e1eb1e79587ac24bda1eb176f487ac2725c1eb08e9507ac57cd81eb1e33407ac342dfeeb17ab5fbac855dbeeb16134fbac2d85deeb17fd1a2a6bdd63c76cf75869da3dd63ad6f7758bb5addd61a36d7758b0d958432eeb0c8555ba79dd61aa647d0d3bac79c58eeb0c854dba61dd62dc6fb758652aedd63bf2db7598b387a4b36eb8b7575bac58f556eba27565bacef45c7698b758b1ebcdd75aeab37584c2b4dd6170a9375840fb8dd62edea3758bc6b0dd691a283759de8bf5d62c66bd75a2bd9e5f3baeb27fb4ebac5e35daeb15cd25be6b5d7f4eacd75c33aa35d6d352f5758ee2ad5d614a2d575860da55d61436e5758b0da95d6a622c5758eb5a15d616d6f9758bb5ae5d63cb6d97584bda65d62ef6e9758f7daa5d61536c9758b7da25d617d6f175869dac5d6190ed175850aa45d6750ae17585faa85d6192ac175c73aa05d6125efe75f8a2af9d62f1ade75ab27a79d615aaee7595daab9d6132ace758511832331ceb16357b3ac59856ceb09096b3ac58452ceb1fcd733ac33f54cebdb55633ac5865a1098675f13aa49d3f4eb1e836d3a6e9d618363884ed3af89d534eb9275753ac771554eb0a51653ad4c4514eb178d793ad8b3d64eb1661693ad2a45a10992758bc693143c4eb3bd1513ac58cd84eb0b33413ac32cdf8eb1e335e3ac5ccdb8eb0ab34e3ac26add8eb086b563ac28ad98eb178d5cac631d62c72f4758662ad1d61392d475e214a51d61772e4758474a91d63d86c47593d682ae308ebfa597c3ac777570ebf1996c3ae9ed530ebd2d9743ae41d550ebf299643ac563510eb2cb7783ac8e0560eb1e3f683af9d9477a19075e3d4b81d63de2a0759573b01d61a3680758b8dbfed62b1abfb58eb5b7ed62ed69fb58af5bbed6180eafb591c0b3ed63c7e8fb59de8bded6f5a2b7b595dab5ed6124697b59732b9ed63ba2081ed3dae2ed58f6b1e3f43dac8e05f76bd2d95ddac7fedb76b0c074ddac75add76b176b55dac57ad976b171b1ac462ed74b6af3b5855faced7c76ad3b5d4daa4ed63ce2f298f1dac29b5476b0ae361dac5635076bb3057edad593d7b6b084b6edac592d3b6b1e3376dac22cd5b6b17cb66dac5ead1b6b1dab7adae45856b6b676f6adac558d2b6b376572dac5b0ce3b9a5b5e4dab16d62b1a85b5d4dabe6d63ce2b9b5d94cb66d6170a99b5dc5aba6d63ad63230d4daf1ea455cdc9b5a468a26d6170af1b5ee5aac6d7556ad1b58ae2a46d73d6ae1b5ff5aa86d62bd6c1b58eb5a06d61a362a66ff5aece457d6b1f076f5af92d47f499eb58528bbad6596eaeb58b30b3ad67e028eb58b71bdad62c6ab6b58ef5b5ad63fd696b585b5b9ad611d6a6b5854db1ad616b686b58b7dbead62d0ebab58484b6ad6c1829ab58fe6baad614a61f82d55ac24bd956b4377455ac207de56b1dd1595af0ad5a56b2b81495aca99dc56b0beb515ac29444f61c2b5868da0ad63ad6fcb58af5af2d6488a2e64ee5aee2d5396b1d6b765ac57ad596b0c1b665ac7c1d196b94b57a5ac24bd696b43776a5ad3844103d94b58558b92d613a2a4b58ee8b12d779aa84b5840fbe2d6c76e1daedc5ac346db16b2a674c5acb2145701e8b58b36aa2d62dc6c8b58bffa22d63ffef0b58442ac2d7406ad0b585c4a42d6182ae0b58672a82d613cac0b58ff2a02d7a06aff35c51aafcd62efedf358fbfa7cd611feef35867fabcd615fecf358fd3a3cd62baef7358eebadcd62e1ed7358f87a5cd63d3ee73584cfa9cd615bec7358b6fa1cd6177efb358bdfaecd6162edb358424a6cd61492eb358f78aacd61a36cb35858da2cd62e36f3358f8daccd61136d3358eb5a4cd616d6e3358bb5a8cd63ed6c3358475a0cd63ab6fd358f83af4d61736dd35846da74d617b6ed358663ab4d6180ecd358aada34d61a8ef535d3aaad4d7f4b2d5358eeea54d64702e5358f1fa94d62e42c5358626a14d7ddcaf935a468ae4d6157ed935d89aa64d7126ae9358f49aa4d619fac935d7f887e0b126b1e03789ac22b45dadb1358536b44d6143291358497b84d7d32aa1358b1cb04d6a2fe8135f8a2bf8d6fc9ebe358ed7b78d69d9e9e358640bb8d61262ae35840fb38d688ee8e358fa0bd8d6437eb63584a8b58d7306296358af9b98d62fe6a635854ab18d63c6686358459be8d62f96ba358ed5b68d6f9de9a3584f6ba8d61446aa35842eb28d62ad2ba28c51ac5ffde46b1fff591ac3525a46b0c49491ac5925c46b08e7511ac339d846b) (ReplayFast.packedGroup 6 0x166d4be6c5ffdcf9be08553e6e3b058f9b171143e6c77fdf79b09675de6c30ddb79b168f4de6c7e7dd79b1ddf55e6c5bfd979b09bf45e6c79dde79b46a959e6c57a5a79b1fe949e6c2375c79b1ddd51e6c2475879b16bd41e6c2cfdfb9b0c4d39ad6f737a29a1f36eee6c5ffd3b9b16cf76e6f37355b9beccd68a6737362ffe8dcdf45a85b3beb9b3f2d2a976d737f39ad5cd860da57362c36e5cd8eb5a97362ed6c5cd8523a17363bf656fefce6cf1a5739b16b16ce6c2fed339b1ff121c87a7362dc6a9cd8bffb27363ffe89cdf666bc7361486b1cd8449b4736192691cd85b3b87363ecea1cd8f1bb07361a6e81cd8ac7bfb3614bebecd8fefb7b362afe9ecd84ffbbb361226aecd85ffb3b36152e8ecdea46bdb361466b6cd8f26b5b362c6a96cdf966b9b367d0ea6cdd8cab1b3618da86cd8436beb363ad6bacd8416b6b361a369acd8b7dbab363de2aacd85b5b2b3613128acd8ef582c43e59b31cb5966c31b5a59b09cd4966c5825c59bc2cd5166c781475cdc2cd9d73a0b36130afccd85c2af3362c3edccd8b77a73362c7a27faf666c2005599b16816666c5ffd199b1fff7a66fe335699b17e56a66ca405299b0a337266c28dd499b085f6266c79fd099bcb0d044b7e3362ffeb8cd8fffb6337c19a98cdcfa6ba336148aa8cd8aabb233610be88cd840bbc3363c9ab0cd97f3b43367cae90cd8b82859bbc19b1fff5066c2a7d819b0d174066dd2e5fe9b1e4d5fa6d62bdbe9b1e0514f367d362ffeef4d8fffabd37aa9acf4d8473a3d3619cef74d8b73add363fced74d860ba5d36122ee74d8b8ba9d36112ec74d864ba1d36158efb4dea46aed37020adb4d8eeea6d363ffeeb4d8bc6aad375a9acb4d8642a2d37b49af34deea6acd363c2ed34dc0009593b269b0c1b71a6c586d469b1d6b61a6c5dad069b0d1b7ea6c291d7a9b1dfb536c775365a829d4d85fdbb5369866fa30d6a6c7ffd9a9b15e746a6c58e5ea9b0c8537b76d537bdaa8ad8eaa6c5ffd2a9b1e4d72a6e15354a9b095762a6eace4146d854d8bffbe537a91ab94de09cb65362dfe994da297ba5363c0aa94de3d4b2536130a894d85c2bc53619deb14d8b1e8acaba29b17ff48a6c7ffdc29b0b3750a6c79dd829b087740a6c26ddfc9b1db75f26c55ddbc9b15b74f26c25dddc9b1eb75726c5a5d9c9b0a774726c7eddec9b1dc75b26c7a5dac9b0ae74b26c571dcc9b0a335326f52358c9b15f54326c7555f49b81055d26c7775d499da4d8536a69377b6a0ae2f526e7135549b0c856526ff135149b178d7926f1e35649b16616926c5c45249b15eb7126c5fad449b1d6b6126c7dad049b0bfb6d6c7f1362f1abc4db287b7137a89ac78cce26c5635d89b650f5626f7e35989b1e054626c7d95e89bc78d5a26f9135a89b1ef14a26cbafc1a35e44d8b71a91362cc2c44df8c6a11362e22f84d8eb5ae1363bd6d84d8bf5a61363fd6e84d8ffdaa136148ec84d8463a213616d6f04d8fb5ac13611d6d04deac6a413616b6e04d85fda81362d0ec04d8fd6a0136c182ff8d8be6afe365dae1e92efc6e46353f1b0c8577c6f1e355f1b166167c6c5c451f1b15eb7bc6d178d6f1b1d6b6bc6c336d2f1b1ffb73c6c291d4f1bd58d43c671e3765b208b6c3c6c59b5f71b16e35dc6c5985b71b17c54dc6c5c45d71b1deb55c6c5fad971b1feb45c6c2dade71b1f6b59c6c23ada71b0b5b49c6c576dc71b098751c6c2ced871b0bfb41c6c5a1dfb1b60c15ec6c2855bb1b1fad4ec6f3235db1b1f8356c6c5f359b1b0c0946c6c2addeb1b169d5ac6dc9643d25d58d8f56a56362cdae58d8b71a9636125ac58d8f49a1637d5b2f98d8fe2ae6362cc2d98d867ea66377bcae98d8b88aa636123ac98d8ff5a26367a7a41fef8c6c57ad631b171168c6c5985d5b1918d8b71b86363de2a18d868db06362e36818d8f8dbfa361136be8dabe7b7a363ad69e8d8bb5bba363ed6ae8d8475b3a362bd68e8d8eadbda3613f6b68d8b03b5a363e0e968d85a3b9a36180ea68d8aadb1a361a8e868d8642bea361622ba8dc546b6a363d5a9a8d8496baa363d26aa8df56cb2a363f8a32cac546c5b8de51b1fad5946d17eda51b34514946c5d95c51b0a535146c7e0d851b41ff4146c5765f91b1dbd5e46c5865b91b0cb74e46c8ecdd91b0a395646dbdbc116dcc8d8b0694b9b191b1fff7a46c2525691b0d490573752362ffe948d8fffb9237311aa48d8f3bb12362aee848d85dbbe23615ceb88d8519b62362deab6a4cc46c5ffdd11b1fff5446f9c35911b08974446c2a5de11b16175846c28cda11b16f54846c3535c11beba55046c7fed811b0c074046c75adfe1b176b5f86c3215be1b0c1b4f86c27edde1b171b5786c31b59e1b086d4786f5c35ee1bc7a95b86c79c45075d70d9e34a5c3679c60ab0f386c5ffd4e1b57396386ef4350e1b0bff7d86c5bfd761b0b3f6d86c3535361b8b0d7586c5f95561b29016586cbc1449d18b0da297bcc362ffeb30d8f02b4c36130a930d85c2b8c378f52a30d8677b0c366396830d9595bf4363bba8464de86c28cdba1ba4e54e86c8c95da1bae0d5686c78159a1b1f654686c5b95ea1b09855a86c2e15aa1bc7a94a86c27c5ca1b31cb5286cfaed8a1b0c6d4286c21b5f21b3e575c86c5825b21b0c094c86c290dd21b0b675486c78dd921b1fdf4486c55fde21b09ff5886c7cfda21b161f4886c5bbdc21b3edb5086c7775821b17114086c2fadfc1b176b5f06cf8c5bc1b161b4f06c20d5dc1b088d04586b83653cece0d8636a3836aa5ef60d9442ad8367e5ad60d937387bc32c1b17ff7306c7ffd4c1b177f6306c23fd0c1b0cff7d06c2bfd741b1fa76d06c219d341b15d77506c775d541b170f6506c7a7d141b099f7906c2b7d641b16df6906c2efd241b17bf7106c2c5d441b0c776106c7925041ba80d7e06c5f95781b29016e06c291d381b0d477606c75ad581b08eb6606c57ad181b0c1b7a06c226d681bb80d6a06c2afd281b840d7206c78fd481b09f56206c98c454cd840d8b1ebe0372eead80cdc06c2bd45701d80d8b58a60361562))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb0f76f6c5efd5bdb0a7f66f6c2dfd1bdb8ec13a5c7d7b61002b5edc4f6b57b63d02e5eccaf6e93c51e61e5ede2f6a97b63b1ef1ece2f6c59b50bdb16e37cf6fe96573db2e296cf6e8c0533db0a7d74f6ca5a553db321564f6e3d84162189ed8521bc7b76b5ab1edefc0b47b718e291edbcd7b87b6756ea1ede1788320383db3ab740f6c58cdfddb0b335f76c32cdbddb1e334f76c5ccddddb0ab35776c212d9ddb16cb4776c26adeddb086b5b76c28adef81d6ed8b06a5bb794dae6eded36a9bb761dac6ed8af5a1bb617d6faed8bf5aebb63fd6daed8eb5a6bb62ed6eaed8fb5aabb611d6caed8ffda2bb6160ef2ed8523acbb618b6d2ed85fda4bb62d0ee2ed9078a8bb7f3d2c2ed8621a0bb61086fced84beaf3b6556edcede676a73b76b5aecedefc0ab3b7b49aae6ce676c200519db0a6d7a76c2b8d69db087d6a76c5afd29dbef6d7276c7dd549db0c956276c32d509db1f357c76c5e8571db09cd6c76c7eb531db092d7476c34b551db08836476cefc511db6eff7876c250417d1b0ed8536b43b615c690edf3b6b83b62f7aa0ed843eb03b62d7e80ed8fbabfdb6192abf6df7b6b7db6196a9f6d8bd085c43dedb094b57b6c352d9edb1e3347b6c34cdeedb16335bb6c59cdaedb08734bb6ceaddb629e76d8b71a9db77cdac76d8eeea1db641e2fb6d865eaedb6ca1edb6d8588a6db62e22eb6d8ffdaadb6100ecb6d8603a2db612c2f36d8bd0acdb63ad6d36d85b5a4db62ed6e36d84fda8db63d0ec36d85a3a0db613d6fd6d8b8daf5b63c8edd6d8611a75b74f12ed6d8f78ab5b61022cd6d84f8a35b62c12f56d8b30ad5b63e82d56d8fd6a55b6faeee56dca20a95b6185ac56d8496a15b6756ef96d8f49ae5b62c66d96dd8f2a65b612a6e96d8f19aa5b617dec96df078a25b6195ef16d84beac5b62c16d16d8fbaa45b6198ae16d864aa85b6dc72c16d861ca05b6b42a0998ff36c2625eec1be6ddad6b79b7bf029e6ded26bb9b78be2ae6dc736b39b785e2e8c0c736ceaddecdb16335b36c2ccdacdb243d4b36c78cdccdb17335336c2fbd8cdb16cb4336c26adf4db086b5d36c7dd52781da6d863fa69b6197eea6d85b7aa9b7da5a1feee536c5b8d14db1e2d7936f11b564db1ecd6936c5dc524db1f137136dd2e544db7c356136c27ed04db0bfb7e36c75ad78db1f6b6e36c206d38db177b7636c561d58db17eb6636c2a1d18db08437a36c2c4568db16756a36c280d28db1ee17236c5e8d48db1fd104c6711b70122846de784be1b6e16a8488dc36c5ffdb0db1fff4c36c77fdd0db09675436c559d90db0c374436c28dde0db168f5836c7a3da0db1f9f4836c217dc0db1ddf5036c59fd80db1e7f4036c5bfdff5b08975fd6f7735bf5b34654fd6c79dddf5bdf2d57d6c56359f5bf3ad47d6c7815ef5b1d855bd6c33bdaf5bcbad4bd6e3cb5cf5b09bf53d6c78b58f5b66af43d6c7eb5f75b09cd5dd6c5835b75b0c954dd6ed6b5d75b09c355d6f7e044555cbad8bffa2eb6149a0b3ef9d6c2a15fb59b3ad84fdb4eb63f5a93ad8af5b8eb692f6a3ad9a28b0eb6162283ad8f448a903fb5b17ff5ed6c5835bb5b0a4d4ed6c2cfddb5b0c9556d6ed6b59b5bdf8146d6f4ab5eb5b2e2974d66d6b62f96d5ad8415a56b61456e5ad8f19a96b62e66c5ad8559a16b63f66f9ad84b9ae6b61966d9adf390a66b6756ef2b8f4d6c29b5535b17ff64d6d943d135bda4d78d6c7bc5635b09f168d6e5ab5235bd6ad70d6c26fd435b1f7560d6d266d035b80ad7f56dc0157d5b59296f56c79b53d5b16c37756c24cd5d5b2bb56756c9fbd1d5b387b7b56c34cd6d5b1eab0f9175ab63c5ad4f0cb56c5ffdcd5b09cd5356c58258d5b0c094356c5f35f55b1e095d56c8aadb55b17114d56cd145d55b1f435556c270d955b1deb4556ceca5e55b1d6b5956f279419ddd2ad8b36a4ab62ffee2ad8eeea8ab684d6c2adb287a0ab7b49afcad868eaf2b62b3adcad8f4ea72b7015aecad84dfab2b63c5accadb357a32b63f5af4ad84e6ad2b64556d4ad84e1a52b619dee4ade456a92b63ad6c4ad868da12b619b6f8ad8f78ae2b65702d8ad8604a62b63c12e8ad8ef5aa2b6f6fe8c68e456c2005115b15eb7856c276d615b0afb6856cd145215b17117056c5f35415b0bc56056c2904b3b580ad8536bfcb63eeabf2da36e82b53be5b17ff4f96ff4b5de5b0b3f5796c2a159e5b0c4d7b9663cb62ffee72cfb96c5ffd6e5b516f6b96c26fd2e5bfb2d7396c76154e5b1e856396c33bd0e5bed2d060f7ecb7e65abb2d8eeeb6cb684d69b2d868ebacb7965aab2d8690a53c3965b27ef4596cdd94c3b9f32d9714accb74942d32d8efda4cb617f6e32d8bb5a8cb63ed6c32d862da0cb62fd62a28fe96c75557a5b4cf96e96e52853a5b16bd3b5c7b4b6189aad2dbcabb34b7bf028d2d8be5bd4b61056b52d8515b54b63c66952d8b99b94b61566a52d8fd9b14b612e6852d8659be4b6756eaf20dc96e5355a941d92d84188f95b325b166d7496c5b8d525b1fff6496e84b5125b0b437896c5d0d625b8085054b744b6139e912df45ab84b7d39ad14cd096c5ffd825b1fff4096c7e8dfc5bea2d5f16c7b9dbc5b0a174f16c225ddc5bba2d5716e38b4e231ce2d8eaabbf231c5b09fb7b16c77ed6c5b0bfb6b16c75ad2c5b176b7316c7dad4c5b1ffb6316c316d0c5b0a877d16c83c5e891ba2d8fffb68b613ce9a2df45aab733d45b0d2d5516c21b5945b09fb4516c77ede45b0bfb5916c75ada45b176b4916c7dadc45b177b5116c7fed845b0c5b4116c5fadf85bbfcd5e16ec0b5b85bc82d4e16f3735d85be8b55616c2a15985b0b774616c309de85b1ecf5a16c333da85b17974a16c293dc85b1d775216c793d885be0854216f3e55f05b0b4f5c16c353db05b0c4d4c16f25c5d05b3ab75416e7d84e6b5c82d8400a20b61302f02d94f3af733605b08016816c59b5205b17157016c7c55405b094f6016fa2d5005b1db77fe6c27441519bfcd8400b7f362cda9fcdfae6bbf37ef9aafcd8b8ab3f363e2a8fcd9f9682a33ef9b08015be6c2605af9b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdedd85caa7b7616c2eedd8616896735dbb16e3676ec79c51dbb0d2d429c7db761002b6ddd96eb5b763e0e96dd8643b9b763ad6a6dd8bb5b1b762d3686dd8ecdbeb7612f6badd8bbdb6b7618b69add8b88bab761622aaddfe6eb2b7613128add8644bcb76d33672e6d96ec310da5bb097d496ec3255c5bb1711516ec2c4585bb17a1416eef375f9bb0c61672c6f376ca1edcdd84c4a7377bf02ecdd8fd6ab3762f96ccdd84e6ab36319bb08017a6ec7a4569bb09916a6ec7f5d29bb1d71726ee237549bb1e97626ec5e1509bb26897c6ec7cc571bb0c1b6c6ec786d31bb1d6b746ec7dad51bb1ffb646ec296df45988dd8542b6273e1bb1ddd586ec83c5a1bb0cbd486ed2ce5c1bb66f9506ed943cd171c0dd8b36a03762ffeff5d8fffafd772ebadf5d860ea7d763cceef5d8f7fabd763efecf5d8f8ba3d761466f75d8afaadd779c5ad75de0ce834fb2ebb080173aec5ffd4ebb1fff63aefcd750ebb895d7daec210576bb1dd76daec28dd36bb0ce775aec28cd56bb15f565aef38b516bba99d046b7cd761002b35d8bffb4d763ffe935d8bc0b8d763f02a35d8ed0b0d761742835d8678bf57615e2bd5d8b63b757610ce9d5d8ab3bb577a06aad5de680b357614668d5d8688bd5762bd6b55d8bf5b55763fd6955d8eb5b95763ed6a55d8475b15763ff6855d8523be57617f6b95d8b43b657641e2995de8caba576149aa95df74e8269b92bb16f50b0b625761002f15d8b36ac5762ffed15d8fffa4577acbae15d858aa85762e2ac15d858fa057619befe5d8b6faf97617bede5d850ba79762beaee5d86a4ab9761466ce5dfb2ea3977e33a155efb2ec29356cbb09bd73ca759762ffe965d8fffb997754baa65d8f87b19763d1e865d8f73be9762beaba5d86a4b697614669a5de716ba977f53a0c0ed52ee497594bb1d55452eea675e4bb177f78f66c9763de2d25db2c88301b24bb1fff712eea17544bb17e5612ec305504bb29017e2ec291d78bb1e476e2ec75ad38bb176b762ec57ad58bb1f9b662ec56ed18bb0c077a2ee917568bb0a336a2ec2c5d28bb1e3f722ec27d50e39a45d8bffb11763ffe845d847fbe176112eb85d859fb6176ae72985d8526ba1773a5af5b8d42ec5ffd90bb1fff442ee1675e0bbb59d582ee8175a0bb0897482ec3525c0bb57395c36681763ffec05de6cea0177bf3aff9d8b0bafe762deace2cefcec35253f3b573977cef11b55f3bce2d67cec24fd1f3ba39d7bcec77756f3b20f16bcec32f52f3b1ffb73cec301d4f3b1d6b63cec5dad0f3b15eb7dcec5c6d773b17116dcee9e25373b8b9d75ceeceb5573b4b3965cec34b4d1718b9d8ec2bce763d0ab39d84b7b4e763bde939dea64b8e7614c20c2ed1cefb675873b1d8541cec7a15fb3b096f5ecec77bdbb3bc5f14ecef5324185ded9d9714ab6766132a9ece6cec7ffd1b3b0d177acef16742c7db59d8bffb56763ffe959d842fb9676102ea59d8f8fb1676ae72ce2cc2cec5ffdf33b1fff5ccec23fdb33b0b174ccec78fdd33b09f54ef46a6762ffec99df8cea26762dfef1ecf8cec7ffd633bee9d68cec5c5de3d9919d8fffb8677d16a09e6d0cefa2d4afadc19d8bffa06763ffefe9d8f7fafa763efede9df74e87c5b3d3bdf8138027ba761a92ae9d8afabea739d3b1f6b474ec296ccc61f69d8fffada763b0ad69d8f42a5a7617cee69df69685f9b4d3b1fff634ec5dfd0d3b15f50b8b7ea7614daba9d8571b6a762ffe9a9d8fffbaa77b13aaa9d8676b2a76177a8a9d8bdebca7610fab29d8b33b4a763fae929d8547b8a76173ea29d8aefb0a7618fe829d8b7fbf27613febc9d8bbfb72762e2e9c9d845cbb2761466ac9ddc4eb32762ed28c9dd390bd276189ab49de236b52762d7e949d8fbab9277f13aa49d8b72b12763b0a849d8f42b5bb3f13b30997fb66e277d16a0cceec4ec5ffd313bd51d744ec5f95513b0815644eca405113b0a47784ec791d613b0d47684ec75ad213b176b704ec23ad413b15eb604ec7e6d013b0c077f8ec226d7e3baf1d6f8efdc753e3b16df778ec28cc17bdaf1d8bffb3c7617fe8f1d851982bfbee3b1fff5b8efec75ae3b0a334b8ec7c3dce3b0b17538ee1c758e3be8b5046761c76f4b22a28fd8ec5ffd763b1fff6d8ec77fd363b1567758ec28dd563b085f658ec79fd163b0897798ef3735663b2b81698ec3135263b09bf718ee0c75463b95ed618ec77745451831d9d5bbf4762c66bd1d8599b747619669d1d8f19bb4762e66ad1d8559b347613568d1d8435bd4761456b51defc0a6f03aa3b17ff4a8ec7ffdca3be91d528ec2ffd8a3b0bdf428ec7bfdf23b08ff5c8ec225db23bcdcd4c8ec5ce570d9e91df88eaa477d16ac91d8f67a2476189af1ecf88ec5da5623b1f39688ec7e8d223b0c4d708ef4875423b1e85608eff875023b083f78f67f87614dabe1d8571b7877e3da9e1d8521bb8762c86ae1d8f21b38761a868e1d849bbd8763b1eb61d8ebfb58762bfe961d867fb9876143ea61df610b1877b43a861d8690be8776602ba1d8eeeb0583b43ba8a16f04668762c66ea1d8659aa8763c66ca1d8559a28761356f21d8515ac877bf026182e90ec5b8d243b1fff710efb075443b0b45610ec5d15043b17f77e0ec2c7d783b179f6e0ec797d383b2a15040b7b0763ffeac1dc60eb3076192ef1ecc60ec2005e83b15815a0ee6fb5a83b1ddd4a0ec32f5c83b0b3d520ef6fb5883ba5ed420eee075f03b0b7f3e1a6e077303ad81d849bbc7b3303b89ed740ee2075503b15ff640ef37043efd881d9078bc0775a02b01de048b40769672901d94b4b8076ba9aa01d8ffdb0076100e801db37cbffb6f3aabfed8588b7fb612fa9fed8eb5bbfb616d6afed8570b3fb6c1da8fed8644bdfb63f06b7ed8fcdb5fb6173697ed8af4b9fb616d2a7edfa88b1fb619fe87ed855fbefb6125ebbed8fba96adbb7db176778f666fb61002ebedeef6aafb62f02cbed8f33a2fb63ecef3ede684acfb62bd6d3ed85f5a4fb63fd6e3ed8eb5a8fb62ed6c3ed8475a0fb63ff6fded862daf7b62d0ef448eef6fd7b53bdb) (ReplayFast.packedGroup 6 0x175f557ec7d7d95fb1edf457ec5f7de5fbef7d597ec5da5a5fba721497ee2585c5fb0a85517ec313585fbc46d417ec757df9fb1f755e7ef2df5b9fb1d854e7ec7a15d9fb1e6f567ec27bd99fbe0fd467ec7775e9fbc5f15a7ec7f3da9fb0cc54a7eee3f5c9fb0b51527ec5e2589fb61d7427ec7e45f1fbb57d0f656e3f6c3aed8fd8fc8a63f62d96e8fd84e5aa3f63c66c8fd8b99a23f62ce6f0fd8bb9ac3f66f02d0fdf390a43f63f42d7a0f07ec2b8d41fb0ad5607ec212d01fb164b7fbec78cd7efb08b36fbec5ead3efb1dab7ef87bdf7225a1e4ed7bec7ac59efbe57d47bec7c45eefb08915bbec3245aefb0a914bbec5a45cefb159753bec795d8efb1ed743bee55f5f6fb34655dbee9c85b6fb16974dbec3135d6fb0a8555bee75f596fb296945bec99a5e6fb321559bec2c45a6fb837d49bec79c5c6fbed9d51bec777586fb0cbd664060df63de2fd7d84c4af5f63d12dd7d964c9bdeb3afb1d8576bec315d5afb61d766bef79851afb1ecb7abec29956afb0d336abec21cc2c61957dc89685e5bcafb78af74be695f62dc6c57d8b1aa15f614a61efcfcbec342572fb1e714c96765f7343a997d9de898edbd2fb1eb154befa6f592fb0d0144bec5a85e2fb1ea158bec2685a2fb15a148bec31c5c2fb1ec750bec2c9d82fb0ba740bec319dfcfb1d675f3ee66f5bcfb17694f3ee9c85dcfbb161573ec31359cfb0a85473eeaef5ecfb1f655b3ec5b95acfb1d854b3ec7a15ccfb0d27533ee91f58cfbff19433ec2005f4fb15a75d3ec7dd5b4fb827d4d3ec7c1dd4fb0c87553ec5a1d94fb1d6b453ec5dade4fb08eb593ec5a6da4fb1d9b493ec25edc4fb177b513ec316d84fb1feb4d6e609f61886fc7d84beaf1f6192adc7d84e1a71f6196aec7d84a5ab1f61a96cc7d8f19a31f61a66f47d8be5ad1f62f56d47d8ad5a51f7bf02e47dc8b08558b48fb16e3623ec777508fb20f17c3ec32f570fb80916c3ec7fed30fb0c07743ec569d50fb1d6b643ec5dad10fb1f75783ec57ad60fb09fb683ec7a1d20fb0b47703ec5c6d40fb1e47603ec5c4500fb0b117fdee9e257f7b09276fdec58353f7b0c2377dec32555f7b09c367dec8aad1f7b09cd7bdec7eb56f7b09896bdec24b52f7b1ef173dec7a4d4f7b166163dec254d0f7b16277ddec25f5777b0cc56ddec30e5377b169975dedd0e41969abbd8571b2ef781228bbdd680bcef6c1dab3bd8b13b4ef7db3a93bd8eeeb8ef641e2a3bd865eb0ef6167a83bd8ffdbf6f6100ebdbdb37cb76f696729dbd8eb5bb6f616d6adbd8493b36f6bdca8dbd8fcdbd6f62e0eb5bd861cb56f612fa95bd85beb96f62bd2a5bd8fc1b16f63e5285bd84febe6f61106b9bd8eacb66f61aa64438ccdee44b4184de9bde75eaa6f7225ac9bd8667a26f63aeef1bd8ba7ac6f63e9ed1bd8b27a46f63f2e81bcf0decbf9d437bd92d60dec7c14109d81bdf75ebfaf7bd7abebd8f0298ebbbd7b1e4d4f5eed73455cdeebddee6abaf6150ae91ce75ec29b51d7b17697b5ee74f56d7b0b496b5ec5d252d7b1f49735ec23254d7b1d97635ec77dd0d7b1e0f7d5ec243d757b098f6d5ecd195357b0b37755ec3135557b0a85655eee2f5157b1ddd795ec83c5657b0cbd695ec7fed257b0c07715ec75ad457b176b615ec57ad057b171b7e5ec5c45797b0b116e5eef155397b17a1765ec2585597b08f7665efe2f5197b1d857a5ec7a15697b0af76a5ec7bdd297b1625725ef12f5497b0a610bbb712f6187284bd866288513f17b4b3930426e2f78be2d8bd8bbba62f72e7ae8bd8af5aa2f63fd6c8bd984ca22f63ad6f0bd8475ac2f63b0ad0bd8f42a42f63ff6e0bd8523a82f62d0ec0bd857ba02f63deeff3d8621afcf61086df3d8662a7cf612faef3d84feabcf6556ecf3d847ba3cf61872f73d8b12adcf61932d73d9f98855632e7b1711739ec5e854e7bed9d639ec76150e7b1e857d9ec2bdd767b1ef76d9ec3315367ba33d759ec270d567b17b9659ec322d167b168b799ec78cd667b0ab3699ec232d267b15cb719ec77d4c3ada33d8b91b0cf619a2833d84fcbf4f63d16bd3d8f19b74f63f229fa0ce9ec5e35da7bb53d569ef64f59a7b169f469eca455ea7bc83d04db6d4f6169ad53d863fa54f6e972e53dc760a94f63f46c53d8f02a14f62f0af93d8f42ae4f7fc3a0876ec9ec7ac5327b0ae3749ee08f5527b1f4d649ec2335127b0ccd789ec275d627b1fbf689ec25fd227be161709ee9c85427b0a85609ef11b5027b08bf7f1ec7dd57c7be23d6f1ef17c53c7bc1ed771eef9055c7bda3d671ec2e551c7b09fd7b1ec210d6c7b16876b1ec23ad2c7b1feb731ec2c454c7b94c9631ec25850c7b650f7d1ec2ed5747b33116fc0768f69bfe9a3ddf20ba8f6172aaa3d8edab28f62e968a3d8fa5bc8f63c66b23d8699b48f61096923d8fe5a7a73c47b1ddd511efc375847b5ed75b60608f719bafc3dd390af0f668cadc3dcfeea70f63bbaec3d9078ab0f70122cc3d8ffda30f6100ef43d8603ad0f63ad6d43d85b5a50f62ed6e43d8af5a90f613d6c43d8b8da10f62e22f83d8588ae0f74f12d83dd41ea60f7107ae83de41e825db507b0a77641ec2a15f539883db287bc0f7e1bab03d8408b40f63c0a903d8b72b80f63b0aa03d8f42b00f62c1a803dd876bff763e82bfdd8b5bb7f76487a0c80cfeefb675dfbb1e0557eec7d959fbb1e8547eefba75efbb09775beec29ddafbb16b74beee6875cfbb846d53eec5edd8fbb1f7543eef3775f7bb09fb5deec2fedb7bb1d6b4deec7dadd7bb081b55eec346d97bb0cbb45eec25ede7bb177b59eec2c1da7bb17eb49eec2a1dc7bb171151eec2c4587bb084341eec2fd5fbbba7895eeec27f5bbbb639d4eeec3255dbbb0cb756eeff9b5c3b9cdddfb6ea37762bd6f5dd8ff5ad7763ad6d5dd8475a57761036e5dd865da977612f6c5dd8bbda17763ff6f9dd8583ae776148ed9dd8b43a677617eae9dd8621aa7761086c9dd864aa277613faf1dd955bac776c73ad1dd865ba47775dbae1dd8400a87761502c1dd8fe8a0776436afedd8640afb76131a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x84c3dea1be30f4686b8c38519b630fbe8698c3c461ba30e2feea8c3858fb230f225a164ec461c7ffde187e0c35861e030da18717574861ebd0c142de0c38fffa830e172ec0c3d7a187b9b0187912d7fa1ee8b57e871f9757a177d0e161e9f43866fbbd0f225a1f4ed7a1c20059e87874347a1c2605ee8708015ba1c5605ae87b5fd4ba1e44b5ce8791fd53a1f86f58e870d4d76a161d0fa686bb42fda1f1c75ba85bb43e6a1b6d0f7a869b43d1a1bad0f7b9aab438519b2d0fd16a8b4384a7bcd0f6bfab343f1a1bb50ba6870b7749a1fa2d42e6de343eb52a28a34687080161a1c5e0506871f817ea1e44b4144dbd438bffa750bba871f0f6bfe6750e3d1eabfcf6a1c303d5a87912d06a77350e2cda8d438b0ebd50e3c3ad12cdaa1c2005aa8717694aa1c5605ca87080152a1c5ffd8a871fff42a1f290df28717815ca1c2a85b2870cf14ca1c2bc5d28716c754a1c271d92871fc744a1c5c9de2870aa758a1c5e9da287086748a1c599dc287156750a1c7d9d8287cd0940a1c28cdfc8715eb5f21c2fadbc8717eb4f21c7faddc871d6b5721c5dad9c871f6b4721c23adec871ffb5b21c291dac870c5b4b21c2fedcc8716875321c83c58c870c434321f4655f4870a4d5d21c269db4879d894d21c7815d48717855521fa4743b8dca438bffa290e3ffef243ff81ac90ff106d243ddc1a490e11cee2438673a890e2dcec2438f73a090e3fcefc43840baf10e182edc43848ba710e1a2eec438b8bab10e112ecc43864ba310e152ef4438563ad10f9c5ad4438b0ba510f4f06e443cbc1a910fe086c4438eeea110e41e2f8438ffdae10e180ed843c716a610e3ad6e8438bb5aa10e1836c8438b8da210e3c9ab778f821c2005608780436821c321d2087176b7021c586d40870c5b6021dfb243fd180438621bfe0fef06bf838eb5b7e0e3f369f8384fdbbe0f3b12af838603b3e0e2ed68f838f23b5e0bef070a475bc1e38b5af071e4d68ca65e0e3ffee783d75e82b9b4f071fff63c1c78150f0717857dc1fa47415cdbb838b36b6e0e2dc69b838bffbae0ff906ab838521b2e0e16868b838ba1bce0e1126b3838649b4e0e16ce93838f1bb8e0e1a6ea3838ac7b0e0e14be83838fefbf60e2afebd8384ffb760e17da9d838ff6bb60e1226ad838b89b360e17fe8d83d2c1bd60fab06b583852687cfbab071d554ac1ebaf5cb071e4d0abb6960f4806c5838abba160f7306f9838eaaabaf373071f3f6cc1c26f53307378374c1fe19553070a8564c1c75ad13070b0778c1cea5563070c6d68c1c21b52307265170c1c210d4307ca8360c1c5b9503071d857f41c7a157d0716ef6f41c587d3d07ae837741e02143de1ae838b04b3a0e2e228e838ef5bda0e17d6b683ea64b5a0e16d696838bb5b9a0e3e5ea68385adb1a0e18b6868385ddbea0e106aba83863ab6a0e11069a838614baa0e17d2aa83866c85e639507f97d4541c7bc5e50716095941c5c45a5071deb4941c2fadc5070b6b5141c5dad85070d074141c316c5951fc83dc36af20f9c5adc83dafea720e147eec838f53ab20e101ecc838b8fa320e3eaef4838b9fad20e12bed483846ba520e2c7ee4838f8fa920e181ec4839a32a120f06060bb6fc41c7ffd71070cff6c41c2bfd31071fa77441c575d51071dd76441c5c3d11071f0f7841c7a7d6107099f6841c2b7d21070bbf7041c5efd41070b176041cd19501078303063b7fc0e3ffebf038bf2b7c0e52029f03d78ebbc0e148eaf038f23b3c0e3ad68f038bb5bdc0e2bd6b7038fcdb5c0e180e9703e381b9c0e3e1ea703c38e82c5b8e0717ff4381c7ffdf6070a335d81c77fdb60709674d81c30ddd6070a375581c5a3d96071e8f4581c7e7de607085f5981c777da607167f4981c79fdc60708975181cd19586071e774181c2a1512b9fd038400af40e2ffedd038fffa740e2b1aed03c7feab40f0806cd03d281a340e1882f5038413ad40e3d1ed50385c7a540e3dcee5038519b100b4a0717ff6281c7ffd0a07de037c81c2ffd720715676c81c28dd3207085f7481c2f7d52071e7f6481c225d1207b86d7881cd195620729016881c79dd22070a477081c791d42070c4d6081c75ad0207176b7f01c56ed7c070c07522e7780e10029e038b36bb80e1466ae03c301b380e162a8e038b8abd80e2d4eb6038babb580e163e9603866fb980e187ea6038bc6b180f6cba155ec301c7ffdf407bc035d01c33c5b4070af14d01c5b1dd4071f675501f3425940715eb4501c5fade4071feb5901c75ada4071f6b4901c23adc4071ffb5101c291d84070bfb4101c5a1df80720f168ca6f00e3ffedc03e601a700e152eec03e716ab00e2f1a1616e601c5b8d1807c4037a01c224d68070c936a01c34dd2807a4037201c21342aeda4038bc2ab8338807b5fd6efe6100e2ffef8038fffae00e11fed803857fa600e3f4ee8038433aa00e2baec8038eeba200e2e1ef0038f87ac00e3d3ed00384cfa400e15bee0038b6fa800e177ec0038bdfa000e162efffd9a32afff618eedffde7fea7ff65202effdf92aabff7907a1e3ee7fec31350b398ffdbc57bdff72ffab7fde38eb5ff72c1a08cecbfec7ffdcffbabfd53fec28cd8ffbbbfd43fec5a9df7fbf3fd050b6eff63ffedbfdc896a6ff613ceebfd8513b4ff357fb17ff65fec2ffd17fb0bdf6ee67cff61002b3fd8ac0b4ff7225a93fd84e7b8ff76bfaa3fdc896b0ff63e9e83fd8b27bf7f61a9ebdfd8fcbae4b3bbfbce2d4efeed675dbfbcd9d56fec235d9bfb0c0f46fecd195ebfb084d05db6d7f63d62d5fd8571a57f63aaae5fdeb7ea97f614e2c5fd8522a17f62c8af9fd84a2ae7f62caed9fd84aba67f617eee9fd8f0faa7f6153ec9fd862fa27f723faf1fd9a32ac7f7c3fad1fd862687adb23fb912d0527787f668caa1fdd390b07f63d6e81fd8542bfbf796fabefd8ec2b7bf614de9efd8b06bbbf70342aefd8fc8b3bf7bcc28efd8fdcbdbf63beab6fda7e18322badfb0a6d4b7eebdf5cdfb1615537ec78558dfb0d15437ec229df5fb1d575d7ec2d5db5fb1ff74d7ec347dd5fb) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16e77bb1c7b9d6ec71fe76bb1c205d2ec70c1773b1c245d4ec70d1763b1c5c5d0ec71f177db1c225d76c70c976db1c2b1d36c7f26360117ad8e2ffeab63c3e1b2d8e3d1e8b63842fbcd8e3dfeb363dab1b0d8ba6c717ff49b1c7ffdc6c70bff51b1e1f0c152dc3638bffa0d8e3ffefd63f351af58e11cedd638b73a758e3fceed63860bab58e122ecd63844ba358e192ef5638563b008b6ac717ff6ab1c20c52ac7f16372b1e1f0d4ac70bff62b1c7a3d0ac70bdf73517e58e2ffeb963f4b1b658e2e0a99638b28833bbd2c78f2354b1f3b0d92c7081544b1c7795cd45f1638bffac58e3ffed1638473a458e2dcee1638f73a858e3fcec163840ba058e182efe63850baf98e122ede63868ba798e2e2eee638f8bab98e112ece63864ba398e152ef6638563ad98e1466d663f931a598e3c0ae6638ef2a998e2f0ac66384c2a198e170afa63d1e1ae98eafaeda638bf3a698e17ceea638bbaaa98ea06eca63ea46a298e2c7add74f931c7ffd64c7f0636931f3b0d24c725897131c24e544c70c856131c779d04c798637e31fe28d78c71fff6e31fb18d38c7178d66317b18e3ffeac63ec31b318e2c2e8c63999ebd18e1002b463868db518e2e3694638eb5b918e2ed6a463860db118e2b7684638603be18e2d62b86391c08ea8bb0c71fff5b516618f5e46e8638eb5aa18e148ec863ab7fa218e690a1dfaf831c7ffd60c750376831c5bd520c716177031c5e3540c7ab236031c962500c709e77fd1ed68d7f47166d6fd1c5b8d3f47163577d1ee9d55f471d6b67d1c25ed1f47177b7bd1c7fed6f470bf56bd1c83c52f47ada373d1c5ac54f470a1b63d1c586d0f471e1b7dd1dd0f577470b6b6dd1c5dad37471f6b75d1c2a6d57470d0765d1c321d17470a5b79d1c5fa567471fe969d1d1aa52747092971d1c2475474709dd61d1c5b75074715dd7ed1c32357b470b836ed1c26b53b471efd76d1c594c1211ada3d111b368e14b68da38fb5bd68e3c363884dad1ea68dab4709d14ad1c7bc5cb470d1b52d1c5c6d8b471d6b42d1c5dadf3470c1b5cd1c7e6db3470c074cd1c5ac5d34720f151116a68e1562c9a3860da268e1436f1a38b0dac68e3c36d1a3ba1ea468e3ad6e1a385b5a868e2ed6c1a38fb5a068e1a36fea38ffdafa8e1a0edea3869da7a8e3bf6eea38643aba8e14b6cea39078a3a8e2fd2f6a3c7e187fa36d47163d6b51f65f52d471dd10bf379a8e2ffea6a3c3e1b1a8e3bfe86a384b3bea8e186ebaa38b47b6a8e3f3e9aa38eefbaa8e2cfeaaa38f3fb2a8e2dfe8aa3cc11bca8e1062b2a3eb91b4a8e4b1292a38f1cb8a8e190aa2a3c791b0a8f314682a3bbe1bf28e3de2bca3868db728e16369ca38eb5bb28e16d6aca38af5b328e18368ca384fdbd28e13d6b4a38b58b528e10da94a38400b928e1502a4a38520b128e3c2284a38f1682043f1470ab15c51c306db14787950b0d6628e3ce2e8a3d791aa28e3ad6c8a38f75a228fa146f0a38558ac28ff72a161ae851c2005214738857051c586d4147934d6051c5dad01470beb7f91c77ed7e470c6d6f91c58253e471e117791c20841021af23860db3c8e13f63c68c791d40ddee4757395b91c5e359645d7238bffa5c8f4786e7238bbaa9c8ea06ec7238f7aa1c8e19eafb23ab9caec8e2f1adb23864aa6c8f1646eb238b67aac8e190acb238b1ea2f0b164717697991f988d66471e716991c59b5264738857191c306d46470a1b6191c586d06471e1b7e91c75ad7a470b6b6e91c5dad3a471f6b7691c7bad5a47163b6691c7fed1a470aeb7a91c2fad6a470d3b6a91c77ed2a470a5b7291fe48d4a4717e96291c7fa50a47b9235b117e48f8246166cdc91c2005b24716e34c91c3085d24716695491c31a5924716114491c2825e24716095891c2855a24717ad4891c5b4c1349e1238b36a848fdc46c1238eeea048e84d6fe238aceaf88e2bd2de238628a788e18c229c8f711c20055c47166d6711c5fa51c471fe97b11c58856c4765996b11c24a52c475aed04087988e2ffea623c111b188e3de28623868dbe88e3ad6ba23860db688e3f369a238b58ba88f4446aa238eeeb288e2ca28a238677bc88e3e0ab223ed26b488e15aa92238eeab888e172a7452d111c2005844709410ff46088e2ffefc238684af08ee6b6dc238eeea708fbf02ec238be5ab08e1056cc238f19a308e2e66f4238b65ad08e12e6d4239028a508e4e2ae4238677a908f0846c423e74e8786b08470ab17c11c5a249ca5b8238f78b608e19129bc2cc11c5ffdd0471e775411f373590470a854411c2135e04717695811c5ce512b9d0238bffa408e3ffee023851ba808f0f860ce6e011c7ffd00470ae77fe1e46757f870a856fe1c5da53f871f3977e1f03755f87a3c367e1c313592b98fc38b36bdf0e3de2b7c3a4e9b5f0e125297c38bd6b9f0e123aa7c3d2beb1f0e2dba0b82c3e1c22e5f78715f551e16ef0fa5e2dbc3e680a8f0b37870a410b087af0f9a020866d5e1c336d97871ddb30db62f0fb49ad34cf9e1c5ffd67871fff69e1c7bfd27871f7f71e1c57d43e2da3c38b36b0f0e2dc683c38bffbf70e3ffebdc3e761b770e103a9dc3860ebb70e143aadc385deb370e15268dc38b49bd70e14ceb5c38f33b570e2fae95c3841bb970e191ea5c38ecfb170e13be85c3843fbe70e3dfeb9c38affb670e3efe99c38f8bba70e1466a9c386a4b270e42a289c3ef61bc70e159eb1c3f45ab470e2cee91c3e09cb870e2b1aa1c386a6b070e81da81c38642bfb0e1a7ebec38b1ead533bd8734654f61f38b5dd8716775761ebaf41a7dcec38fffa3b0f2986f6c3860aadb0fa06ad6c3c561a5b0e15fee6c38eeba9b0e3e1ec6c384cfa1b0e2dbefac38bdfaeb0e162edac3fda1a6b0ff4b2eac3bd2caab0e1092cac38524ac973158717ff7961c7ffd65870d496961c252525878c8d7161c239d458716e76161c7f9d05870c177e61c285d798709176e61c225d39870c977661c2a5d59870ac76661e46751987ce2d7a61c585d69870c4d6a61c2a15e33994c3fe81b930f6a86a4c3fda1b130f9a86) (ReplayFast.packedGroup 6 0xd353e1a9a4d4e2ed2e353dea9a8d4e182ac612e1a9f408c3bad8353cb8987c3bfaa7d363057f6f54f8126dd53d34ea754f0f86ed5384faab54e15eacd53867fa354e3f4ef5538aebad54e2e1ed5538f4fa554e133ee553856fa954e177ec5538bdfa154e3c7ef953855fae54fedc6d9538418a654e2f1ae953d309aa54f1d26c953fe29a254e3bbaf1538ac1ac54ef4b2d1538f41a454e197ae153859ea854e2d06c153ad6ea054e3ff6fe538403af94e180ede538503a794e9672ee538eb5ab94e16d6ce538bb5a394e3ed6f6538675ad94e2bd6d6538fcda594e3ab6e653861da994e3c76c6538f9da194e13d6fa5385cdae94e11b6da5385eda694e2e36ea5384adaa94e3c8eca538f6da294e2bd2f253a0e2ac94f4c26d2538f38a494ea2aae25385caa894e192ac253ed26a094ee8a61dd4fe29e614d78a715e56e29ca40538a71fd37629c291d58a70d476629c75ad18a708eb7a29c306d68a70c9b6a29c7e6d28a70afb7229c226d48a71fe96229f4e4d08a708017c29c58d570a70c516c29c7f3582c99853d309ba14f9726a853b5feb214e5fca8853ea49bc14ea136b053c829b414e18a274a8c829c2005c0a71ef15029c7b4580a708a54029c7cc5ff27c2235fc9c59b5bf2716e34fc9e984ddf271f9b57c9c316d9f271d6b47c9c5dadef270cdb5bc9c776daf271ffb4bc9c2c1dcf27abc353c9c321d8f2716b943c9c79a5f72708695dc9c2015b727091d4dc9d8e75d7271da355c9caec41705cb93840fa2e4f343af393e1c9ace4f7326176ee9c9c7bc52727080171c9c2745472709410f9870e4fab2683938ee2bf64e14a2bd93b318b764e3f369d93842dbb64e3ad6ad9385b5b364e19b68d938aedbd64e3d72b5938b14879e3ab27a6134ac9d98c5cb271f9b52c9c75ad8b270d1b42c9c7bc5f32709d11ef26e64e2c1ad9938571a664e192ae99384e1aa64ec422c993f07ea264fbf02f1938be5ac64e1056d1938615a464e3c66e1938b99a864e1166c1938b65a064e1356fe938435afa4e1596de93c8b0a7a4e3beaee938b31aba4e3feace9384918e8231d27a6137b49c2c156d271f056b49c207d2d27176f7349daff54d272fe56349e984d0d27d4937d49c7775752715836d49de96535271e837549c32f5552716836549c7fed152708077949c301d65274b396949c75ad25270b6b7149c5dad45270ceb6149c57ad05271f9b7e49c756d79270c3b6e49c78ed39271f3b7649c27ad592708db6649c256d19271e477a49c57a569276a4920e27524f4c269493a84db924ecc62a4939480b124e10b68493862dbe24e16d6b8938bb5b624e153698938aedba24e1a76a893f049b224e3b8a88938630bc24e14a2b093850ab424e12129093c3ba87cc3c127a6135049da9243de1c0938bffa024e3bfeff1384b3afc4e186edf138b47a7c4e3f3eef138eefabc4e2cfecf13847fa3c4eae72f713c389adc4e3c9afe12eb89c5ffdd64597138bffb9c4e3ffea7138f47b1c4f0f861ee6c389c5ffdf6271fff5d89e984db6278c134d89c5f95d62708155589ca40596270a334589e8f0de6270a475989c591da6271e474989c351dc6271dff5189c259d86270c374189c5a3dfa271e8f5e89c7e7dba27085f4e89c777dda27167f5689c79fd9a2716ff4689c7bfdea2708975a89c75adaa270b6b4a89c5dadca2708eb5289d5ce58a271ef54289c33d5f2270ceb5c89c306db2271f9b4c89c27add2270c075489c226d9227fe134489c5e35e22716b15889c2ac5a227f9634889c5b3dc227a2235089c77758227650f4089f848c3de1fe138bffaf84e3ceede13d0cea784e150aee138626ab84e2ed2c0dce709c7ffd1c27a6137b09c30556c271fe56b09c35252c27a3c37309c7c5d8c25a613c07185b7b8c2717ff4309c7ffdf427b2135d09f4d8db4270d494d09c2525d4275bd75509c239d942716e74509c7f9de4270c1766b16c84e3ffed213867fa484e15fee2138fd3a884e2baec2138b87a084e3d3efc13856faf04e177edc13858ba704ff686ec13c2ceab04e3c92cc138bb4bdb8b182717ff7a09c7ffd6827dae36a09c5dfd28271f7f7209c23fd48270cff6209c2bfd08271fa77c09c219d702715d76c09c775d3027170f7409c7c3d50271e9f6409c267d10270adf7809c5b7d60270bbf6809c5efd20270b177009f6bc54027fb436009e16750027a3c37ff1c5da57fc70af56ff1c2afd3fc796e377f1fdb8d5fc7a9e367f1c20051fc7166d7bf1c5b8d6fc7f5e36bf1c306d2fc70a1b73f1c586d4fc71e1b63f1dd0f50fc71d6b7df1c2dad77c7176b6df1c7dad37c70d1b75f1c7fed57c70a3b65f1c2fad17c70d3b79f1c321d67c70a5b69f1c7bc527c720f171f1c7fa547c717e961f1c58a507c716417ef1c24a57bc716116ef1c24753bc71e8976f1c5b755bc70a1566f1c2e0d1bc7165306127d78e1002b5e38b58b578e156295e3ccf1b978f4446a5e38fcdb178e18b685e38eb5be78e2ed6b9e3868db678e17d6b822ccf1de965d3c7471106036a78e3ce2c9e3e8f1a278e3d06f1e38b41ac78eb5ba3884e8f1ee9d523c71d6b70f1c7bad43c71ffb60f1c59b503c738857f71c786d7dc71f6b6f71c296d3dc71fe97771c5fa55dc765996771c24a51dc75aed21d27db8e18eeb6e38542b5b8e189ac0dccb71c7815cdc717855371c7a158dc71d854371c31ddf5c7081f5d71fb4b42edddae3dde1a6b8fa046eae3e9b1aab8f01c6cae3cfb1a2b8e3c0af2e38ef2acb8f4786d2e3f9e1a4b8eb7aee2e3a81ba8b8f89c6c2e38bffa0b8e3ffefce38473af38e2dcedce38ff3a738e182eece38b8bab38e112ecce3864ba338e158ef4e38b7aad38e2c2ed4e3d271a538e15cee4e3fb4ea867349c7083178b17138e2ffe84e3c3e1be38eae72b8e38effb638e12ce98e3861bba38e2d1ea8e38f47b238e3f3e88e3842fbc38e3bbeb0e38b7fb438f81c690e38f3bb838e2f0aa0e3f4b185b3b81c78f2d66e66038e2ffeff638fffafd8e17bedf63c3e18285b3ec717ff77b1c7ffd5ec7eb6367b1c239d1ec7))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5bd75169fd34d85a757394169e1f0df9a71dff5e69c259db9a70c374e69c5a3dd9a71f9f5669c777d99a716ff4669f038c3cedf4d38fffad34ffaa6d4d38473a534e2dcee4d38ff3a934e182ec4d3864ba134e158ef8d3e06e82b9b71a717ff6c69c7ffd31a7fd537469f0d4d51a7ef536469c239d11a716e77869c7f9d61a70c176869c245d21a70b177069c225d41a70c976069c2b1d01a7ce137fa9e1c4d7ea71e4d601177d4f433a9f538f26af733dea717ff57a9ff54d9ea7c35347a9e2d4deea7fb435ba9f384daea750374ba9d6f5dcea7573953a9e1f0d8ea7871343a9c77fdf6a709675da9c30ddb6a7168f4da9c7e7dd6a71ddf55a9c5bfd96a7158d6b8962d4f4c26f353fea9acd4f06a6) (ReplayFast.packedGroup 2 0xc1d38bb4a074fd16afed3c3e19a3ab7da783536f69e8f0d3da717757769fcf0d5da7ebc36769ee34d1da71e057b69c2f956da717e56b69e304d2da7158d7369f1b4d4da7df537da171b4ffaa686d38bb4beb4e2f0abad3e969b6b4e19fe9ad38fd3bab4e2baeaad38b87b2b4e3d3e8ad3856fbcb4e177eb2d3e06e831dba5a717ff4969d40ddc5a7)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xc5d3df69a174e3fcaf9d3840aae74e4b12d9d3ed78a674f1826e9d38bb4aa74fd16ac9d3c27ca274e2ffef1d3df69ac74e3fcad1d3840aa474e4b12e1d3ed78a874f1826) (ReplayFast.packedGroup 0 0x2974e3ffe)))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| neg 42 ||| pos 48 ||| neg 60 ||| neg 66 ||| pos 68 ||| neg 77 ||| neg 96 ||| pos 106 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| neg 42 ||| pos 48 ||| neg 60 ||| neg 66 ||| pos 68 ||| neg 77 ||| neg 96 ||| pos 106 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 1 (by decide)), (m.upC 0 0 [2, 4] (by decide))⟩, ⟨(m.upC 0 0 [2, 8] (by decide)), ⟨(m.upC 0 0 [2, 16] (by decide)), (m.upC 0 0 [2, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [4, 8] (by decide)), (m.upC 0 0 [4, 16] (by decide))⟩, ⟨(m.upC 0 0 [4, 32] (by decide)), ⟨(m.upC 0 0 [8, 16] (by decide)), (m.upC 0 0 [8, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 0 [16, 32] (by decide)), (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩, ⟨(m.upC 0 1 [1, 2] (by decide)), ⟨(m.upC 0 1 [1, 4] (by decide)), (m.upC 0 1 [1, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [1, 16] (by decide)), ⟨(m.upC 0 1 [1, 32] (by decide)), (m.upC 0 1 [2, 4] (by decide))⟩⟩, ⟨(m.upC 0 1 [2, 8] (by decide)), ⟨(m.upC 0 1 [4, 16] (by decide)), (m.upC 0 1 [4, 32] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 0 1 [8, 32] (by decide)), (m.upC 0 1 [16, 32] (by decide))⟩, ⟨(m.upC 1 1 [0, 5, 9] (by decide)), ⟨(m.upC 1 1 [0, 5, 17] (by decide)), (m.upC 1 1 [0, 5, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)), (m.upC 1 1 [0, 9, 33] (by decide))⟩, ⟨(m.upC 1 1 [0, 17, 33] (by decide)), ⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)), (m.sepC 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 0 [3, 0, 6] (by decide)), (m.upC 2 0 [3, 0, 10] (by decide))⟩, ⟨(m.upC 2 0 [3, 0, 18] (by decide)), ⟨(m.upC 2 0 [3, 0, 34] (by decide)), (m.upC 2 0 [0, 6, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [0, 6, 18] (by decide)), ⟨(m.upC 2 0 [0, 6, 34] (by decide)), (m.upC 2 0 [0, 10, 18] (by decide))⟩⟩, ⟨(m.upC 2 0 [0, 10, 34] (by decide)), ⟨(m.upC 2 0 [0, 18, 34] (by decide)), (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 6, 10] (by decide)), (m.upC 2 1 [0, 6, 18] (by decide))⟩, ⟨(m.upC 2 1 [0, 6, 34] (by decide)), ⟨(m.upC 2 1 [0, 10, 18] (by decide)), (m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 0 [2, 11, 19] (by decide)), (m.upC 3 0 [2, 11, 35] (by decide))⟩, ⟨(m.upC 3 0 [2, 19, 35] (by decide)), ⟨(m.upC 3 0 [11, 19, 35] (by decide)), (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)), (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩, ⟨(m.sepC 4 (by decide)), ⟨(m.upC 4 0 [5, 0, 12] (by decide)), (m.upC 4 0 [6, 0, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 4 0 [0, 12, 20] (by decide)), ⟨(m.upC 4 0 [0, 12, 36] (by decide)), (m.upC 4 1 [5, 0, 12] (by decide))⟩⟩, ⟨(m.upC 4 1 [6, 0, 12] (by decide)), ⟨(m.sepC 5 (by decide)), (m.upC 5 0 [13, 21, 37] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), (m.upC 5 1 [7, 1, 13] (by decide))⟩, ⟨(m.upC 5 1 [7, 1, 21] (by decide)), ⟨(m.upC 5 1 [7, 13, 21] (by decide)), (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 6 (by decide)), ⟨(m.upC 6 0 [2, 14, 22] (by decide)), (m.upC 6 0 [2, 14, 38] (by decide))⟩⟩, ⟨(m.upC 6 0 [2, 22, 38] (by decide)), ⟨(m.upC 6 0 [14, 22, 38] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)), (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))⟩, ⟨(m.upC 6 1 [7, 2, 14] (by decide)), ⟨(m.upC 6 1 [7, 2, 22] (by decide)), (m.upC 6 1 [7, 2, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)), ⟨(m.upC 6 1 [7, 14, 38] (by decide)), (m.upC 6 1 [7, 22, 38] (by decide))⟩⟩, ⟨(m.upC 6 1 [2, 14, 22] (by decide)), ⟨(m.upC 6 1 [14, 22, 38] (by decide)), (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)), (m.upC 7 1 [6, 5, 39] (by decide))⟩, ⟨(m.upC 7 1 [6, 23, 39] (by decide)), ⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)), (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩, ⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)), ⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), (m.sepC 8 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)), (m.upC 8 0 [10, 12, 0] (by decide))⟩, ⟨(m.upC 8 0 [12, 0, 24] (by decide)), ⟨(m.upC 8 0 [12, 0, 40] (by decide)), (m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)), ⟨(m.upC 8 1 [12, 0, 24] (by decide)), (m.sepC 9 (by decide))⟩⟩, ⟨(m.upC 9 0 [11, 13, 25] (by decide)), ⟨(m.upC 9 0 [11, 13, 41] (by decide)), (m.upC 9 0 [11, 25, 41] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 9 0 [13, 25, 41] (by decide)), (m.upC 9 1 [11, 13, 1] (by decide))⟩, ⟨(m.upC 9 1 [11, 13, 25] (by decide)), ⟨(m.upC 9 1 [11, 1, 25] (by decide)), (m.upC 9 1 [13, 1, 25] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 10 (by decide)), (m.upC 10 0 [11, 14, 2] (by decide))⟩, ⟨(m.upC 10 0 [11, 14, 26] (by decide)), ⟨(m.upC 10 0 [11, 14, 42] (by decide)), (m.upC 10 0 [11, 2, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 0 [11, 2, 42] (by decide)), (m.upC 10 0 [11, 26, 42] (by decide))⟩, ⟨(m.upC 10 0 [14, 2, 26] (by decide)), ⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)), (m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)), ⟨(m.upC 10 1 [11, 2, 42] (by decide)), (m.upC 10 1 [11, 26, 42] (by decide))⟩⟩, ⟨(m.upC 10 1 [14, 2, 42] (by decide)), ⟨(m.upC 10 1 [14, 26, 42] (by decide)), (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.sepC 11 (by decide)), (m.upC 11 0 [10, 9, 43] (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), ⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩, ⟨(m.upC 11 1 [10, 9, 27] (by decide)), ⟨(m.upC 11 1 [10, 27, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), (m.pinC 12 0 (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [13, 28] (by decide)), ⟨(m.upC 12 0 [13, 44] (by decide)), (m.upC 12 0 [14, 28] (by decide))⟩⟩, ⟨(m.upC 12 0 [14, 44] (by decide)), ⟨(m.upC 12 0 [8, 28] (by decide)), (m.upC 12 0 [8, 44] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 0 [4, 28] (by decide)), (m.upC 12 0 [4, 44] (by decide))⟩, ⟨(m.upC 12 0 [28, 44] (by decide)), ⟨(m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)), (m.upC 12 1 [13, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [13, 8] (by decide)), ⟨(m.upC 12 1 [13, 28] (by decide)), (m.upC 12 1 [14, 8] (by decide))⟩⟩, ⟨(m.upC 12 1 [14, 28] (by decide)), ⟨(m.upC 12 1 [14, 44] (by decide)), (m.upC 12 1 [8, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [8, 44] (by decide)), (m.upC 12 1 [4, 28] (by decide))⟩, ⟨(m.upC 12 1 [4, 44] (by decide)), ⟨(m.upC 12 1 [28, 44] (by decide)), (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 13 (by decide)), ⟨(m.upC 13 0 [12, 9, 5] (by decide)), (m.upC 13 0 [12, 9, 29] (by decide))⟩⟩, ⟨(m.upC 13 0 [12, 9, 45] (by decide)), ⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), (m.upC 13 1 [12, 9, 5] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 13 1 [12, 9, 29] (by decide)), (m.upC 13 1 [12, 9, 45] (by decide))⟩, ⟨(m.upC 13 1 [12, 5, 29] (by decide)), ⟨(m.upC 13 1 [12, 5, 45] (by decide)), (m.upC 13 1 [12, 29, 45] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)), (m.sepC 14 (by decide))⟩, ⟨(m.upC 14 0 [12, 10, 6] (by decide)), ⟨(m.upC 14 0 [12, 10, 30] (by decide)), (m.upC 14 0 [12, 10, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), (m.upC 14 1 [12, 10, 6] (by decide))⟩, ⟨(m.upC 14 1 [12, 10, 30] (by decide)), ⟨(m.upC 14 1 [12, 10, 46] (by decide)), (m.upC 14 1 [12, 6, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 1 [12, 6, 46] (by decide)), ⟨(m.upC 14 1 [12, 30, 46] (by decide)), (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩, ⟨(m.sepC 15 (by decide)), ⟨(m.upC 15 0 [14, 11, 31] (by decide)), (m.upC 15 0 [13, 11, 31] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 15 1 [14, 7, 31] (by decide)), (m.upC 15 1 [14, 31, 47] (by decide))⟩, ⟨(m.upC 15 1 [13, 7, 31] (by decide)), ⟨(m.upC 15 1 [13, 31, 47] (by decide)), (m.upC 15 1 [11, 7, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 1 [11, 31, 47] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩, ⟨(m.upC 16 0 [17, 0, 48] (by decide)), ⟨(m.upC 16 0 [18, 0, 48] (by decide)), (m.upC 16 0 [20, 0, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 16 0 [24, 0, 48] (by decide)), (m.upC 16 1 [17, 0, 48] (by decide))⟩, ⟨(m.upC 16 1 [18, 0, 48] (by decide)), ⟨(m.upC 16 1 [24, 0, 48] (by decide)), (m.sepC 17 (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [19, 21, 25] (by decide)), ⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.upC 17 0 [19, 25, 49] (by decide))⟩⟩, ⟨(m.upC 17 0 [21, 25, 49] (by decide)), ⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.upC 17 1 [19, 21, 1] (by decide))⟩, ⟨(m.upC 17 1 [19, 21, 49] (by decide)), ⟨(m.upC 17 1 [19, 25, 1] (by decide)), (m.upC 17 1 [19, 25, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)), (m.upC 17 1 [21, 25, 49] (by decide))⟩, ⟨(m.upC 17 1 [21, 1, 49] (by decide)), ⟨(m.upC 17 1 [25, 1, 49] (by decide)), (m.sepC 18 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 0 [19, 22, 26] (by decide)), (m.upC 18 0 [19, 22, 2] (by decide))⟩, ⟨(m.upC 18 0 [19, 22, 50] (by decide)), ⟨(m.upC 18 0 [19, 26, 2] (by decide)), (m.upC 18 0 [19, 26, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [19, 2, 50] (by decide)), ⟨(m.upC 18 0 [22, 26, 2] (by decide)), (m.upC 18 0 [22, 2, 50] (by decide))⟩⟩, ⟨(m.upC 18 0 [26, 2, 50] (by decide)), ⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)), (m.upC 18 1 [19, 22, 2] (by decide))⟩, ⟨(m.upC 18 1 [19, 22, 50] (by decide)), ⟨(m.upC 18 1 [19, 26, 2] (by decide)), (m.upC 18 1 [19, 26, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)), ⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)), (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩⟩, ⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)), ⟨(m.sepC 19 (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))⟩, ⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), ⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 1 [18, 17, 51] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩, ⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), ⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩, ⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), (m.sepC 21 (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 0 [20, 17, 29] (by decide)), (m.upC 21 0 [20, 17, 5] (by decide))⟩, ⟨(m.upC 21 0 [20, 17, 53] (by decide)), ⟨(m.upC 21 0 [17, 29, 5] (by decide)), (m.upC 21 0 [17, 29, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), ⟨(m.upC 21 1 [20, 5, 53] (by decide)), (m.upC 21 1 [17, 5, 53] (by decide))⟩⟩, ⟨(m.upC 21 1 [29, 5, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), ⟨(m.sepC 22 (by decide)), (m.upC 22 0 [20, 18, 30] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)), (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))⟩⟩, ⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), ⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 22 1 [20, 18, 6] (by decide)), (m.upC 22 1 [20, 18, 54] (by decide))⟩, ⟨(m.upC 22 1 [20, 30, 6] (by decide)), ⟨(m.upC 22 1 [20, 6, 54] (by decide)), (m.upC 22 1 [18, 30, 6] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 1 [18, 6, 54] (by decide)), ⟨(m.upC 22 1 [30, 6, 54] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩, ⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), ⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.sepC 23 (by decide)), (m.upC 23 0 [22, 21, 31] (by decide))⟩, ⟨(m.upC 23 0 [22, 19, 31] (by decide)), ⟨(m.upC 23 0 [21, 19, 31] (by decide)), (m.upC 23 1 [22, 31, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [22, 31, 55] (by decide)), (m.upC 23 1 [21, 31, 7] (by decide))⟩, ⟨(m.upC 23 1 [21, 31, 55] (by decide)), ⟨(m.upC 23 1 [19, 31, 7] (by decide)), (m.upC 23 1 [19, 31, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 1 [31, 7, 55] (by decide)), (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))⟩, ⟨(m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)), ⟨(m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 25 (by decide)), ⟨(m.upC 25 0 [24, 17, 9] (by decide)), (m.upC 25 0 [17, 9, 57] (by decide))⟩⟩, ⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), (m.upC 25 1 [24, 29, 9] (by decide))⟩, ⟨(m.upC 25 1 [24, 9, 57] (by decide)), ⟨(m.upC 25 1 [29, 17, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩, ⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), ⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), (m.sepC 26 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 26 0 [24, 10, 58] (by decide)), (m.upC 26 0 [18, 10, 58] (by decide))⟩, ⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)), ⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)), ⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), (m.upC 26 1 [24, 30, 10] (by decide))⟩⟩, ⟨(m.upC 26 1 [18, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), ⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [26, 31, 19] (by decide)), (m.upC 27 0 [26, 31, 11] (by decide))⟩, ⟨(m.upC 27 0 [26, 31, 59] (by decide)), ⟨(m.upC 27 0 [25, 31, 19] (by decide)), (m.upC 27 0 [25, 31, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 0 [31, 19, 59] (by decide))⟩, ⟨(m.upC 27 0 [31, 11, 59] (by decide)), ⟨(m.upC 27 1 [26, 25, 31] (by decide)), (m.upC 27 1 [26, 31, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [26, 31, 11] (by decide)), ⟨(m.upC 27 1 [26, 31, 59] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩⟩, ⟨(m.upC 27 1 [25, 31, 11] (by decide)), ⟨(m.upC 27 1 [31, 19, 11] (by decide)), (m.upC 27 1 [31, 19, 59] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 27 1 [31, 11, 59] (by decide)), (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))⟩, ⟨(m.sepC 28 (by decide)), ⟨(m.upC 28 0 [29, 12, 60] (by decide)), (m.upC 28 0 [30, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 0 [24, 12, 60] (by decide)), (m.upC 28 0 [20, 12, 60] (by decide))⟩, ⟨(m.upC 28 1 [29, 12, 60] (by decide)), ⟨(m.upC 28 1 [30, 12, 60] (by decide)), (m.upC 28 1 [20, 12, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 29 (by decide)), (m.upC 29 0 [31, 25, 21] (by decide))⟩, ⟨(m.upC 29 0 [31, 25, 13] (by decide)), ⟨(m.upC 29 0 [31, 25, 61] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)), ⟨(m.upC 29 1 [31, 25, 21] (by decide)), (m.upC 29 1 [31, 25, 13] (by decide))⟩⟩, ⟨(m.upC 29 1 [31, 25, 61] (by decide)), ⟨(m.upC 29 1 [31, 21, 13] (by decide)), (m.upC 29 1 [31, 21, 61] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 29 1 [31, 13, 61] (by decide)), (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))⟩, ⟨(m.sepC 30 (by decide)), ⟨(m.upC 30 0 [31, 26, 22] (by decide)), (m.upC 30 0 [31, 26, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 0 [31, 26, 62] (by decide)), (m.upC 30 0 [31, 22, 14] (by decide))⟩, ⟨(m.upC 30 0 [31, 22, 62] (by decide)), ⟨(m.upC 30 0 [31, 14, 62] (by decide)), (m.upC 30 1 [31, 26, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 1 [31, 26, 14] (by decide)), (m.upC 30 1 [31, 26, 62] (by decide))⟩, ⟨(m.upC 30 1 [31, 22, 14] (by decide)), ⟨(m.upC 30 1 [31, 22, 62] (by decide)), (m.upC 30 1 [31, 14, 62] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), ⟨(m.upC 31 0 [30, 29] (by decide)), (m.upC 31 0 [30, 27] (by decide))⟩⟩, ⟨(m.upC 31 0 [30, 23] (by decide)), ⟨(m.upC 31 0 [30, 15] (by decide)), (m.upC 31 0 [30, 63] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 0 [29, 27] (by decide)), (m.upC 31 0 [29, 23] (by decide))⟩, ⟨(m.upC 31 0 [29, 15] (by decide)), ⟨(m.upC 31 0 [29, 63] (by decide)), (m.upC 31 0 [27, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [23, 15] (by decide)), ⟨(m.upC 31 0 [23, 63] (by decide)), (m.upC 31 0 [15, 63] (by decide))⟩⟩, ⟨(m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)), ⟨(m.upC 31 1 [30, 29] (by decide)), (m.upC 31 1 [30, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [30, 23] (by decide)), (m.upC 31 1 [30, 15] (by decide))⟩, ⟨(m.upC 31 1 [30, 63] (by decide)), ⟨(m.upC 31 1 [29, 27] (by decide)), (m.upC 31 1 [29, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [29, 15] (by decide)), ⟨(m.upC 31 1 [29, 63] (by decide)), (m.upC 31 1 [27, 23] (by decide))⟩⟩, ⟨(m.upC 31 1 [27, 15] (by decide)), ⟨(m.upC 31 1 [27, 63] (by decide)), (m.upC 31 1 [23, 15] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 31 1 [23, 63] (by decide)), (m.upC 31 1 [15, 63] (by decide))⟩, ⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), ⟨(m.upC 32 0 [33, 48, 0] (by decide)), (m.upC 32 0 [34, 48, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 0 [36, 48, 0] (by decide)), (m.upC 32 0 [40, 48, 0] (by decide))⟩, ⟨(m.upC 32 1 [33, 48, 0] (by decide)), ⟨(m.upC 32 1 [34, 48, 0] (by decide)), (m.upC 32 1 [40, 48, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 33 (by decide)), (m.upC 33 0 [35, 37, 41] (by decide))⟩, ⟨(m.upC 33 0 [35, 37, 49] (by decide)), ⟨(m.upC 33 1 [35, 49, 1] (by decide)), (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 34 (by decide)), ⟨(m.upC 34 0 [35, 38, 42] (by decide)), (m.upC 34 0 [35, 38, 50] (by decide))⟩⟩, ⟨(m.upC 34 0 [35, 38, 2] (by decide)), ⟨(m.upC 34 0 [35, 42, 50] (by decide)), (m.upC 34 0 [35, 42, 2] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 34 0 [35, 50, 2] (by decide)), (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))⟩, ⟨(m.upC 34 1 [35, 38, 42] (by decide)), ⟨(m.upC 34 1 [35, 42, 50] (by decide)), (m.upC 34 1 [38, 42, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 1 [38, 42, 2] (by decide)), ⟨(m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)), (m.sepC 35 (by decide))⟩⟩, ⟨(m.upC 35 0 [34, 33, 3] (by decide)), ⟨(m.upC 35 0 [34, 51, 3] (by decide)), (m.upC 35 0 [33, 39, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 35 0 [33, 43, 3] (by decide)), (m.upC 35 0 [33, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), ⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩, ⟨(m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), ⟨(m.sepC 37 (by decide)), (m.upC 37 0 [36, 33, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [39, 33, 53] (by decide)), (m.upC 37 0 [39, 33, 5] (by decide))⟩, ⟨(m.upC 37 0 [39, 45, 5] (by decide)), ⟨(m.upC 37 0 [33, 53, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 38 (by decide)), ⟨(m.upC 38 0 [36, 34, 54] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))⟩⟩, ⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), (m.upC 38 1 [34, 46, 54] (by decide))⟩, ⟨(m.upC 38 1 [34, 46, 6] (by decide)), ⟨(m.upC 38 1 [34, 54, 6] (by decide)), (m.upC 38 1 [46, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))⟩⟩, ⟨(m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)), ⟨(m.sepC 39 (by decide)), (m.upC 39 0 [38, 37, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [38, 47, 55] (by decide)), (m.upC 39 1 [38, 47, 7] (by decide))⟩, ⟨(m.upC 39 1 [38, 55, 7] (by decide)), ⟨(m.upC 39 1 [35, 47, 55] (by decide)), (m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)), ⟨(m.upC 39 1 [47, 55, 7] (by decide)), (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))⟩⟩, ⟨(m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)), ⟨(m.upC 41 0 [45, 57, 9] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)), (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩, ⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)), ⟨(m.sepC 42 (by decide)), (m.upC 42 0 [34, 58, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), (m.upC 42 1 [43, 46, 34] (by decide))⟩, ⟨(m.upC 42 1 [43, 46, 58] (by decide)), ⟨(m.upC 42 1 [43, 34, 58] (by decide)), (m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))⟩, ⟨(m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)), ⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)), (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)), ⟨(m.sepC 43 (by decide)), (m.upC 43 0 [42, 35, 11] (by decide))⟩⟩, ⟨(m.upC 43 0 [42, 59, 11] (by decide)), ⟨(m.upC 43 0 [41, 35, 59] (by decide)), (m.upC 43 0 [41, 35, 11] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)), (m.upC 43 0 [35, 59, 11] (by decide))⟩, ⟨(m.upC 43 1 [42, 47, 35] (by decide)), ⟨(m.upC 43 1 [42, 47, 59] (by decide)), (m.upC 43 1 [42, 47, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [42, 35, 11] (by decide)), (m.upC 43 1 [47, 35, 11] (by decide))⟩, ⟨(m.sepC 44 (by decide)), ⟨(m.upC 44 0 [45, 60, 12] (by decide)), (m.upC 44 0 [46, 60, 12] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 44 0 [40, 60, 12] (by decide)), (m.upC 44 0 [36, 60, 12] (by decide))⟩, ⟨(m.upC 44 1 [45, 60, 12] (by decide)), ⟨(m.upC 44 1 [46, 60, 12] (by decide)), (m.upC 44 1 [40, 60, 12] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 45 (by decide)), ⟨(m.upC 45 0 [41, 37, 61] (by decide)), (m.upC 45 0 [41, 37, 13] (by decide))⟩⟩, ⟨(m.upC 45 0 [37, 61, 13] (by decide)), ⟨(m.upC 45 1 [47, 61, 13] (by decide)), (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), (m.sepC 46 (by decide))⟩, ⟨(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)), ⟨(m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)), (m.upC 46 1 [47, 42, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)), (m.upC 46 1 [47, 42, 14] (by decide))⟩, ⟨(m.upC 46 1 [47, 38, 62] (by decide)), ⟨(m.upC 46 1 [47, 38, 14] (by decide)), (m.upC 46 1 [47, 62, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 46 1 [42, 38, 62] (by decide)), (m.upC 46 1 [42, 38, 14] (by decide))⟩, ⟨(m.upC 46 1 [42, 62, 14] (by decide)), ⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)), (m.upC 47 1 [46, 45, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 47 1 [46, 45, 39] (by decide)), ⟨(m.upC 47 1 [45, 43, 39] (by decide)), (m.upC 47 1 [43, 39, 63] (by decide))⟩⟩, ⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)), ⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩, ⟨(m.pinC 48 0 (by decide)), ⟨(m.pinC 48 1 (by decide)), (m.upC 48 0 [49, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [49, 52] (by decide)), ⟨(m.upC 48 0 [49, 56] (by decide)), (m.upC 48 0 [49, 32] (by decide))⟩⟩, ⟨(m.upC 48 0 [50, 52] (by decide)), ⟨(m.upC 48 0 [50, 56] (by decide)), (m.upC 48 0 [50, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 0 [50, 16] (by decide)), (m.upC 48 0 [52, 56] (by decide))⟩, ⟨(m.upC 48 0 [56, 32] (by decide)), ⟨(m.upC 48 0 [56, 16] (by decide)), (m.upC 48 0 [32, 16] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.upC 48 1 [49, 50] (by decide)), (m.upC 48 1 [49, 52] (by decide))⟩⟩, ⟨(m.upC 48 1 [49, 56] (by decide)), ⟨(m.upC 48 1 [50, 52] (by decide)), (m.upC 48 1 [50, 56] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 48 1 [52, 56] (by decide)), (m.upC 48 1 [52, 32] (by decide))⟩, ⟨(m.upC 48 1 [52, 16] (by decide)), ⟨(m.upC 48 1 [56, 32] (by decide)), (m.upC 48 1 [56, 16] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), (m.sepC 49 (by decide))⟩, ⟨(m.upC 49 0 [48, 51, 17] (by decide)), ⟨(m.upC 49 0 [48, 53, 57] (by decide)), (m.upC 49 0 [48, 53, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 0 [48, 57, 17] (by decide)), (m.upC 49 0 [48, 33, 17] (by decide))⟩, ⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)), ⟨(m.upC 49 1 [48, 51, 53] (by decide)), (m.upC 49 1 [48, 51, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 51, 33] (by decide)), ⟨(m.upC 49 1 [48, 51, 17] (by decide)), (m.upC 49 1 [48, 53, 57] (by decide))⟩⟩, ⟨(m.upC 49 1 [48, 53, 33] (by decide)), ⟨(m.upC 49 1 [48, 53, 17] (by decide)), (m.upC 49 1 [48, 57, 17] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 50 (by decide)), (m.upC 50 0 [51, 48, 58] (by decide))⟩, ⟨(m.upC 50 0 [51, 48, 18] (by decide)), ⟨(m.upC 50 0 [48, 54, 58] (by decide)), (m.upC 50 0 [48, 58, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [48, 58, 18] (by decide)), ⟨(m.upC 50 0 [48, 34, 18] (by decide)), (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))⟩⟩, ⟨(m.upC 50 1 [51, 48, 54] (by decide)), ⟨(m.upC 50 1 [51, 48, 58] (by decide)), (m.upC 50 1 [51, 48, 34] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 1 [51, 48, 18] (by decide)), (m.upC 50 1 [48, 54, 58] (by decide))⟩, ⟨(m.upC 50 1 [48, 54, 34] (by decide)), ⟨(m.upC 50 1 [48, 54, 18] (by decide)), (m.upC 50 1 [48, 58, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [48, 58, 18] (by decide)), ⟨(m.upC 50 1 [48, 34, 18] (by decide)), (m.sepC 51 (by decide))⟩⟩, ⟨(m.upC 51 0 [50, 59, 35] (by decide)), ⟨(m.upC 51 0 [50, 59, 19] (by decide)), (m.upC 51 0 [50, 35, 19] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)), (m.upC 51 0 [49, 59, 19] (by decide))⟩, ⟨(m.upC 51 0 [49, 35, 19] (by decide)), ⟨(m.upC 51 0 [59, 35, 19] (by decide)), (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [50, 55, 59] (by decide)), (m.upC 51 1 [50, 55, 35] (by decide))⟩, ⟨(m.upC 51 1 [50, 55, 19] (by decide)), ⟨(m.upC 51 1 [50, 35, 19] (by decide)), (m.upC 51 1 [49, 55, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)), (m.upC 51 1 [49, 55, 19] (by decide))⟩, ⟨(m.upC 51 1 [49, 59, 19] (by decide)), ⟨(m.upC 51 1 [49, 35, 19] (by decide)), (m.upC 51 1 [55, 59, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)), ⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)), (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩⟩, ⟨(m.sepC 52 (by decide)), ⟨(m.upC 52 0 [53, 48, 60] (by decide)), (m.upC 52 0 [54, 48, 60] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 52 0 [48, 60, 36] (by decide)), (m.upC 52 0 [48, 60, 20] (by decide))⟩, ⟨(m.upC 52 1 [53, 48, 60] (by decide)), ⟨(m.upC 52 1 [54, 48, 60] (by decide)), (m.upC 52 1 [48, 60, 36] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 53 (by decide)), ⟨(m.upC 53 0 [49, 61, 37] (by decide)), (m.upC 53 0 [49, 37, 21] (by decide))⟩⟩, ⟨(m.upC 53 0 [61, 37, 21] (by decide)), ⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)), (m.upC 53 1 [55, 61, 21] (by decide))⟩, ⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)), ⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)), (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 54 (by decide)), ⟨(m.upC 54 0 [50, 62, 38] (by decide)), (m.upC 54 0 [50, 62, 22] (by decide))⟩⟩, ⟨(m.upC 54 0 [50, 38, 22] (by decide)), ⟨(m.upC 54 0 [62, 38, 22] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)), (m.upC 54 1 [55, 50, 62] (by decide))⟩, ⟨(m.upC 54 1 [55, 50, 38] (by decide)), ⟨(m.upC 54 1 [55, 50, 22] (by decide)), (m.upC 54 1 [55, 62, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)), (m.upC 54 1 [55, 38, 22] (by decide))⟩, ⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)), ⟨(m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)), (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), (m.upC 55 1 [54, 53, 51] (by decide))⟩, ⟨(m.upC 55 1 [54, 51, 63] (by decide)), ⟨(m.upC 55 1 [54, 51, 39] (by decide)), (m.upC 55 1 [53, 51, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [53, 63, 39] (by decide)), ⟨(m.upC 55 1 [51, 63, 39] (by decide)), (m.upC 55 1 [51, 39, 23] (by decide))⟩⟩, ⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), ⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)), (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩, ⟨(m.sepC 56 (by decide)), ⟨(m.upC 56 0 [57, 60, 48] (by decide)), (m.upC 56 0 [58, 60, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 0 [60, 48, 40] (by decide)), (m.upC 56 0 [60, 48, 24] (by decide))⟩, ⟨(m.upC 56 1 [58, 60, 48] (by decide)), ⟨(m.upC 56 1 [60, 48, 40] (by decide)), (m.sepC 57 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 0 [59, 61, 49] (by decide)), (m.upC 57 0 [59, 61, 41] (by decide))⟩, ⟨(m.upC 57 0 [59, 61, 25] (by decide)), ⟨(m.upC 57 0 [59, 49, 41] (by decide)), (m.upC 57 0 [59, 49, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 0 [59, 41, 25] (by decide)), ⟨(m.upC 57 0 [61, 49, 25] (by decide)), (m.upC 57 0 [49, 41, 25] (by decide))⟩⟩, ⟨(m.upC 57 1 [59, 61, 49] (by decide)), ⟨(m.upC 57 1 [59, 61, 25] (by decide)), (m.upC 57 1 [61, 49, 25] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)), (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))⟩, ⟨(m.sepC 58 (by decide)), ⟨(m.upC 58 0 [59, 62, 50] (by decide)), (m.upC 58 0 [59, 62, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 0 [59, 62, 26] (by decide)), (m.upC 58 0 [59, 50, 42] (by decide))⟩, ⟨(m.upC 58 0 [59, 50, 26] (by decide)), ⟨(m.upC 58 0 [59, 42, 26] (by decide)), (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 58 1 [59, 62, 50] (by decide)), (m.upC 58 1 [59, 62, 42] (by decide))⟩, ⟨(m.upC 58 1 [59, 62, 26] (by decide)), ⟨(m.upC 58 1 [59, 50, 42] (by decide)), (m.upC 58 1 [59, 50, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 1 [59, 42, 26] (by decide)), ⟨(m.upC 58 1 [62, 50, 42] (by decide)), (m.upC 58 1 [62, 42, 26] (by decide))⟩⟩, ⟨(m.upC 58 1 [50, 42, 26] (by decide)), ⟨(m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)), (m.sepC 59 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 59 0 [58, 63, 43] (by decide)), (m.upC 59 0 [57, 51, 43] (by decide))⟩, ⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)), ⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)), ⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)), (m.upC 59 1 [58, 51, 43] (by decide))⟩⟩, ⟨(m.upC 59 1 [57, 51, 43] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩, ⟨(m.pinC 60 0 (by decide)), ⟨(m.pinC 60 1 (by decide)), (m.upC 60 0 [61, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [61, 56] (by decide)), ⟨(m.upC 60 0 [62, 44] (by decide)), (m.upC 60 0 [62, 28] (by decide))⟩⟩, ⟨(m.upC 60 0 [56, 52] (by decide)), ⟨(m.upC 60 0 [56, 44] (by decide)), (m.upC 60 0 [56, 28] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 60 0 [52, 44] (by decide)), (m.upC 60 0 [52, 28] (by decide))⟩, ⟨(m.upC 60 0 [44, 28] (by decide)), ⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), (m.upC 60 1 [61, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [61, 56] (by decide)), (m.upC 60 1 [61, 52] (by decide))⟩, ⟨(m.upC 60 1 [61, 28] (by decide)), ⟨(m.upC 60 1 [62, 56] (by decide)), (m.upC 60 1 [62, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [56, 44] (by decide)), (m.upC 60 1 [56, 28] (by decide))⟩, ⟨(m.upC 60 1 [52, 44] (by decide)), ⟨(m.upC 60 1 [52, 28] (by decide)), (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 61 (by decide)), ⟨(m.upC 61 0 [60, 63, 45] (by decide)), (m.upC 61 0 [60, 57, 53] (by decide))⟩⟩, ⟨(m.upC 61 0 [60, 53, 45] (by decide)), ⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), (m.upC 61 1 [60, 57, 53] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 61 1 [60, 57, 45] (by decide)), (m.upC 61 1 [60, 57, 29] (by decide))⟩, ⟨(m.upC 61 1 [60, 53, 45] (by decide)), ⟨(m.upC 61 1 [60, 53, 29] (by decide)), (m.upC 61 1 [60, 45, 29] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), (m.sepC 62 (by decide))⟩, ⟨(m.upC 62 0 [63, 60, 58] (by decide)), ⟨(m.upC 62 0 [63, 60, 54] (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 62 1 [60, 58, 54] (by decide)), (m.upC 62 1 [60, 54, 46] (by decide))⟩, ⟨(m.upC 62 1 [60, 54, 30] (by decide)), ⟨(m.upC 62 1 [60, 46, 30] (by decide)), (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 63 (by decide)), ⟨(m.upC 63 0 [62, 59, 31] (by decide)), (m.upC 63 0 [61, 59, 31] (by decide))⟩⟩, ⟨(m.upC 63 1 [62, 55, 31] (by decide)), ⟨(m.upC 63 1 [62, 47, 31] (by decide)), (m.upC 63 1 [61, 55, 31] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 63 1 [61, 47, 31] (by decide)), (m.upC 63 1 [59, 47, 31] (by decide))⟩, ⟨(m.upC 63 1 [55, 47, 31] (by decide)), ⟨(m.bitC 0 0 0 (by decide)), (m.conC 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 0 1 (by decide)), (m.conC 1 (by decide))⟩, ⟨(m.bitC 0 0 2 (by decide)), ⟨(m.conC 2 (by decide)), (m.bitC 0 0 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.conC 3 (by decide)), (m.bitC 0 0 4 (by decide))⟩, ⟨(m.conC 4 (by decide)), ⟨(m.bitC 2 0 0 (by decide)), (m.bitC 3 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 5 0 0 (by decide)), ⟨(m.bitC 5 0 1 (by decide)), (m.bitC 6 0 0 (by decide))⟩⟩, ⟨(m.bitC 10 0 0 (by decide)), ⟨(m.bitC 10 0 1 (by decide)), (m.bitC 11 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 11 0 1 (by decide)), (m.bitC 11 0 3 (by decide))⟩, ⟨(m.bitC 11 0 4 (by decide)), ⟨(m.bitC 12 0 0 (by decide)), (m.bitC 12 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 0 2 (by decide)), ⟨(m.bitC 12 0 4 (by decide)), (m.bitC 13 0 0 (by decide))⟩⟩, ⟨(m.bitC 13 0 1 (by decide)), ⟨(m.bitC 13 0 2 (by decide)), (m.bitC 14 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 14 0 1 (by decide)), (m.bitC 17 0 0 (by decide))⟩, ⟨(m.bitC 17 0 1 (by decide)), ⟨(m.bitC 17 0 4 (by decide)), (m.bitC 18 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 18 0 1 (by decide)), ⟨(m.bitC 19 0 0 (by decide)), (m.bitC 19 0 1 (by decide))⟩⟩, ⟨(m.bitC 19 0 2 (by decide)), ⟨(m.bitC 19 0 3 (by decide)), (m.bitC 19 0 4 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 20 0 0 (by decide)), (m.bitC 20 0 2 (by decide))⟩, ⟨(m.bitC 20 0 3 (by decide)), ⟨(m.bitC 21 0 0 (by decide)), (m.bitC 21 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 21 0 4 (by decide)), (m.bitC 22 0 0 (by decide))⟩, ⟨(m.bitC 22 0 1 (by decide)), ⟨(m.bitC 22 0 2 (by decide)), (m.bitC 24 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 24 0 3 (by decide)), (m.bitC 25 0 0 (by decide))⟩, ⟨(m.bitC 25 0 1 (by decide)), ⟨(m.bitC 25 0 4 (by decide)), (m.bitC 26 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 26 0 1 (by decide)), ⟨(m.bitC 26 0 2 (by decide)), (m.bitC 31 0 0 (by decide))⟩⟩, ⟨(m.bitC 31 0 2 (by decide)), ⟨(m.bitC 34 0 0 (by decide)), (m.bitC 34 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 35 0 0 (by decide)), (m.bitC 35 0 1 (by decide))⟩, ⟨(m.bitC 35 0 2 (by decide)), ⟨(m.bitC 35 0 3 (by decide)), (m.bitC 35 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 37 0 0 (by decide)), (m.bitC 37 0 1 (by decide))⟩, ⟨(m.bitC 37 0 4 (by decide)), ⟨(m.bitC 38 0 0 (by decide)), (m.bitC 38 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 40 0 0 (by decide)), (m.bitC 40 0 2 (by decide))⟩, ⟨(m.bitC 40 0 3 (by decide)), ⟨(m.bitC 41 0 0 (by decide)), (m.bitC 41 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 41 0 2 (by decide)), ⟨(m.bitC 41 0 4 (by decide)), (m.bitC 42 0 0 (by decide))⟩⟩, ⟨(m.bitC 46 0 0 (by decide)), ⟨(m.bitC 48 0 0 (by decide)), (m.bitC 48 0 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 48 0 2 (by decide)), (m.bitC 48 0 3 (by decide))⟩, ⟨(m.bitC 48 0 4 (by decide)), ⟨(m.bitC 49 0 0 (by decide)), (m.bitC 49 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 49 0 2 (by decide)), (m.bitC 50 0 0 (by decide))⟩, ⟨(m.bitC 50 0 1 (by decide)), ⟨(m.bitC 51 0 0 (by decide)), (m.bitC 51 0 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 53 0 0 (by decide)), (m.bitC 53 0 1 (by decide))⟩, ⟨(m.bitC 54 0 0 (by decide)), ⟨(m.bitC 58 0 0 (by decide)), (m.bitC 58 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 59 0 0 (by decide)), ⟨(m.bitC 59 0 1 (by decide)), (m.bitC 59 0 3 (by decide))⟩⟩, ⟨(m.bitC 59 0 4 (by decide)), ⟨(m.bitC 60 0 0 (by decide)), (m.bitC 60 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 60 0 2 (by decide)), (m.bitC 60 0 3 (by decide))⟩, ⟨(m.bitC 60 0 4 (by decide)), ⟨(m.bitC 61 0 0 (by decide)), (m.bitC 61 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 61 0 2 (by decide)), ⟨(m.bitC 62 0 1 (by decide)), (m.conC 6 (by decide))⟩⟩, ⟨(m.conC 7 (by decide)), ⟨(m.conC 8 (by decide)), (m.conC 9 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.conC 10 (by decide)), (m.bitC 1 1 0 (by decide))⟩, ⟨(m.bitC 1 1 1 (by decide)), ⟨(m.bitC 5 1 1 (by decide)), (m.bitC 6 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 6 1 1 (by decide)), ⟨(m.bitC 7 1 0 (by decide)), (m.bitC 7 1 1 (by decide))⟩⟩, ⟨(m.bitC 7 1 2 (by decide)), ⟨(m.bitC 7 1 3 (by decide)), (m.bitC 7 1 4 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 10 1 0 (by decide)), (m.bitC 11 1 0 (by decide))⟩, ⟨(m.bitC 11 1 1 (by decide)), ⟨(m.bitC 11 1 2 (by decide)), (m.bitC 11 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 1 4 (by decide)), (m.bitC 12 1 0 (by decide))⟩, ⟨(m.bitC 12 1 1 (by decide)), ⟨(m.bitC 12 1 2 (by decide)), (m.bitC 12 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 12 1 4 (by decide)), (m.bitC 13 1 0 (by decide))⟩, ⟨(m.bitC 13 1 1 (by decide)), ⟨(m.bitC 14 1 0 (by decide)), (m.bitC 14 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 14 1 2 (by decide)), ⟨(m.bitC 14 1 3 (by decide)), (m.bitC 18 1 0 (by decide))⟩⟩, ⟨(m.bitC 18 1 1 (by decide)), ⟨(m.bitC 18 1 4 (by decide)), (m.bitC 19 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 19 1 1 (by decide)), (m.bitC 19 1 2 (by decide))⟩, ⟨(m.bitC 19 1 3 (by decide)), ⟨(m.bitC 19 1 4 (by decide)), (m.bitC 20 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 1 2 (by decide)), ⟨(m.bitC 20 1 3 (by decide)), (m.bitC 21 1 0 (by decide))⟩⟩, ⟨(m.bitC 21 1 1 (by decide)), ⟨(m.bitC 21 1 3 (by decide)), (m.bitC 22 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 22 1 1 (by decide)), (m.bitC 24 1 0 (by decide))⟩, ⟨(m.bitC 24 1 1 (by decide)), ⟨(m.bitC 24 1 2 (by decide)), (m.bitC 24 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 25 1 0 (by decide)), ⟨(m.bitC 25 1 1 (by decide)), (m.bitC 26 1 0 (by decide))⟩⟩, ⟨(m.bitC 26 1 1 (by decide)), ⟨(m.bitC 26 1 3 (by decide)), (m.bitC 26 1 4 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 27 1 2 (by decide)), (m.bitC 29 1 0 (by decide))⟩, ⟨(m.bitC 29 1 1 (by decide)), ⟨(m.bitC 30 1 0 (by decide)), (m.bitC 31 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 31 1 1 (by decide)), (m.bitC 31 1 2 (by decide))⟩, ⟨(m.bitC 31 1 3 (by decide)), ⟨(m.bitC 31 1 4 (by decide)), (m.bitC 33 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 33 1 1 (by decide)), (m.bitC 34 1 0 (by decide))⟩, ⟨(m.bitC 34 1 1 (by decide)), ⟨(m.bitC 34 1 2 (by decide)), (m.bitC 34 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 34 1 4 (by decide)), ⟨(m.bitC 35 1 0 (by decide)), (m.bitC 35 1 1 (by decide))⟩⟩, ⟨(m.bitC 35 1 2 (by decide)), ⟨(m.bitC 35 1 4 (by decide)), (m.bitC 36 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 36 1 1 (by decide)), (m.bitC 36 1 2 (by decide))⟩, ⟨(m.bitC 38 1 0 (by decide)), ⟨(m.bitC 38 1 1 (by decide)), (m.bitC 38 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 1 0 (by decide)), ⟨(m.bitC 40 1 1 (by decide)), (m.bitC 40 1 2 (by decide))⟩⟩, ⟨(m.bitC 40 1 3 (by decide)), ⟨(m.bitC 42 1 0 (by decide)), (m.bitC 42 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 42 1 2 (by decide)), (m.bitC 42 1 4 (by decide))⟩, ⟨(m.bitC 45 1 0 (by decide)), ⟨(m.bitC 45 1 1 (by decide)), (m.bitC 46 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 47 1 0 (by decide)), ⟨(m.bitC 47 1 1 (by decide)), (m.bitC 47 1 2 (by decide))⟩⟩, ⟨(m.bitC 47 1 3 (by decide)), ⟨(m.bitC 47 1 4 (by decide)), (m.bitC 48 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 48 1 1 (by decide)), (m.bitC 48 1 2 (by decide))⟩, ⟨(m.bitC 48 1 3 (by decide)), ⟨(m.bitC 51 1 0 (by decide)), (m.bitC 51 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 53 1 0 (by decide)), (m.bitC 53 1 1 (by decide))⟩, ⟨(m.bitC 54 1 0 (by decide)), ⟨(m.bitC 54 1 1 (by decide)), (m.bitC 55 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 55 1 1 (by decide)), (m.bitC 55 1 2 (by decide))⟩, ⟨(m.bitC 55 1 3 (by decide)), ⟨(m.bitC 55 1 4 (by decide)), (m.bitC 57 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 57 1 1 (by decide)), ⟨(m.bitC 58 1 0 (by decide)), (m.bitC 58 1 1 (by decide))⟩⟩, ⟨(m.bitC 59 1 0 (by decide)), ⟨(m.bitC 59 1 1 (by decide)), (m.bitC 59 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 59 1 3 (by decide)), (m.bitC 59 1 4 (by decide))⟩, ⟨(m.bitC 60 1 0 (by decide)), ⟨(m.bitC 60 1 1 (by decide)), (m.bitC 60 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 1 3 (by decide)), (m.bitC 60 1 4 (by decide))⟩, ⟨(m.bitC 61 1 0 (by decide)), ⟨(m.bitC 61 1 1 (by decide)), (m.bitC 61 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 62 1 0 (by decide)), (m.bitC 62 1 1 (by decide))⟩, ⟨(m.pairC 4 0 7 0 (by decide)), ⟨(m.pairC 4 1 7 0 (by decide)), (m.pairC 4 0 8 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 8 0 (by decide)), ⟨(m.pairC 4 0 11 0 (by decide)), (m.pairC 4 1 11 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 16 0 (by decide)), ⟨(m.pairC 4 0 16 1 (by decide)), (m.pairC 4 1 16 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 1 16 1 (by decide)), (m.pairC 4 0 19 0 (by decide))⟩, ⟨(m.pairC 4 1 19 0 (by decide)), ⟨(m.pairC 4 0 21 0 (by decide)), (m.pairC 4 1 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 22 0 (by decide)), (m.pairC 4 0 25 0 (by decide))⟩, ⟨(m.pairC 4 0 28 1 (by decide)), ⟨(m.pairC 4 1 28 0 (by decide)), (m.pairC 4 1 28 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 32 0 (by decide)), (m.pairC 4 0 32 1 (by decide))⟩, ⟨(m.pairC 4 1 32 0 (by decide)), ⟨(m.pairC 4 1 32 1 (by decide)), (m.pairC 4 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 35 0 (by decide)), ⟨(m.pairC 4 0 38 0 (by decide)), (m.pairC 4 1 38 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 44 1 (by decide)), ⟨(m.pairC 4 1 44 0 (by decide)), (m.pairC 4 0 47 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 1 47 0 (by decide)), (m.pairC 4 0 52 0 (by decide))⟩, ⟨(m.pairC 4 0 52 1 (by decide)), ⟨(m.pairC 4 1 52 0 (by decide)), (m.pairC 4 1 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 55 0 (by decide)), ⟨(m.pairC 4 1 55 0 (by decide)), (m.pairC 4 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 56 1 (by decide)), ⟨(m.pairC 4 1 56 0 (by decide)), (m.pairC 4 1 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 8 0 (by decide)), (m.pairC 7 0 8 1 (by decide))⟩, ⟨(m.pairC 7 0 11 0 (by decide)), ⟨(m.pairC 7 0 16 0 (by decide)), (m.pairC 7 0 16 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 19 0 (by decide)), ⟨(m.pairC 7 0 21 0 (by decide)), (m.pairC 7 0 22 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 25 0 (by decide)), ⟨(m.pairC 7 0 26 0 (by decide)), (m.pairC 7 0 28 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 7 0 28 1 (by decide)), (m.pairC 7 0 32 0 (by decide))⟩, ⟨(m.pairC 7 0 32 1 (by decide)), ⟨(m.pairC 7 0 35 0 (by decide)), (m.pairC 7 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 44 0 (by decide)), (m.pairC 7 0 44 1 (by decide))⟩, ⟨(m.pairC 7 0 47 0 (by decide)), ⟨(m.pairC 7 0 52 0 (by decide)), (m.pairC 7 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 55 0 (by decide)), (m.pairC 7 0 56 0 (by decide))⟩, ⟨(m.pairC 7 0 56 1 (by decide)), ⟨(m.pairC 8 0 11 0 (by decide)), (m.pairC 8 1 11 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 16 0 (by decide)), ⟨(m.pairC 8 0 16 1 (by decide)), (m.pairC 8 1 16 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 16 1 (by decide)), ⟨(m.pairC 8 0 19 0 (by decide)), (m.pairC 8 1 19 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 0 21 0 (by decide)), (m.pairC 8 0 25 0 (by decide))⟩, ⟨(m.pairC 8 1 25 0 (by decide)), ⟨(m.pairC 8 0 28 0 (by decide)), (m.pairC 8 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 28 0 (by decide)), ⟨(m.pairC 8 1 28 1 (by decide)), (m.pairC 8 0 32 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 32 0 (by decide)), ⟨(m.pairC 8 1 32 1 (by decide)), (m.pairC 8 0 35 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 35 0 (by decide)), (m.pairC 8 0 38 0 (by decide))⟩, ⟨(m.pairC 8 1 38 0 (by decide)), ⟨(m.pairC 8 0 44 0 (by decide)), (m.pairC 8 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 44 0 (by decide)), ⟨(m.pairC 8 0 47 0 (by decide)), (m.pairC 8 1 47 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 52 0 (by decide)), ⟨(m.pairC 8 0 52 1 (by decide)), (m.pairC 8 1 52 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 8 1 52 1 (by decide)), (m.pairC 8 0 55 0 (by decide))⟩, ⟨(m.pairC 8 1 55 0 (by decide)), ⟨(m.pairC 8 0 56 0 (by decide)), (m.pairC 8 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 56 0 (by decide)), (m.pairC 8 1 56 1 (by decide))⟩, ⟨(m.pairC 11 0 16 0 (by decide)), ⟨(m.pairC 11 0 16 1 (by decide)), (m.pairC 11 0 19 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 21 0 (by decide)), (m.pairC 11 0 22 0 (by decide))⟩, ⟨(m.pairC 11 0 25 0 (by decide)), ⟨(m.pairC 11 0 26 0 (by decide)), (m.pairC 11 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 28 1 (by decide)), ⟨(m.pairC 11 0 32 0 (by decide)), (m.pairC 11 0 32 1 (by decide))⟩⟩, ⟨(m.pairC 11 0 35 0 (by decide)), ⟨(m.pairC 11 0 38 0 (by decide)), (m.pairC 11 0 44 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 11 0 44 1 (by decide)), (m.pairC 11 0 47 0 (by decide))⟩, ⟨(m.pairC 11 0 52 0 (by decide)), ⟨(m.pairC 11 0 52 1 (by decide)), (m.pairC 11 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 56 0 (by decide)), ⟨(m.pairC 11 0 56 1 (by decide)), (m.pairC 16 0 19 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 19 0 (by decide)), ⟨(m.pairC 16 0 21 0 (by decide)), (m.pairC 16 1 21 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 22 0 (by decide)), (m.pairC 16 1 22 0 (by decide))⟩, ⟨(m.pairC 16 0 25 0 (by decide)), ⟨(m.pairC 16 1 25 0 (by decide)), (m.pairC 16 0 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 26 0 (by decide)), ⟨(m.pairC 16 0 28 0 (by decide)), (m.pairC 16 0 28 1 (by decide))⟩⟩, ⟨(m.pairC 16 1 28 0 (by decide)), ⟨(m.pairC 16 1 28 1 (by decide)), (m.pairC 16 1 32 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 16 0 35 0 (by decide)), (m.pairC 16 1 35 0 (by decide))⟩, ⟨(m.pairC 16 0 38 0 (by decide)), ⟨(m.pairC 16 1 38 0 (by decide)), (m.pairC 16 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 44 1 (by decide)), (m.pairC 16 1 44 0 (by decide))⟩, ⟨(m.pairC 16 1 44 1 (by decide)), ⟨(m.pairC 16 0 47 0 (by decide)), (m.pairC 16 1 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 52 0 (by decide)), (m.pairC 16 0 52 1 (by decide))⟩, ⟨(m.pairC 16 1 52 0 (by decide)), ⟨(m.pairC 16 0 55 0 (by decide)), (m.pairC 16 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 56 0 (by decide)), ⟨(m.pairC 16 0 56 1 (by decide)), (m.pairC 16 1 56 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 56 1 (by decide)), ⟨(m.pairC 19 0 21 0 (by decide)), (m.pairC 19 0 22 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 19 0 25 0 (by decide)), (m.pairC 19 0 26 0 (by decide))⟩, ⟨(m.pairC 19 0 28 0 (by decide)), ⟨(m.pairC 19 0 28 1 (by decide)), (m.pairC 19 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 32 1 (by decide)), (m.pairC 19 0 35 0 (by decide))⟩, ⟨(m.pairC 19 0 38 0 (by decide)), ⟨(m.pairC 19 0 44 0 (by decide)), (m.pairC 19 0 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 47 0 (by decide)), (m.pairC 19 0 52 0 (by decide))⟩, ⟨(m.pairC 19 0 52 1 (by decide)), ⟨(m.pairC 19 0 55 0 (by decide)), (m.pairC 19 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 56 1 (by decide)), ⟨(m.pairC 21 0 22 0 (by decide)), (m.pairC 21 0 26 0 (by decide))⟩⟩, ⟨(m.pairC 21 0 28 0 (by decide)), ⟨(m.pairC 21 0 28 1 (by decide)), (m.pairC 21 0 32 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 21 0 32 1 (by decide)), (m.pairC 21 0 35 0 (by decide))⟩, ⟨(m.pairC 21 0 38 0 (by decide)), ⟨(m.pairC 21 0 44 0 (by decide)), (m.pairC 21 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 47 0 (by decide)), (m.pairC 21 0 52 0 (by decide))⟩, ⟨(m.pairC 21 0 55 0 (by decide)), ⟨(m.pairC 21 0 56 0 (by decide)), (m.pairC 21 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 22 0 25 0 (by decide)), (m.pairC 22 0 26 0 (by decide))⟩, ⟨(m.pairC 22 0 28 0 (by decide)), ⟨(m.pairC 22 0 28 1 (by decide)), (m.pairC 22 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 38 0 (by decide)), ⟨(m.pairC 22 0 44 0 (by decide)), (m.pairC 22 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 22 0 52 0 (by decide)), ⟨(m.pairC 22 0 55 0 (by decide)), (m.pairC 22 0 56 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 22 0 56 1 (by decide)), (m.pairC 25 0 26 0 (by decide))⟩, ⟨(m.pairC 25 0 28 0 (by decide)), ⟨(m.pairC 25 0 28 1 (by decide)), (m.pairC 25 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 35 0 (by decide)), ⟨(m.pairC 25 0 38 0 (by decide)), (m.pairC 25 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 25 0 44 1 (by decide)), ⟨(m.pairC 25 0 47 0 (by decide)), (m.pairC 25 0 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 52 1 (by decide)), (m.pairC 25 0 55 0 (by decide))⟩, ⟨(m.pairC 25 0 56 0 (by decide)), ⟨(m.pairC 25 0 56 1 (by decide)), (m.pairC 26 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 32 0 (by decide)), ⟨(m.pairC 26 0 32 1 (by decide)), (m.pairC 26 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 38 0 (by decide)), ⟨(m.pairC 26 0 44 0 (by decide)), (m.pairC 26 0 44 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 26 0 47 0 (by decide)), (m.pairC 26 0 55 0 (by decide))⟩, ⟨(m.pairC 26 0 56 0 (by decide)), ⟨(m.pairC 26 0 56 1 (by decide)), (m.pairC 28 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 32 1 (by decide)), (m.pairC 28 1 32 0 (by decide))⟩, ⟨(m.pairC 28 1 32 1 (by decide)), ⟨(m.pairC 28 0 35 0 (by decide)), (m.pairC 28 1 35 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 0 38 0 (by decide)), (m.pairC 28 1 38 0 (by decide))⟩, ⟨(m.pairC 28 0 44 1 (by decide)), ⟨(m.pairC 28 1 44 0 (by decide)), (m.pairC 28 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 47 0 (by decide)), ⟨(m.pairC 28 0 52 0 (by decide)), (m.pairC 28 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 28 1 52 0 (by decide)), ⟨(m.pairC 28 1 52 1 (by decide)), (m.pairC 28 0 55 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 28 1 55 0 (by decide)), (m.pairC 28 0 56 0 (by decide))⟩, ⟨(m.pairC 28 0 56 1 (by decide)), ⟨(m.pairC 28 1 56 0 (by decide)), (m.pairC 28 1 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 35 0 (by decide)), ⟨(m.pairC 32 1 35 0 (by decide)), (m.pairC 32 0 38 0 (by decide))⟩⟩, ⟨(m.pairC 32 1 38 0 (by decide)), ⟨(m.pairC 32 0 44 0 (by decide)), (m.pairC 32 0 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 1 44 0 (by decide)), (m.pairC 32 1 44 1 (by decide))⟩, ⟨(m.pairC 32 0 47 0 (by decide)), ⟨(m.pairC 32 1 47 0 (by decide)), (m.pairC 32 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 52 1 (by decide)), ⟨(m.pairC 32 1 52 0 (by decide)), (m.pairC 32 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 32 1 55 0 (by decide)), ⟨(m.pairC 32 0 56 0 (by decide)), (m.pairC 32 0 56 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 32 1 56 0 (by decide)), (m.pairC 32 1 56 1 (by decide))⟩, ⟨(m.pairC 35 0 44 0 (by decide)), ⟨(m.pairC 35 0 44 1 (by decide)), (m.pairC 35 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 52 0 (by decide)), (m.pairC 35 0 52 1 (by decide))⟩, ⟨(m.pairC 35 0 55 0 (by decide)), ⟨(m.pairC 35 0 56 0 (by decide)), (m.pairC 35 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 38 0 44 0 (by decide)), (m.pairC 38 0 44 1 (by decide))⟩, ⟨(m.pairC 38 0 47 0 (by decide)), ⟨(m.pairC 38 0 52 0 (by decide)), (m.pairC 38 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 55 0 (by decide)), ⟨(m.pairC 38 0 56 0 (by decide)), (m.pairC 38 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 44 0 47 0 (by decide)), ⟨(m.pairC 44 1 47 0 (by decide)), (m.pairC 44 0 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 0 52 1 (by decide)), (m.pairC 44 1 52 0 (by decide))⟩, ⟨(m.pairC 44 1 52 1 (by decide)), ⟨(m.pairC 44 0 55 0 (by decide)), (m.pairC 44 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 0 56 0 (by decide)), ⟨(m.pairC 44 0 56 1 (by decide)), (m.pairC 44 1 56 0 (by decide))⟩⟩, ⟨(m.pairC 44 1 56 1 (by decide)), ⟨(m.pairC 47 0 52 0 (by decide)), (m.pairC 47 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 55 0 (by decide)), (m.pairC 47 0 56 0 (by decide))⟩, ⟨(m.pairC 47 0 56 1 (by decide)), ⟨(m.pairC 52 0 55 0 (by decide)), (m.pairC 52 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 0 56 1 (by decide)), ⟨(m.pairC 52 1 56 0 (by decide)), (m.pairC 55 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 55 0 56 1 (by decide)), ⟨extraU0, extraU3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| neg 42 ||| pos 48 ||| neg 60 ||| neg 66 ||| pos 68 ||| neg 77 ||| neg 96 ||| pos 106 ||| neg 107)) (b1 : f 1 = true) (b2 : f 2 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b42 : f 42 = true) (b48 : f 48 = false) (b60 : f 60 = true) (b66 : f 66 = true) (b68 : f 68 = false) (b77 : f 77 = true) (b96 : f 96 = true) (b106 : f 106 = false) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 4, 65, 77, 85, 96, 121, 133, 136, 155, 193, 212, 215] := by
    by_contra hno
    have : (neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| neg 42 ||| pos 48 ||| neg 60 ||| neg 66 ||| pos 68 ||| neg 77 ||| neg 96 ||| pos 106 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 3 : Nat) ||| 2 ^ 4 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 85 ||| 2 ^ 96 ||| 2 ^ 121 ||| 2 ^ 133 ||| 2 ^ 136 ||| 2 ^ 155 ||| 2 ^ 193 ||| 2 ^ 212 ||| 2 ^ 215).testBit k = false
      have hb3 : (2 ^ 3 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb4 : (2 ^ 4 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb96 : (2 ^ 96 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb133 : (2 ^ 133 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      simp only [Nat.testBit_or, hb3, hb4, hb65, hb77, hb85, hb96, hb121, hb133, hb136, hb155, hb193, hb212, hb215, Bool.false_or]
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 4/2=2 by decide, show 4%2=0 by decide] at ek; simp [b2] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 96/2=48 by decide, show 96%2=0 by decide] at ek; simp [b48] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 133/2=66 by decide, show 133%2=1 by decide] at ek; simp [b66] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have b42 : assign p 42 = true := by
    rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b66 : assign p 66 = true := by
    rw [show (66 : Nat) = CertH5.slot 1 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (1, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 1 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b68 : assign p 68 = false := by
    rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : assign p 106 = false := by
    rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : assign p 107 = true := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (assign p) result b1 b2 b32 b38 b42 b48 b60 b66 b68 b77 b96 b106 b107
