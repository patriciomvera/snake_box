import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147)))))) (.fork (.fork (.fork (.fork (leaf 9329238147) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 9866141827)))) (.fork (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187))) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))))) (.fork (.fork (.fork (leaf 1089541) (leaf 20342374440963)) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)))) (.fork (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 1105927) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313))) (.fork (leaf 13745036271623) (.fork (leaf 40133315338247) (leaf 13745036271621)))))) (.fork (.fork (.fork (.fork (leaf 40133315338245) (leaf 40133852274697)) (.fork (leaf 40134926016521) (.fork (leaf 92919001325703) (leaf 92919001325701)))) (.fork (.fork (leaf 118482109704489460334379140) (.fork (leaf 1138699) (leaf 23641312026627))) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 95118293049477) (.fork (leaf 119691183116071077963448452) (leaf 119691183188128672001376388)))) (.fork (.fork (leaf 113810124955783) (.fork (leaf 113811198697607) (leaf 113811198828687))) (.fork (leaf 120294539230241169366663302) (.fork (leaf 120295719821861886777966726) (leaf 120295719893919480815894662)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1187857) (leaf 44532435656713)) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907356971112272592904) (leaf 82209907429028706310520840)))) (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 1204243) (leaf 14844816416771))))) (.fork (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))) (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 29139004465157)))))) (.fork (.fork (.fork (.fork (leaf 83418980840616371656237074) (leaf 83418980840614172431630340)) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 117110136348821) (.fork (leaf 122108149311589196837830788) (leaf 122109330011298504329281668))))) (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 84023517438318590189256710)))) (.fork (.fork (leaf 84023517546404981246148614) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511))) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 118209782210711) (.fork (leaf 118209782145159) (leaf 122712686017380005652349062)))) (.fork (.fork (leaf 1253401) (leaf 31337759301653)) (.fork (leaf 48929945346069) (.fork (leaf 48932092846103) (leaf 48932092846101))))) (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548))) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571)))) (.fork (.fork (leaf 6107144219) (.fork (leaf 2080595979) (leaf 3959676955))) (.fork (leaf 6107160603) (.fork (leaf 1812094987) (leaf 3959644179))))) (.fork (.fork (.fork (leaf 6107127827) (leaf 3959644171)) (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 10537361547))) (.fork (leaf 12550643867) (.fork (leaf 10671579283) (leaf 10671579275))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550660251) (leaf 10403078283)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467)))) (.fork (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 33537051025429) (leaf 51129237069845))))) (.fork (.fork (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)) (.fork (leaf 88521223397517) (.fork (leaf 86322065875085) (leaf 103914386186389)))) (.fork (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797))) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))))) (.fork (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255)))) (.fork (.fork (leaf 88521357615247) (.fork (leaf 122606352326811) (leaf 87421577519247))) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887))))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749201)))) (.fork (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 106113677910169))) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 123708011454621))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123708011454617) (leaf 125736550106432867944038544)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 55528894308389)))) (.fork (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (leaf 55528357404677) (.fork (leaf 55528894275589) (leaf 88255274378863047984037892)))))) (.fork (.fork (.fork (.fork (leaf 88255274414891845003001860) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125905692565637))) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 25841275035655))))) (.fork (.fork (.fork (leaf 30239724199943) (leaf 88858040197222780681601030)) (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127004935774343) (leaf 127005338427527)) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 31338833174565)))) (.fork (.fork (leaf 57728185999399) (leaf 57728185999397)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))))) (.fork (.fork (.fork (leaf 92919941079177) (leaf 128104447402149)) (.fork (leaf 128104447385737) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)))) (.fork (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))))) (.fork (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 59927477723179) (.fork (leaf 59927477723173) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))) (.fork (leaf 103915460059301) (.fork (leaf 130303739125925) (leaf 130304812884139))))) (.fork (.fork (.fork (leaf 130303739125901) (leaf 103915460010125)) (.fork (leaf 130304812884133) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))) (.fork (leaf 1433647) (.fork (leaf 34637770743847) (leaf 61026049810471))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904807)))) (.fork (.fork (leaf 96218744414351) (leaf 131403384971431)) (.fork (leaf 131404458746027) (.fork (leaf 131404458746023) (leaf 131403384938639))))) (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 1450033) (.fork (leaf 35737416622097) (leaf 35737416605713))) (.fork (leaf 35737416572945) (.fork (leaf 106114751783085) (leaf 106114751783081)))))) (.fork (.fork (.fork (.fork (leaf 132504104607919) (leaf 106114751766697)) (.fork (leaf 132504104607917) (.fork (leaf 132504104607913) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))) (.fork (leaf 1482805) (.fork (leaf 33538661834773) (leaf 64325524299827))))) (.fork (.fork (.fork (leaf 64324987412501) (leaf 64325524299797)) (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025198314593222676) (leaf 103915996881045))) (.fork (leaf 134702859460757) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131781917177864399489368212) (leaf 1499191)) (.fork (leaf 31339772698647) (.fork (leaf 65424633258007) (leaf 65425170161687)))) (.fork (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))))) (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 105015642841239) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))) (.fork (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569)))))) (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (leaf 94300641405253634983526424) (.fork (leaf 106115288719529) (leaf 106115288703145))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836))))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))))) (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317))))) (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929)))) (.fork (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997))) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 4362477601)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))) (.fork (.fork (leaf 12953575585) (leaf 12953559225)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))))) (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355)))))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 55530505183301)))) (.fork (.fork (leaf 42336097181701) (.fork (leaf 55530505150469) (leaf 125908377182341))) (.fork (leaf 136617030250594996665729156) (.fork (leaf 1630279) (leaf 43435608825863))))) (.fork (.fork (.fork (leaf 98531217821735768159698950) (leaf 127008023109831)) (.fork (leaf 127008023044231) (.fork (leaf 137221566956385805480247430) (leaf 48933166964805)))) (.fork (.fork (leaf 57729259987013) (.fork (leaf 40136939708425) (leaf 57730333745223))) (.fork (leaf 48933166964745) (.fork (leaf 57729259986953) (leaf 48933166948361))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57730333745161) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))) (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)) (.fork (leaf 1679437) (.fork (leaf 51132458688581) (leaf 59928551710789))))) (.fork (.fork (.fork (leaf 59929625469003) (leaf 100344827939109294114947140)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))) (.fork (.fork (leaf 100344827939109294114897932) (.fork (leaf 1695823) (leaf 52232104534087))) (.fork (leaf 61028197556295) (.fork (leaf 61029271330891) (leaf 100949364644900102929465414)))))) (.fork (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 122609573945543)))) (.fork (.fork (leaf 114912858267791) (.fork (leaf 131406606508239) (leaf 122609573945487))) (.fork (leaf 131405666967695) (.fork (leaf 131405532684431) (leaf 139639713815582235803861190))))) (.fork (.fork (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815581685712470158) (leaf 1712209)))) (.fork (.fork (leaf 44535523155985) (.fork (leaf 44535388905489) (leaf 132506252353743))) (.fork (leaf 140243660158007591654981776) (.fork (leaf 140244250453817950360633488) (leaf 140848787191137255437123730))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134705007206611) (leaf 121510330785941)) (.fork (leaf 134704470319253) (.fork (leaf 134705007206549) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 135804653068499))))) (.fork (.fork (.fork (leaf 122609976631447) (leaf 135804116164807)) (.fork (leaf 135804653068439) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))) (.fork (leaf 1777753) (.fork (leaf 66526426767385) (leaf 103972048137830297584173080)))))) (.fork (.fork (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 119311441764505) (.fork (leaf 136904298930391) (leaf 123709622509721)))) (.fork (.fork (leaf 136903762043033) (.fork (leaf 136904298930389) (leaf 123709622493337))) (.fork (leaf 136904298930329) (.fork (leaf 1794139) (leaf 67626206978075))))) (.fork (.fork (.fork (leaf 67626341195803) (leaf 67626072629275)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))) (.fork (.fork (leaf 1810525) (.fork (leaf 68725718491165) (leaf 105181121531399715726983196))) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218653))))))) (.fork (.fork (.fork (.fork (.fork (leaf 143871470688569400049107100) (leaf 1826911)) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186910) (leaf 123710025162959)))) (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815))))) (.fork (.fork (.fork (leaf 140202699579599) (leaf 140202699579551)) (.fork (leaf 140202699514015) (.fork (leaf 123710025212113) (leaf 123710025113761)))) (.fork (.fork (leaf 123709890896033) (.fork (leaf 123709622460577) (leaf 145080544100153216969933008))) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)))))) (.fork (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 7718396003)))) (.fork (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603)))) (.fork (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363))) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))))) (.fork (.fork (.fork (leaf 64328745918563) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134706081079523))) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192165)))))) (.fork (.fork (.fork (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))))) (.fork (.fork (.fork (leaf 1908841) (leaf 66527500738633)) (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 108807751488355205487820840)))) (.fork (.fork (leaf 136905372803303) (.fork (leaf 132506789404841) (leaf 136904835915945))) (.fork (leaf 136905372803301) (.fork (leaf 132506789388457) (leaf 136904835899561))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905372803241) (leaf 147498100659037338362216648)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728683))))) (.fork (.fork (.fork (leaf 1941613) (leaf 68726792429645)) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 110016824881924623630630956)))) (.fork (.fork (leaf 139104396091621) (.fork (leaf 132507057823917) (leaf 139104396091565))) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174039094307952623788) (leaf 1957999)))))) (.fork (.fork (.fork (.fork (leaf 69826438094895) (leaf 110621361578709332567834702)) (.fork (leaf 110621361578709332567834670) (.fork (leaf 140203907735783) (leaf 132507192058063)))) (.fork (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727))) (.fork (leaf 132507191861423) (.fork (leaf 131407143362735) (leaf 140203773255855))))) (.fork (.fork (.fork (leaf 149311710744885116767158446) (leaf 132507192107241)) (.fork (leaf 132507192107217) (.fork (leaf 132507192074449) (leaf 132507057856721)))) (.fork (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112))) (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867061))))) (.fork (.fork (.fork (leaf 66528306044981) (leaf 68727329300533)) (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)))) (.fork (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525)))))) (.fork (.fork (.fork (.fork (leaf 139104664330421) (leaf 134705544077493)) (.fork (leaf 151125025727869210456785076) (.fork (leaf 151125025714356761367576756) (leaf 2023543)))) (.fork (.fork (leaf 69827109511223) (.fork (leaf 113039213253971786519593046) (leaf 113039213249465437307715638))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))))) (.fork (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 140204310323383)))) (.fork (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988790))) (.fork (leaf 2039929) (.fork (leaf 66528440164409) (leaf 66528305946681))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66527500640313) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))))) (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615723)))) (.fork (.fork (leaf 8389615707) (.fork (leaf 8389615675) (leaf 8523833459))) (.fork (leaf 8523833451) (.fork (leaf 8523833435) (leaf 8523833403)))))) (.fork (.fork (.fork (.fork (leaf 8255332459) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))) (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816731))))) (.fork (.fork (.fork (leaf 17114816699) (leaf 16846315755)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))) (.fork (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))) (.fork (leaf 2072701) (.fork (leaf 70926889607277) (leaf 70926889607261)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189)))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253))))) (.fork (.fork (.fork (leaf 139105067180221) (leaf 139105067049149)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 70927023825007)))) (.fork (.fork (leaf 70927023824991) (.fork (leaf 69827243729007) (leaf 69827243728959))) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351)))))) (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415)))) (.fork (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (leaf 70927023808577) (.fork (leaf 70926889590849) (leaf 116061638510497148659695712))))) (.fork (.fork (.fork (leaf 141304358904001) (leaf 141304358772929)) (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956250817)))) (.fork (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 4210947))) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (leaf 4227333)) (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4260103))))) (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4227349)))) (.fork (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119))) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))))) (.fork (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4243741))) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227365))))) (.fork (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (.fork (leaf 4210987) (leaf 4292907))) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4309295) (.fork (leaf 4358447) (leaf 4210995)))) (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151))))) (.fork (.fork (.fork (leaf 4276537) (leaf 4243773)) (.fork (leaf 4227393) (.fork (leaf 4325697) (leaf 4211015)))) (.fork (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))) (.fork (leaf 4309321) (.fork (leaf 4211019) (leaf 4292939)))))) (.fork (.fork (.fork (.fork (leaf 4309323) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4342095) (.fork (leaf 4276569) (leaf 4227421))) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191))))) (.fork (.fork (.fork (leaf 4325727) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499)))) (.fork (.fork (leaf 4243813) (.fork (leaf 4227433) (leaf 4276585))) (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4260207))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))))) (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4227457) (leaf 4325761))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4424073) (leaf 4456841))) (.fork (leaf 4473225) (.fork (leaf 4505993) (leaf 4424077))))) (.fork (.fork (.fork (leaf 4440461) (leaf 4489613)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615)))) (.fork (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4407703))) (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4456857)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))))) (.fork (.fork (.fork (leaf 4489629) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4424097)))) (.fork (.fork (leaf 4424101) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))))) (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4407727))) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4506031))))) (.fork (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (.fork (leaf 4555189) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424125))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489661) (leaf 4407743)) (.fork (leaf 4456895) (.fork (leaf 4489663) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133))))) (.fork (.fork (.fork (leaf 4440517) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4407755) (leaf 4489675)))) (.fork (.fork (leaf 4506059) (.fork (leaf 4407759) (leaf 4456911))) (.fork (leaf 4489679) (.fork (leaf 4424145) (leaf 4489681)))))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4538837)))) (.fork (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303))) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693))))) (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4473317)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407783) (leaf 4456935)) (.fork (leaf 4473319) (.fork (leaf 4506089) (leaf 4424173)))) (.fork (.fork (leaf 4440557) (leaf 4489709)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711))))) (.fork (.fork (.fork (leaf 4506095) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097)))) (.fork (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333))) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4424185)))))) (.fork (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803)))) (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))))) (.fork (.fork (.fork (leaf 4489725) (leaf 4407807)) (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335435) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915))))) (.fork (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (leaf 1597579) (.fork (leaf 13825064971) (leaf 13825564750))) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 745483)))))) (.fork (.fork (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320)))) (.fork (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))) (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160))))) (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335443) (leaf 11543085075)) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606)))) (.fork (.fork (leaf 12080021523) (leaf 12214255635)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))))) (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14227767315))) (.fork (leaf 14228283476) (.fork (leaf 745491) (leaf 1794067)))))) (.fork (.fork (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))) (.fork (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099))))) (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616)))) (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 94568200896536))) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 113259898847256)))) (.fork (.fork (leaf 116558433779736) (leaf 10201292824)) (.fork (leaf 14698086424) (.fork (leaf 123155503644696) (leaf 10201423896))))) (.fork (.fork (.fork (leaf 15771828248) (leaf 131951596797976)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616)))) (.fork (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))))) (.fork (.fork (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14227767331))))) (.fork (.fork (.fork (leaf 14228414548) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579))) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 95669054717996) (leaf 98967589650476))))) (.fork (.fork (.fork (leaf 100067101294636) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))) (.fork (.fork (leaf 113261241024556) (.fork (leaf 116559775957036) (leaf 11543470124))) (.fork (leaf 14698250284) (.fork (leaf 123156845821996) (leaf 11543601196)))))) (.fork (.fork (.fork (.fork (leaf 15771992108) (leaf 131952938975276)) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916)))) (.fork (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677425710))) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))))) (.fork (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 11677687854) (.fork (leaf 14698266670) (leaf 123156980039726)))) (.fork (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 131953073193006))) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 123157382692916))))) (.fork (.fork (.fork (leaf 12080472116) (leaf 15772057652)) (.fork (leaf 131953475846196) (.fork (leaf 12080537652) (leaf 16308928564)))) (.fork (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566))) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 113261912113206)))))) (.fork (.fork (.fork (.fork (leaf 116560447045686) (leaf 12214558774)) (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846)))) (.fork (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 12214755382))) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))))) (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13825065019) (leaf 13825957966)))) (.fork (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 1794107))) (.fork (leaf 1531995) (.fork (leaf 15033172027) (leaf 15033917536)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 876603) (leaf 1925179)) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923)))) (.fork (.fork (leaf 16107659376) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))))) (.fork (.fork (.fork (leaf 16643981371) (leaf 16644530296)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363)))) (.fork (.fork (leaf 14228676692) (.fork (leaf 745539) (leaf 1794115))) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 15033172035)))))) (.fork (.fork (.fork (.fork (leaf 15033983072) (leaf 876611)) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315)))) (.fork (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147))) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))))) (.fork (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 116562057658446) (.fork (leaf 13825171534) (leaf 14698528846)))) (.fork (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670))) (.fork (leaf 131955220676686) (.fork (leaf 13825368142) (leaf 16309141582))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136353267253326) (leaf 14227824724)) (.fork (leaf 14698578004) (.fork (leaf 123159530176596) (leaf 14227955796)))) (.fork (.fork (leaf 15772319828) (leaf 131955623329876)) (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 136353669906516))))) (.fork (.fork (.fork (leaf 15033172059) (leaf 15034179680)) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520))) (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163)))))) (.fork (.fork (.fork (.fork (leaf 1990875) (leaf 16643981403)) (.fork (leaf 16644792440) (.fork (leaf 15033262176) (leaf 15772418144)))) (.fork (.fork (leaf 131956428636256) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 136354475212896) (.fork (leaf 16107044971) (leaf 16108052592))))) (.fork (.fork (.fork (leaf 1990763) (leaf 1925235)) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16107069552)))) (.fork (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427))) (.fork (leaf 16644989048) (.fork (leaf 113) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x32a903ff81ffe657732c103fdc0ff80e6e073781d581d5c078003c081f100fa80faa07ed03f6c1fdc0fef03fa21da5cae084a00287014f81ffc658232c222a5af57595dccab97bee1ffc657730a8a13b00a7c64cc073701d580f0007d407ed653987ff03ffc1efc8f8772663956109d985461ffc0fff32a901ff01d5c078103e203ea81fb60fef03fa21da509406561028cd016828c99570caaa8a7f0220aa35a763a38a90d642ac7869f64cc465d013b30b243ff8caa40feecaa309e6c9990ffe07fb81ff00f880fdb07f783ff815f428f9465da331d0cbc06640334034dc92a40791427897bed13b40f3b7284194792a9d93da1ffc0fff049d1854509d809da04ed993301e76879147fb81ff01cde0eae03c081f101f540fdb07f703fbc0fe8e508328f3946c0f548a2f0218d01687ff0aec0ca263fea08620ffe280b228b81ed48afa058f0c1ceceec1468a166885b1a2ba1ac80d88160607ff010c40ed285969fb10ffe02ec193b8c1908a7f029f193d81ff4851a1653342cd1bf68431035901da50940059627912bf987ff18fa80ed284a0028c82c9c9dde4f220fbd0ffe054701524152e2bb06763a389d1c54871646af01ac80d680d7e06c701b380d6206c6326ca216c57044ec9a02d0ffe3268a1444144e0f6a43d5225e80962265a1ffc5016421881da5164f3c361ffe635f31ba224e8c2a289da04ed813b80a800539029e014f8c94e0fe607f383fa81fd60e6603a901df01df40f7e07cf81f400fd00f37478f392b557608afa0218dbe987ff9584c0fece3f31a6fa28b9a8441001197464974204810281c7c0e56039a039a80e7007390390a3919ac260e77457d4ee382d8a18a5c8f68c06060381d601e0c07c603eb03f781e7ce47f03ff217800a3406254388a1ac81c2c228307dfa15f008621634b4cf0afa0218967a90b203f3a0802e46b4415822381cfe0e8f074b01d401d56646c075ba2be8086259ea42c8074e82f05d5eb22e9918d0ee80ef7077f81e190a3416344e6b05b1722f22dfc08621634b4670431b1cf04014238391190828082a0437021bc0e380e3f072b839ac0e6c073a03912391d15f4043131f5367940bb00e5b6c5b363c5141c10010b60e3f6425102518128e04a5039f01dc81dcc0eea03bc81de81df6077e03c103b6d0ed8e38432120ccd9145e0a2e076f21dc1c7fe08df421882c785e6008f7422d0235929b4141611be94f4437e237e91bf686fe457d010c4163c0d5e035801ac81acc06ce06d3836d81b8e06f806bb01b580dbc06c4071501b68c7000ede579803bbd0b20249a0f77a2fd8b05407705908a116811ee86724673233a90cbc0cbf033201a141a1e06aa647163f0477583bfb1f9417631f542be8086365b6c7ca079a079583a180f380f2ec7d10afa0218cfc0857d010c4b7d767aa15f463e042f101f480ff33b8ec7b08a9a03a501ee00f9c04312cf5216403e6410c4163c6390158118e25c22063d042c80f7a8200216c1c7228a9b02a703e6c0fa20fab02020203c16cc0f166c7d215855ba2065e068d21a390ce4067906870353c197e0cc604bb019e00d0c067003530257c11ae88d6422c18e5c652485d80a7a2311d0df88dfa46fda1bf91abc06b00359035981b4e0db606e381b780d8806da31c00b6f81e8c87ae427c3238846fa28bc145c0f4643d72113965f48a7adf5c100111be88170447811201d4e0eafbe2f2b0231c0a3e680fd407ee570305481a3c31fdcb0356446cf5411c1145e1e022c93212c40a5009eb05350a81d13fc848545edd60987ff83b3c0eca075c03b0039e81c74076a076721d8819745eb844ed0276c09dc0a7f02a0014e40a78053e3172e3188232026181ffe634e31a4238dc1d4c8cba30b22276813b60a7f02a0014e40a78053e3172e30487ff81ce41fd68cba30b22276b19043ffcc67a8549065d03f9c1cce0efa07bf81f400fd22ac7bc2d633544ed0276cc670e2e4c6430fff07330399f19a58592f1343ffcc6420fe7077d03dfc0fa007e92f1323cdd0a3209db15cea3c79af8a86b20a7a21b106f3c2ac7498b616444ed829fc0a800539029e014f8c5ca0afac6190e7b076b01da01d740ec6071d83b5d1d76875e428d0178068f0cb6e09406304317da1cd81cec07224723afceb106c100510560416075581d681d6e87424743a1782f0cc16c50c52e2f242e081708180c0c0703ff37aeaf6641464c5d08774077b83bfc0f0c876e42f001658428b783ea03e41e22f65d03d830f62d58435038dc1c7c0e4f072b01cc01cd40739071d21c851c8c84a02f0ca1464164e9ceec59a84a2071f839fc1dcc077a0783182e03ae58b191cae0e96077581ee41f3607d6c1456165316118af1146f855e1cd60eaa077f01f081fae07f8c19562b403cb03a1c1c8e0f36079f01db8c1701d7a15f462ab444701c701cfc0e8e074f81d60c17039eac5420742079303b680f1c078a039103aed09405becc13504707148a15200940049e049f839ec1dac0768075d03b180ecc0761071d812158fef5f160b62862970f896fb4c4be85c102e102ffc180c0c070302018140c740c76073b01d681dacde12428c9078845360fce713201ed9c4cc2bd72400a15500ac48aae0f0aa19781a0e2ac953ab83d5d13ce04b1045588b090a0084580b600db68200210093a2425e814cc046109eeb0152029d7b2cc41e0e7b075d03b180ecc0761071d81da8bdec8ada30e7b890d145e0a2e075f23afdc496954e50f68699b1238b0b01976492120950aaf26c6a16c1154eabe65f9a85d80a7a22fd817ee06fc46fd237ed0dfc876446af01ac00d640d6603670369c1b6c0dc70717035d80dac06de038d038a80db4582a075fa27acc44284ca3110214a013fe8610540f5ded075f38870c436abd60d4b1e161a9f06284314b85e9150c0a572bbfa31ed0b4a0c960655a18d1184e4f2a0a32620a4200a11c1082985b2c40e874020f15e0f8200a11c1c3fc5acb420b02418bd80e1fa056d5ef2857d97bc9c3f487babc135e194a7a21bf11bfc8d5e035a035f81ace3c615705085b042f0a3e508600cbb43302331d0cbc066103320351c1aac06a9069b98718787e5bed0200a11c17ebe61c930ea220a810dc086f021c0241c09083f3ac2cd61ce073d83b180ecc07612c928764823836b2dbde48906056d5ec0873b01d68b5963b5a08e085b14314a2becc35885c102e103018180e0604031d031d81cec075a076b21464558e0fce528d8fea90d6406c40242a2cf808a822e626c961a7439001d001d74aac788bd6172073d81da01d8c076603b0838ec1d8e876a0aa716fb40ec8e1954543828bc145c0ebe675c0ebf99492a99529e88bf605fb81ac80df88dfa437f235dc1b540dae0372838a80e300d5e0358035980d9c06de036d177b4b0540ebe475fb85e9150c9a1a0c50aa07431f016780c68864a430a01818310c100508e08519156397b2cbde4882a0437021bc08700907024216e96c5b42cbb0b042798c2b48b2e072f81cc40ea00ef603df03f78c1701d96c20c8a37072701ca01d1e0ee707bd81f18c1701d8208c8093a021883ff81ffe613b073701d580f000f8703ea03f680fe8e14042a48aec11457405ac20c8a8f280b228ac2d07435a080088df47ff984bd08140479023d039990e680738065d0279b04bc18a11ffe612846330319c1fcc8cbac2370fff309083fa80ea4077c07bf03e7df6e432e8c23408df708e223bf08dcac0813cd841a0e620e9e03bc83bd81f340fd603f703f7813cc5adbc21f05900fc3610a057d07ea0b1ce9e2a088b0afa058f16271791a11160b60862847ff183210b680b6a02f102f18178e05e4039a039ac1d4e0eaa077f01f081f4c0fd707f721fe00c5c60ca449d183a10b1c0431057d02c789acc60e20ff560e003fd210c415f4163426b303ee9b1dc3f1e14560afa0218900981f8e8590098d2197819764d6607dd22bec281213fd0223219a50cd48cbf033081a48560a85d82b210ecf498960b782d823ff8c16a8b6b02db02ffc0e70073a075781d641e0e0f8e07ef83fddc16c076a425002c9f04d48a76f7cc10010b608ffe304ba2a6c0a9c072a072b83a581dd607b907cd81f510fac60a13051224e815f40431b1d15bf0c139058e304e224e808620afab2230762425016b2d83c40af79d73040042d823ff8bfa284a204a30251c094804a5038f038fc0e7c0e7f077303ba80ef4077e03c023c18100e080e300f22bdc15f6602644c3181e10b1c0b1e03ae21282ac3c237d0c50e05c428701464145e0a2e03ae23b790ee0893a02188bcc06422845a047ba19c919cc8cea432f032fc0cc80685068781aa873de063442924ddeb014a24e8145604312698811190cd086694335233590cbc0cbf03308331819b4067206a7819b019fe0cdf03528345829e208d7446b380fd134e8a460292845283b6380cc11be88f7445d224387854852e050383b6d6a0885d8188d08df42388124008a484e002a1213e41db6b50442ec0c4783ae21280164f39b20f0a8986028d1630d0862075c6c490128273658068c02ae0144218daec82c718059b8f60b1e0f0b5acb0eb960132e1e875c849d02be8086204454334219a50cbc0cbf03400353c19fe5fde0777b8010bfaa1ddabfdc0edb4270a1381bc300bdf052d939250a5c076c42ff2bcc00ee08709470ba3b79145c0d5e06b3014a01b0c06e6b51f16960b03018a50b201e3e6c8ca3578167c059e071381c643ac25041063da2fac83ce32ae29e88bbe05dd037ed210a0eef435901b100b216a420b20140909fe971a0fa2c100111be8ffe2f9aa102010d4086b021b038dc1c7c0e4f072b01cc01cd40e6e439c8101411cc08ea2fc702be8bf620e776fdaa16380b2c5f4042188e3aaf9b838e909400a36874f5faa42c702c78be920e3a472d2128200857e885650885b0218838e909403f0c428cc34eafc80ab25b7da86684335224e8b5d8065e0330833680d320d4f066f81a942a9c14f1046b300fc45d410c4164e38ea15ee3fa8457d97cdc1c7484a02df697d05be922b28442d810c80a32273b12b30418d0d640d770382838589bfa0e466fb7a29f80a7005110222219a10cbc0679034053fb82d8215985426099a4808225b809525f59432f01a000d3204e04270a2dbd14b6052e05ef817108980072545fd2d7185ef419a01a8e27a6022221c850a82053a04b3013816b8c06814392a32fc0d3406a80aa7403f87ff97d0c5592855e055f964714f3419a153fa19a6864239de5592d8c34334219a90cbc0661034c8346c2886af621274043163c90400446fa3ff8bdf6888e0447811200e380e7e074701d281d3e075403ab21d60be005f15457b82bec7e0edf19449d010c4b5d80468466fa19840cd4581e1cf484a09d730431058f5bfcadfea1190127404312d76011a10cdc8670432f033180d32067c2f8083ad9b1869c870a2190e9d0a3010930e890b1eb801058e057d0fc1108625bfc602f5eb86f7c02beaf034163815f5706abc260ec603b301d856bec12800a325eea2814a3e781e6cab954951aa658200a11c108800416044b0225c089804820208823f81d0ebc6146bf21b010d828d5e0359035980d740dbb037e01c380da0087e115f853d055da099a425f030ed293414661b3c16c50c5285c0063b818f00e6c0eab03b436fcd09400afb9d7304014238210580894089602415d16876b216583ff43ff8130c5ea9073783ab80f020faa03b4a146409405eab03ef22c9e79142b68164f3b36080284706f42a10501054086f021c8241c09080736073b023ec1c76bf3a025002c9cbd1458e7439e2216c0bc05e922f0d8e5b82d8a2bec2c76166f1e8c2266917ce0bae2e810afa26610396d15f6163b7e5d5e7c43a001e101d7484a005938fd7d83c40af788bd5e732f32a1da1b7e68519025002be815f60b27a06f05b14314a1704180c0c0703ad03b590a3204a005939784986ce057c266107feaf3182beaf2b41d200f740761428c8128020e88dc74372a35780d6406fc0a7a02c9c831c100508e0de3f420b024181cf68519025017901bc96858eba213c6146bf21b011abc06b2037e0389c1c2c4cc2074d30024a7bca8d6c73d78d8bc5c8ec6428c81280bc6407d942cb1078a814c1d990a3204a02f1822c9c9985784e0fe48596ab8d2a352c6cb33d4b7da5e130763a1d9115f771b21ffe0fe607f5039980ea4077c07bf03e7c0fd05e1a457d2a6882be2a359c9d3c2984c35bef83142928dc63c2a5c7834a3a91c5504a0a0a90ed647dfa2beed65c3ffc0e800efa475d36b2d0941117a1f3c0e97281f0ec6849d175dd14565e01439d5df487ff977f81fd577d21ffc5dfb465d5df5aefca2ffeefa577dd0ff377d21ffc5df307fb82c7ae0cd77c50eb372be13cc5dbd426f010c6ef4412c4b24c852804cb2271c4dbc56ec804c5a8042d8218a10c000601030103c1c1f5c05b2058f02618b340960763d98ad2c0cd0866943352235d0cbc0cbf0330832ec0ce40cfa033c033fc0d4a2b0544cf018890bb00a7b2ee1027dc134f64ca080088df420c812c15e728abe080085b043142a42808620b1e201317061130c06000300818080b640c5603cf211150cd08669433521978197e0661065d819c80cf20cfa0687019e019fe0cdf03528235d11ac8622453b029ecba1c8afb07df37601bb1684020557811645e62a9e642b0a1138159e04b013570400446fa10310aa8089b2c742789111ee856e022d025dc9c84100111be84ce1b3927d6408188977444d975a847bc3ff81ffe2bb02eb3a2ffc0e740f0703fc83fdd1fd48ffb44f30261aeb44297808b4283a086359721ffc0fff2eb1974103fa5758408635132baba8e7604f35c17828d501e9485010c4804c4e6d2ea104bb4b3e05d4e456d02becb7e65bbf43ba01f25ba955916ba8a5d4907771630db5d856f62c0eda312c61b6bb1e46c3eed2c0edd1cb4670445600d819a119ac865e0663019e419f4068006a7834581ab604ce2e96a1cd8ba488afb07ddb7498ab0a8a26a3ab5d1b43ba03bdc0f0c8eda42790146909e4145028864a72ba42dbf342790790ae8da1d001db484f22e4d21451e46ca4280862138e2c73a145201043a69b7ca885b046d235f92cda1b02164e5c191cf70ffe2e8083fdc0fa85d074b41b70668025740d12745c190218d0d687ff16b2c3b4d71e0b912893a2e45973d41f7e0fbe07bb83eecb83409e60218dbe582d8218a1b96e8bff0300018041e0e0f8e07d703f7c0ff2079e44c302798b9628a2b114e810c49a6223160b03aad2c0cd08669433521978197e066103f3232ec19f40cff03528ac150c4485d8053b029ecb978dcc94517028bc1ed6d9dd1ead5cc34b03236191abc06ce0384bc368f77af10d1bec86b206b30367c1c2ef0da099c079242713701917be441eb95c3c3f079f01db8130c5cb00218d8d98515810c5b3e57248086215bb2698900982c0ec01b2736819a119ac865e0663033e81a9e0d160267172710a296a9213cc16342d4716fccb1388774077b81e190a3405e0788b5c8f0add9009a7f14100110be042e148e840c82003717c2d842798b8f2dc412df696b2c1dac0768075d03b180ecc076103b5133081dae851a02f05455adf75acc856d1710db8c609e62e3283b580ed00eba076301d980ec2328709fe85024b6d005fe45f502f9c28f0534e09400b2b8749040042d8224e8b8b68a9b02a7010c4804c1586086215bb20131712013cc5c4a2df996a00b89cdaec43ba01e1916556efe2c685be543ba056f6c4e56a39b501406217fe0f8e03fc827980b216f9613cc0f97b87d0762425016fc21d241f9ae1e41282e09c11c1b84a8936025001278127e5c2e076b01da01d740ec603b301d84b1361216b84e843107e716fccb83250190e438fcfae0b96fcee1042d1cb82a8fce2df997068521404312df2b00980ee85adbb70516345485010c6802ca4280863701eb8248ed64593c3a4adf996fb487480b5e6dc183ae80ecc0761037c24d5c281253ea804d6a3a1b0c0e270b0307bbd1bec8d66b53f0afa2dfe16fb4b59639ea0b60893a0234b6fdd62ca19ba12740a2b02188782823543ff81fde8cba2c4d0b270ec50519af8b0b271d8f0b27650f0b271d77229d25da59d1a7e02d4210bb00a2eaf8b0fff2ddfa24d812740a7e053f96f3c1cce0ea6077d01f400fd207dc476723ffc0a320fc65fd5293140d640e16071514f7a84636f31a0d63aeab7885bc8474b96e0c7cb4fe14b598c1e203b53f3b8200a209c1054073a1fae8e5b8200a11c1b6aa85d82db3b6e59104e04140415021b810de0438024201ce81cb6dbad6d3396bb2dc2c38ed09405ba444ed0276c1c8e87225f9d0b7356de500982b765b9f6dc12143ad71d41010e78be1c437e24ee91abc0a5705ed8369c4dd56e311e0e5b91075d21282835d699c804c15bb2d40017803c356df91d2e0fae07cb36e0db5b65a672013056eedc15516876342618b1b2da801fb1bf72adbda574d8ffe1be2b6ec850e2d7616da97f1f6da2b6d840260add96dc1b6d08759b5b30fbe074d16b31b5008546b4ce5b69074d5acc9fc285024a7a43ffc1fd40e67075303be80fa007e92a26213b80a7c58d94a7a237ed0d644fc0036203b396f3d09961ffe5abd2da283be80fa0544c44ed0276c09dc053e079ba3c79b1b2d7c5451701465c9b411c10b6286296d93a1668166e0ef707cf03edd2ba686f8437ca37d91abc06b006b301bf00de40e171141817f917fc8f3645f3817a013b4044545c3ae145173668ae0802db0244ed0276c09dc5a671faf96c6d10540e4743912fceabe2c100508e0db052d8621128112c040e0208823e811fc0e7b4743a1d090940051969935acc4e88a4ff4281205fe4abc84f8c9fa43a5c1f2ca1451e5f05b06013056ecb5f6872c074b96b487cb4100508e0dae144138105010dc0438072db6bbc130c58d96d403f40828716bb0b5d438ee14560514b18704a02d71941010e78970b4c22243649d7c1444144efe5e0802dad5441596b650a1c3f8f451581452c4e4fe15b500589c4a2195ae82d836b411ddc9d1142f43853ad6516b31130c5a80b1b30ec7425043a48314a4ff4281205fe49f184fd117d40c7b49a601c590d6806c60b03133887ff81ce80eb20f0707d703f7c1fd48fbe50a28744527fa140903cf217a00bfc89da0222b006c17ce0bea03342534d0cbc059c068f11b282d824a7128768b6f45c752da870b817f917fc862945ed82f6818f68be602d8a2e1d210a0dfb45af21ac80b4a41022c0c7bbe2c0c15320b62862942e082ffc180c0c070302018e818ec075a03fc016e816f45a7f458f1e1383ff214680bc00626470fa1c410e22871246af01ac00d640d6606c301ba40de806e8037901be80da016062d3403efd15f64ce215b568f20b62862944ed0276c09dc0540029c814f00a7c59ea2cf8168cd180c0c070302018e818ec0e7603ad016e816f407fe479f214680bc0062656bf8387d0e2087114389235780d6006b206b3036180dd206f4037401bc80df406d00b03168dc16be8b5e42382790c7e746bec1f9c8b0745ab1a2fad169639d0ee80ef703c32146939ac11c10b62862942f302f38179e0c77031e01cd81d5605b902de03fd92c4c8f3a43c8214680bc00afb128b21c250e148e16470ba35780d6006b206b301f911b0c0dab037481bd00da806e803790367c0e220df60b0306bec189c8c4f6cfc016b9167c05800242a29a8352e09d6455b024ac58bc11c10b4a0b560587812150b088a56048b09ba82d8a2e180e5807ba07d383ebe80d416c10c50d9d042f2167590b608628458f0aca10c000601031128c54352c100111ac88d7445b01168113c22b708191628468fa19841a6c59a00aa74fc082d8218a1b34685e205e302f1c1cd60eaa077f01f081f4c0fd703fc0315c1e3e879c6cdf0b5d07dd566d90bb00b1e2caeaaf5c0aa80ac64557d9a5846fad411145c0f67458f166a82cfeb0a86cd2a19a508e205543ccf0aaf045b015c511ac93b31a4d167f579cb0a8acb6366190bb1665a17fe073a03ac83c1c1f1c0fae07ef81fe41f7cad740f3d040042d8218a1666e8600030081885163c055406a3aaf5c569608d6432f02b1908484c92b3088fae666f596d2cc0a2ffd99bd65b9b2ded97d43fcb3379a82228bc666e85b04314218000c02060202d903d59163c05540311253bd063c1e4999bc1e7999bc3c1d99bd644db258596845ffd92bacb316596cb241fe6c95c3f7ec95d653915f659336c96b6534b2b685d8058f0af5c563d64ad0b6086284300018040c0407926be2a2c78155e0a2e031128ae87b5d65311e0f64aeb2948f8eb2575948439d592bac9d22ee8177c14f44842837ed0d6406c40715164e02c0c0b5f45af3583ec9a564b5b26e8759b25759346c95b64783c941f9ac95c3efac95d64b9145e57c503c92b2887ab2b2883cf592b87d701001163c229c58398109046b428bcb42d647917740bbe0a7a242141bf6bc3a3ddf34df42a454c1832f01a441a56a6962d2c16060805a2d7d17d605f43c290b1e15eb85618200216c115340a9b02a702a781cae0e96077581ee41f3607d103e901f58b1ded8f244ed03cb9163c58fa432f163e45ae81f2a0d1815861a4c0d3e031423ff80ae08571432705f2858f58e88543815156bdc261ac73c2bec7d5693fd0a0482fa87c3817fa3c0615860b608fff2c6ca2a6816dc07b907cd83e7d0fb089e6028d0178093dc0b26aab90fff04f31630c1fcc0e66073381d481d4c077c07bf03dfc0fa007e803f481fd90a3405e02a292276813b60f376be28f1e8200a11c1b164882a0483812101c7e0e6b039e214680bc058b60593553384ed0276c1c8ed7c50e4504006c4e210241c6e0e4f072b01cc01cee851a02f01629857a038ea08c8093a0e4396274aab889da04ed839195eca1c8616541cba2c6962421b0c86c44363235780d6406b40384837ec0e2c53de0f0a85960eb9565c075b81f240fe407d903c281fc41ff60eb603fd01f20a1180afa2be0a1344b00685d80a7a2f4f50df88dfa46fda1bf915b40d5e035801ac81acc06ce06e381be01aec06d6036f01c680d880e2a036d05818b0420f3f6c3183b5d868085199ae504642c1183f3d559286294334219a50cd4865e065f819840ce40d0706870353c19d60d1b0f77aae7d17ec582a07b73612818f68a6bb08104704314218f80b3c063442d72297c0b4205a512635766846fa18a10c528c7b6bbfa32580b48091f031a216b9195688f742ce0309c721ed4d702330279c0f588a0f4517825b8b3f428b8631a097a05330265909d284d60a99050e029f531082d822768804c401b0222a56ec9a622b9f4334219a919ac865e0330833180cf20cfa06a7834a81a2c0d5b026702dbd154e52da02b12d9c9155e43086a3ea14404bbd59b40fc0d7c42be283cfd13b44026200d811152b764d310334233590cbc0cc6033c833e81a9e0d1606ad81338afd60ed74250566182d8a18a508c8569742a201518127e160646c32361d0d8886c54363235780d6006b206b301ad01ade0da7038481c681bf60da6038b0134032568bdb05ed031ed170e8be602ff22d5c1956d585461b814407b741379a82415200a3257bfacc3424644ed8f278314a1344acda07e06b4ba1438150e05450517028bc1edc87ac6b3d03cfd1f9ed6fd429c814f0ae4857732bbf95e58af468d5e0713831ed0b48570f0b5d04704314a1be00b5c85a102d2031ed0e2c86b4036301215090c21edaecd0401423821100167c13784242a2fac1b0c8d874363235780d6006b40384835d80dac0701038b0d43117f4887e442b010a99f6411c10c5286fc46fda35780d6406f80362038a8090a8c7b459f2d0982382167817b6572502d721684aeca8dfb435901b10090a848616160584446fc10050b628566022015cf817f487094385238591abc06b0035901ae81b560700037401bc81c5e0d9f032521818183e0b874f1b212f810fc884e040d062d1099885560587812a4559285844334a2268197e068613f50401446fa11c10b6285f405c3a2598183e064a471721c611abc06b20357036181bfe048542e8a12181556082f44230b0b411ee845a635d571d0b6305b1448f81694ae22859e05ed816b90df086f946fb235780d600d66037e038bc1c2e064a45fd2307da274237dae0ab0ba0b628629437c237d91abc0d66037e0389c0e320e175b89044e2765218a50df08d5e0713831ed192d1e16088a95bb0334219a50cd4865e065f8198419760672033b0353c0ccc0ceb066f95ad0ad400400446fa11c1088056c02b68016b90b380b3e09bc3535cad0a848545f5823dd113c0d87436222978081886b0035915338108c0d76036b037ec10fcd43211be8470437c237d91abc0d6606c301bf01c4e0719070b81215090c08f7452f011696e5c237d08e0862942d08169018f68716435a01b18090a84862a6c88f7846fa11c10c50863e02cf02f6c0c688a5f2b5015a750df88dfb46af01ac80df006c402d7212150b4204862c1f08df448f9535447bc16c10b62d4ce05fd217d035302e1ead0c89da20131006c088a95bb2698819a119ac865e0663019e419f40d4f068b0356c099d59ae65243cfe11be86684334a19a90cbc0cbf0330819c819d60cdf2a6b9ccf84ed1006c088acd310334233590cbc0cc6067d0353c1a2c0d5b02673585857d85026b31d59a515f75996788686b206fd9598c0fc0d310ab0b13fd0fae1f45876ba1464840ac1e2057bc7f5ab22958f9126c093a053f959490e940eea03dc01f3a846556fc0bc0564c474f81de81ef74232aa8a8e7f03ae214687c3c4205457bd587877301ee80a3405e02abca276813b70ddeac6884a019ba0721ca9140ec603ae01780aab889dba61b0afa2ae51571513b409db029c814f00a7c56152b1015861ac3cd6190232028d8ac22875003cd307889d727e3a0f1cd6131e6d56186b0c958450ea005e0ac2d56131db7076c078dd611828d52ad83a0a3a190a3405e069bf3c4702f056088238218a50b3c0b3e063da2d3c242c24584ddc1468a03c42095f0f1573108c855e657a10b0b00ce455fc4359521b846fa11c10d880dc6037281be81c5407182af6023dd090c048565cea14a00f2885a59d950470448f8121514ac0799698ad232878f83c390f242e755615a19780cec0d4f2ae9831390c34061803c421168124c85a116dba1ac855963c6a1c3e871146af01ac81b0c0e270372d3aba6e61408075dc3a5c7afa051a07633078a81ed56fc0bc055c12ac0d55c839f01dcaadec2cb80ef3561a080088df42d835604ab0c894604a3812901cfe0efb03c10f8780a3405e003bb308259a6255874232156480ed884464334219a50cbc0cbf0339033fc134ea4a30291029bc0a4a08f76300a138008b0045a076da1dc112f40a66030d1306aac42138509c085f00297139250ee0c78568f08113876f4bd0876dd3ae43ae41782aae416c116de8aa7296d547d95caa14680bc006fa435901c44189c86187ac304704314a3ffc146e0a3e051f814841c9e0729074701ee40f7c0f7f43e103e3808fc04802846027989cda051a03c52b6e420e886e44372a1ac00d642d833561040042d823ffcaa8a8a9b02a701ca81cae0e9607cfa2d987c3c09e6028d01f290af85547449b024e88412ceb90ec514c507ff2e6882d8218a11ffe553345e302f1c0bc80c66063381cd01cd60ea70755018b81fccbe1e07dd215f26b34100508e08fff04f31536910d4086e0437810e00e38072803988399d0e7450406846139b40a3455052a8e8396d15f7415e15b4057c0b03b1ecc9a6215bb2013019a10cd2866a466b21978197e06610663019e419f40d0706a781a481a540d1606ad8133aa81c1280390e38ee0b60d4ef071db40b916de8aa7296d0d9c912dc54f403923409566d086d443580d9eaa7922879ac2c3ffca2968aafa04305b06a70839795a0286b206d50b6f0a04a8e475ac282dbd09e80aa7296d52d78513014400e48d0254393257b928e41b520a3552ea08b40a5e124d044e052384898200216c1089c0468445b01031435709ea11be84704384a385d1abc0d6606c3037d8090a8486059f023dd639816ba45209eef4359037d91bf60d66070bb4cc8200a11c11ffe54794447038dc1d1e0750075321d64081c0411047d142309cda501e6a45152801d34c0091f0aaf46178aa0e165e3081ac8c38415f02c0ecd310add90098803606684334a33590cbc0cbf0663019c80cec0679067d0353c19fe069c068b0356c099d522209401c871cf705b0431422dbd154e52da1b39213890be0063442f48e3606b0a514b4557850ec2b14100111be85b047ff9518d086c047a073321ce011cc4e6d29869082515ee2ac94334219a50cbc0cbf034c81a485d9c2dbe1ffe541c1e5d95078a8b28f7e558123dd908c804a083c5545268461515115ee3c64841315bb2013545087ff83faa9fad5131a894ce6d5f0f0fbe87ff83fa9e14d4c3484128afb07df01e31a83ec01b0222a19a10cbc0cbb067d01a001a2e0d1e0267058a0a85a852e0200216c109c084b805b7a15600818a1ab02b1217166a8c3d7d0c340c4e470fa1c410e228d5e035801ac81b0c0e27071781b94a62a1f6a6a081e621ffe3e1f0ea50400446fa3ffc15b4057c29fd2223c089008ef03a923abc080c435f673694c3480aa0e7a449d150206a083a1a088a86684335219780cc20679067d01a0019be04ce0234214e00a20097709c10fff29fa03fa81efc07e82736b950a99d10810a7d4508c29f5a1280390e530d43b54e6da9f4c20983f74264a3d9934c42b7640260b03a19a10cd2866a466b21978197e06610663032ec0ce40676033c833e81a0e0d0e06a781a480d2c0d3b068b0356ca7304e6d026714f289d623aee080285b0423214c401e34ad01435901b100dca0e2a29d5ad61409e8078845b7b3e99154e52da070fa1c49a4c404e068a5a35781acc0f0f44b7021180d5c06d00b3909978238218a10c528f0e56dbab8fd0b4205a402d2831ed090a863e0296018d10a98853205330249908b41e2211be847042d8218a10c528ffe07ff818040c0405b2062b0316ca61c879245db832bc08c853101582a1f995a0286b206bb81b101b2c06e5071501c60a6d8079e573aab6dd123e047102d082d580b480485459d84b5118f68ab70306014b170e4100508e08440026f14cfc1ed6861a27d32387d0e20871246af01ac01acc0dbb037401bc80da0534f02a12296c9c9284860242a169408c4049a450da10a843fc11c10c5285220523015311eac8a67029a03078090ac1c4063da11580c9485ec0d7d8b0e846fa14b8141c8542422d4ec8831423ff81ffe04d1298690825a614863103190315818b6508c0b03a3359198c0d1606ad832bca61c8464298801f995dd42d0143cf21ac80d880dc6037281be81c540718298a83dada464852e029105428314b47840c344fa669388e1f8513014428ebd3ac43b5424d8093c2db378c9420969832ac0908c940a60b608628696413ac4a0408765201311ecc9a6215bb28461006c088a86684334a33590cbc0cbf0663019c80cec0679067d0341c1a9e0cff034e034581ab604ce05b7a2a9ca5b436724271217c00c6885e91c6c0d61409e80ebf696b9478475f418a19c928531431f040042d8218a16ce484e268a5a17c0084a0b6f431a21824154e052404fba2e3c2b14237d0c508ffe07ff811901274529c423a018b018bc52ad4222b4ab00cd28cd643d3232fc198c51e10344834581ab607b14527832bc0a20052e0a8532920f3504004222a19a10cd2865e065f832ec1a4c0699033301a4879828aaf0206286ac260286322c0ec7b32698856ec804c06684334a33590cbc0cbf0663019c80cf20cfa06838353c0d240d1606ad81338a45884f605131493009e85253693eb49899c928531022747858314aca480f32861a1680a31390d640e1f436201b941c54071806af01b601b7609ea29338153114ce053420e20bb8463dc11c1150c0a56028621188242c10010b6086285b39213890be00b6f44bba18d10c1204250292027dd171e0b970ac508df4238218a10c52d24a426f149103d8414046b0a08df4238218a10c52b29203ccab4050d6406c406e301b940df40e2a29192148814ae0a56063da1215192c091f031a223dd167475f208e0854c5ba3016b9167c4b9d090b521a428081440a44a07a557750d6143ca412c40a501ef9430703078183421ca43590a81c6b0a1e665a021e66a3ae51fd452d948410a5051e102a621b950d642d010f61047043d021e950c341f051680a31390f2886b2070fb39250d880d5e024301b601b76048544f501188286410010b60862868f601e813e0a07945b3921389a296884702f80100816debef7431a22a9d0c7412c4a3c2214203d823ca9183c36724627a25b80e24a6b422b915ee470fa1c410e248d5e0358035980da206d40368518b829c029de8e3c16c50c5285e605e781fe41fec87a967368178013cc0790528b212c40a505e1a0800840142d823ff8a30a85b207df23fed1ed68f5642be11f7c2c0e85e004f3100980cd086694335257b90cbc0cbf03308387d0e2087114389232ec0ccc0678067f834ec1abc06b0035903598176e06ae036881b501c2c06d028c581e49a322040c420c01550105e964044bf0233c22b884a9106d0400420102abc096005624fd909ab8258878080a50514a44cda13409e7c18a10c52ce6d04f3143ad0af84d3123ef8581d2b7640260334219a50cbc0cbf065d833380ce40676033c833e81a5c0d4f067581a48099c5155212323db90f58b183079fad9c909c4896e02f8059f90c688534031f031ed1c4e8e2a46af01ac80d9c0dfb0a7a33688200344900818841802f014501a29632920795345283ca425ddb39410052bdc8e1f4389235781acc06ae0368020bd12fccda2080285b14787a1e212bdc8e1f4389235781acc061a0357036ec0df80700071381b40105e897e04630457113348a1b425a010a414cc0b8745d7ade6c78741005108c51110787a1e210bc015ee470fa1c491abc0d66035701b40105e896704cba25b812f436721e1d05e0055794429119c0465022c90b642b0c18a1155e04266876a233ca1e2891f0493216840b440634687e8ca496d3c16c109c48b6f456f01710154e05e902b4a16700b5c86fa435921ca846fa23dd8f0ab8c5097505b048d705618314a1e911ebe87e043c6285440a5004b10f01057ed2bdc8534070fa1c411abc06b003688389c0da804d008580c7b87ff03fdc0ff80e6f075701e040f880faa07ed83fb81fde0ffa67a2213449f5c076968599430ca13542d61ffc054402a4015282c0cd0164362228980a2006b203d523da91bf62ca62bf70afa28592d72829f50af8add90098a15c051aa02d040042d823ff80a1c0538027893cb81e76844543342197819f40680026701381084a0b6f4553815890b8ae1460b608ada02be0b5c90a345016429f056ec804c0aaf05b7a2a9c0ac485d859690ffe049b024e814fc0a7f0b17a19c90cbc0668283f940591ff48a360ed35042057d141c41d9e0ed603b081da01d8c0e3b03b303ae81cf60ec7457da49ca823141aca0d08e7603ad107887dfc1c800e8041e21ddd0401423834140a0a8882a0437010e0120e0484039b01cf11cb6d040451b02bec09e405e01f0aa611114ae4ebe83c443a447db83dde75cc100508e0844a044b01208120c0eab075bb00240bc0f3ee1cd60eaa07d3107007dd415f1564c16921d641ce89cda1c8a9d730d86a0528f9e03f92ae550bc0158a0df505b14314a2df80b800c77031e01cd81d564eb02c4d5027280f140a50e44b3361c8f43a461cb4e6c879b2d4103c74100508e0843826cb8724858f85619964075e82cb2b848200a10580e84b4df1d0f3d7d0fb3219d0f0d07fe45950fce87ff03ffc1fee07fc073783ab80f020f8703e201f501f540fda07ed83fb81fde07f46801d001a0131e138593876987ff016403f2c3ff89f6acfea454b02a5c9d8e8e2a435913fd513b409db053fcfec857d056ec804c0ffe0aa70af610fca8b1e1fd50769879db3c803c8c3ff89fae4fe4449b024e89fbc1da69fba367d9fc3154e9fa10ffe03b4a128083c53b361ffc0afa199b81da5094041e2841f0ffe02ec13f3d126c04a003b4a2bea7e042c795cfc3ff815f44fca449d029fe7dc43ff89f7a84ec04ed0276c1e768791677781f799e448b1e114e2af58fa643ff85214402615ec22c780ed2ccf520a987de87ff0aec01ff4cf44426893eb00ed284a00278c32487ff024e89e9c0f3b44ed013c67d2cb27c314c2be859b484454423019a10cbc0cfa0340034f8099c2cd107ff13de89e7c040147ff0159808800ddf037d038a8874c8afe456d02d1c0b5ccf7d470fa1c491abc0d66035701b40105e84b204cba25b809c084e1429885f18314a313d8ae0313a080284704314a3ff80acc0440165321bf11bf48dfb46ff235780d6006b2035a01f950d9c0da706ef01be01c0e071a036201b481c5443a646b38134015fc882f45a3812c80b5cc0d042cf02cf8106e0c7b4242a2659185c053604b71322c655c27789e8caca646fda1ac80d881606279eabf9a7a0ab07a79ec3ff880ba89db0f230ffe160f0afe50d64b08a168e2c27565322efc0df88dfa46fda35780d6006b206e381c681c5424b84535ac3687ff028ac144c051007fd21ea91ed485280533057ed0a9892f0594d0ffe20f1076987ff02a385760cec74713a38a90e2c8d5e035901ad01afc0d8e03670369c0d6206c6278201da5570422bd446f2100508e088be023001215105e848c928f0a2b021882be808028ffe058f08a71108c082f583982359116c0f6a4259025e8080285b144cba2659106e13c325d70ada02be13b815760cec74713a38a91abc06b206bf01ac49dc48431666f0ffe275d87698200a3ff857f286b20358837ec0e224ecd42188ccdc1ff4ac7b4423020bd1ffc2ca602590313d583e8a061ffc0769676243a496fa1d7c85158769829288f78314a1964196c31ee0acc0440057f237791bbe8d5e035901ab80d800ffe1fd307e5828cceb1842f010c051f28cbb432f0351c1aac9a1a13cc05b14314b39b116fe05e202f302f38179e075403bf01f040fa40fd603fc83eed7b66ce6f44ed0276c09dc0a7f02a0014e40a78053e079d21e410bc00ff6673c01f917f5486b2035c836a81b5c06e513a2210600aa84e7f452b026dd0a9884b1053301ea50f68a757559305660220064ad10ec04dc454301324274c10c051f28cbb432f019a00d0a069106a38355932cc178099843fda09a2fc0e080085b066e622518128e04a4025281cf80ee40eea03bc83bec0f040776671b89cec20c686b206bb81b101b2c06e5070b1394113b409db076daa4943b6534c49c9a40550f0b4e46271e03b6d09c088df429d014c16fb411c1090c049c0242a11190cd0865e0340138f09c743b6e524a27a20ed904de02702296e605418a110b6405503c2a9cec20c6a5660359035dc0dca0e1626fe83b6d13b44e09424e10ec8088894f10334219a519ac865e065f833180d000cff06ab8345809c284e045ef817c014b60a6f029c02fe90c68854c44d3854040bd0076c4322214a0181e3b7a20c6a5660359035dc0dca4dfd076db37d114fc0538027029370340411c108804b9e0242b2aed122e091a222fabb7d6d14237d0c50cddd452d829bc0a74053002988153111ee86724675219780cc80668034281aa892a4063443b6214a01dbc8c0f13ef08df4238213810d008681432f032fc0d140ce60354058bc11ee94f1048f81509090a8522957708df4314335c911ec051c051d014780e8c0f6f03dc01f000f8a08e704758317c1eeccda4442d8217808600432147ca32f9197e068126d62276813b60a7f02a0014f855883cae4e76256626d303cad524a2a5f0f1304e044b74ba09e23a29fc4e7610634359038589b16cd7366c601e25524a0f2b56164d958258814a04db416c10d0006990271255380adc0b6f45538af5c2b14f65c2d8535cd53b40789549283cad9af685e805fd22f7c09c486824683233180cc80698034a4d5082d82b0ad0cbc069905b7a2a9c5592931e15ad40550f9105b04314334890b680bc605e3817900bca0c66075383e989a9c3eea0800c7df26ac21978197606720b178581d0cd28cbf0349015c5155e4d51081906680222a24dc2c5e8ce6465f834be6a84155056b43ffc168c15ca9a88a8f9465da32f90cbc0cbf03488349c0ae28aba15ad273b04c30418d0d6406e5269781e7113b44d310271213850a74052e0222a19a10cbc067906931091c4bbc1a018fba1a06524a0f1f44ed934950a440a4602a621ea114d40a6b7cd1221644d52ee04b17c100511be847042d8b1fd50c3c497b25ce133051534055002a901d280f9c0fae040f8209816ec0f96666183cbd99e60485448f829a899e84cf5453f88b41117c05a5037a237ad1abc06b206bf115a511b68c962418222682a9cc785069b24e9047bca42a1da422fa416c11001b0c8d874362a1b191abc06b006b301ad01ade0d7e036601b381b4e0dc70384835d80dac0dea06d301c5899a88a6a0535821f899720f1766662276c10bc298849c9044002a63332510b64ccc63ff2ab4945a021fa96120f1744edc3b4846f2404113f604b663ff22fadb704276852153016080088df664521120089204780757932ae65c52e7d47f411c120c686b206bb81b101b2c06e006f781be81c540485663b0b0b264c411c110b6106352b301ac8090a8d7706cb01be81c544b9e2605211c10c528536024c831ed0b5c859e1d3706284314a34381a9e4c0a452d814d814ce0c7b43a2a18f80a222745141d0bdf09c304004238331b51f340404040781f29130c106364f701ac80d880485448f931e00888849c23e7162f8334331c4334ca494973c8a6a15c133101cfa41978197e0d26034927fe846fa18a198688b2f02cc016640fdc0474023b03ed998b44c4e03cd227685592c7d94334278a9156e4b4210bc0430147ca4019197c865e065f8418d0d220d2703590385a4e5c11c120c6a925035901b100dc006e506f781be8090a8a6a25cf21531570486ae46af035f80c528566045f0169411b685ae4324829691156168297a6290a260e83ef89852cc2d1492ca6f82382216c4acc4b9e090b2a3502382418d94de86b206bb81b101b2c06e50242b3029150d2e76980e84de2602a11c10c5290634359035dc0d880d96037d038a8090acc0a429b0126418f685ae42cf07e68220022f80b4b2e929808079e151ac3b4a601055394df416c10c5086000301011c120c6a925035901e490d880e160242a247c14d44b9e5cfa2216c5704852223d981ab91abc0d7e1564a509997ca85e80513888747ab4237d0cd086694a1321978197e05e80339033ac443a0bfa4b17823dd1eac8beb027e315a5121f080a13b409db25e7b28e65e6c1e61524a1e3208e0cbb6442d8a3e5198e8664069b855389456a9250831a95980d6404855509836580dca4b9d445f0169413348a86224a410aa5d9a553958581a6608e084402515a418d524a06b206bb81b101b2c06e50242a22f8973a85a505430126910fe8866224a0a84c4cd413993b9c22f9539d1f142a6411c108f80486256f2100111be85b045db01764960e4b62440b8223c0892074a07578201816de9063655da1a650d348d3643590216c57048867032f032fc0cc206b9036401b940d5c8668067781a140d020cfb02a62357814b606ce25b79252256141344524a095f026703a1913b404454270229e814fc096e04fb0cda03a2410010b60862965a5a2a680a9c0a9e07cd01f2993dc1063655da1ac810b606e5037d01531969a8caa02d722cf87cbd18890b431f820b60862842b301100962a86000301018c41f5c0fbe4831b2aed0d64085b15c12219c0d7206c80369036a81b8c06e5037d038a80d5c854c46af035f896420877258601e498f664b1923112f9a016ac0f56448f2289c148c089a09f904704314aa49409a04b19063da29b917b71b460c528caa02d722cf83f3416c116de8699469ba19780cc8066806638a3e5564c276813b629021e1d07ce257d8f1782d82148814ac0529029612bd895f48a9a03e703eb81e2e8b6f44eda90a8831a1ac80df40e2a94550400446fa18a10c52881704478112408f0074a075781d112a9c9063451381a651a6c86b2032f019841c5406850354831ed642613f208e0cabc43a512b5d091c052c25498629a55e8153120c6cabb443381ac8570486b90364037180df449480357235781afc08db65612a4941d368b3e253805ae82b30110010ee091e459f0e9b8ac506e5a4d64a8f8238216c50c5285660831a95980d640d770369036a81b5c0dc6037281be80e0a0e0f070b038a80a98ca04254d016b98c448b3f02460195011bc8bfa4360a2f791acc0b9e036810108314a32a818f6a4c5150991b3d818d1b1a20c686b2037d038aa4e7528a0130c1063435901b100da40daa06e301b940df40e0f070b038a894d80fb603e503ef89454054c6537aa4949408ab824357235781afc07da459f011500b5c88db4230b74683c62276c5215001a94c28f9a03f70ab250cd086694f1521978197e0d2603493d508200216c19454054c452d9295d1536054e24f7100982b14237d0b6086284314b28ec86008600030089314535807e6499022cf808a8065e02d7219c80cec05a10655023dd18f6c6c6449321ab908b00d5e06bf08db84ed0276e51bc1e49524a1e7a9456a925250221e6557048b3e022a01ab90b5c8d5e1ba3235f8b064a6f8787411c1939e18a610b604320238216c50c5285660831a1ac80da40daa06e301b940df40705070b038a893d48f9a07d581f29940c8a5602470245c0a5805ae446f231ed0d828ca706b302fe90da03c4117bd054c53f3211c15fd404d01ae1127e91236091602d73117d6b8cdd1a08e0862944dd226d917b60c7b4655016b90918445f446f2b0be4d74276813b60f2e5a820f16846faa3e519768cbe433021978197e0661033401a4419dc068106938339c19f649d307db023dd2b1289da04ed81e616a081e3208e0862964e592735091c9092212e16ba0a988a5b938308df431422cbc0b3005991e60a15c915740bdf1d1a0569846fa23dd2c5e25c764a9035f90d8284ce06af035980d5c06fc03680a9882020899a44b7126b83c883c3a6b8404b26e070401446fa16c515340a9f02a901f381f5c0f966482b0e6c08b04991547ca32f90cc08cbf0330833b819ce08f74b179244914bc092643e621686485d0c0113b409db053f815000a72053c029f03cbd1e2e8a5603e632449843a84610378a379d1abc06b4036c036e813d72492080285b142ec02fd817ee48fd42431253092b08a9a054f815480e9407ce07d703e59920a845824b010c0113b60f17452b01f310a98c21d4a3886e4846faa3e59240866043308339c11ee8a5e922514f4437e237f91abc06b4202fc95184ed84448238235f81b8e08de448b854c852d82a18928a874a4e7704541d3708a6021d091ea4a11241908b1250615349cee920e4920248aa10050b62c91621cd90c0113b409db053f815000a78053e139da2a7c0aa40f17648923cbd0f98c21d4378a379d1abc06b4036c036e8211e479107a3a9d110aa8bdd211bea8f9465f21981197e066106770339c2c5e491411ef0fae4e770f964e77092642d0c91182308f5e8200a16c54e768a9f02a901f31843a8b3e037924e1c2d741f3939dd1fd9080285b1454f815480f988454210ea8b9446dc100508e085b1539da2a68153e055002a901d280f9c0fae040f8209816f60f96644722a1891b2482d2180227681e5e8a6a03e6212151b0c8d874362235780d6006b206bf01b781bd40e1e036ca2d78238218a10c528566022001258090a8d864363235780d680d6f06bf0369c0de20e2e038b021d89150430044ed0276c0a80053c029f03cbd1e2e8a6b0533026ed0f989378063da3d79095204b10325216110c7c0f4743030226813f48685434321978197e0d4f0352488f8314218a510b628f9446f232ed0cc0865e03308351c0d5214f1023083d790a2207cc445590d041e5e8a6b09b8031ed0c94863e030304f2c31a411c10c50c83c422c121a510b628f9442f032ed0cc08cc7432f019840cc80d56067381aa41a6e3fa70a78822f8090a8d8646af01f311afc06f8046f222ac1e8ea4e463ff232580b48063442d7216721d5c11c10c50844021802276813b60540029c814f81e5e8f174230822f81ebc848546c32361d8ffc8d5e0358032580b480dc7037c035d80dac0dea02a6216b910fc0b1642940167013ae8c2707a3a25b80a108d0e4687a1978197e0d56034d01aa21d9c11c1905a430044ed83c5d906047fe0242a8b410b4a0deb435945698314a325818d5209a08e0885b0237235f91abc0d86037a2c8b846fa18a1860089da04ed829fc0a800f2f478ba1690162e86f446f5a35780d640d7e037c0a81d20d888db42d7214a0123e089a02ce03d1d8f0a08f743392339d19d4865e0330819901aac0d36035543b382002931c20643579f8b418a51b0c86c646af01ad01b8e071643172dcd0d89231329e947f243a51015475b411c10c52c7c8454d03e681f5607ca43ec217808fb046fd6382a24b8169e049922af8236d55ef1ee60ae08d264693a1978197e066806734015898f88878238211f00c52c5b345ab11c290c528a86065511a013f34401919cc865e065f81a441a4e9ffa8f7887ce202a87f1829b018a50d7206d206d5038a809a00c7b45ed992ba3d6a3eb880aa3fee20c6c5b403590313d1c54456718f70685434321978197e06720334c4c2a386a276813b604ee053f815000a72053c029f115ac080285b1638822a7c0aa0055205bb03e590fb28f174797b1de88f208a6a05359163d497086b28c6b08a76429047063c6211f08bc517be0c52c58f63bea31a83aa6871143592dd583142ab250cd08669432f032fc1a9e0ceb723124b84359037ad168416848eee05a58b1f04704314a11f014ac476f463501948397c313a08e0862963a59157c8d14054c46272313d1b8e86e4437323739184e060606af01ac01acc06b4071381b501c2e0df71183831ed11b6863e05ed830681134091605fd23d1d13768bdf025484985e2551c710c7c0bdb23a221c410d6006f28c690c4e4627a309c0c0c0c1a07a3b1cd10d6406c40372838584d828bfa442d82f7c5858f12a08e086c006cf8162808dc88db442d82268122c472205fd21c290d6006d404dda12a413f4a16a0d0d0bdf04e70f12922b8865e025492609503a72f80d640c4e4627a1b001bcc0e1b02c51087411b688a7184d4055079fad410793d1be41f2c40550fc14708432946faa2af91a288d24313a20c686b2037001b941bde06fa0715115502d7411c1090a958a0d8945b4189d456e22c7a12188ad604704314b18cd16ac46ad03ec8418d0d640d77036201b481b540dae06e301b940e0a0e0f070b038a88d7a0c7b4296093140a98c6c64357235781afc06ce2367a216c848caffb05ed8dd1909a00461232609ba82d8a11b92020899a42308dd194a2489ce05cf0bfa82d8aae0854262a6204cd2dd198976097f09ef8bfa8238216c50c5285660635032a8194e054c45fd2245c14ac0bde612322e7810b62912202105b14314a15988d348c6a03290329c189c87104388a72f90d6006b2052b01c101c2c0bfa45ef22dda2da51a088abe468a0627216288d2488db422a07cc82382162811b6891702a62371d1abc06fc79850629470fa1c451abc06b2071381b9454e831ee150c464b80ab05b14314b19ac18f69cbe0713a1c511c548c4e4627a35780d6006b206d381c240dc421ca430d02f68173e227d6e8d0bdb2332a1ac80e220c4f460ba1ca86e30383c1c2c071805fd2192918340c172329031391c3ea11906af0dd19897606d806dd8118413d4286a08e0861802c5017e1574c2126448b08db8200a16c50c528a9f02a9118d50d640e2a038c031ed8c72885e147ca10c00cc086610673858bd27cc72c40c948bdb1f818f1786f3108743e6410050b62c5ba454f815400aa40b7605bd81f658bc445ef452d82a188c4486b203889187c627c18a50df40e2a460708df4314a1b001b3e06d9036e037981bd60e1b210e917e40b5c86f846fb235781acc070607138385c18f6863e032282fe90bf089ce04cd2216c162e84580a97a18a1126e167f61d9019a10c68865e02d1165b823821230167e08db446f23099211e09fe4264012c6232418a555c24569463da1ac81c4e8de6070d81c441abc421d0627a371e2e8c18a518d445c022e7816b90df286fa46fba1ac00d6406b40379038680e220dce210e8313d0a988529184d04704246012380a988dc74372a37391abc06b2035a0389c0d80071106fb88c1c46dc18a5194c0c4e470fa35780de82c5a8b661063435901be80b5c8b3e1f9f4364080304014314b16b08b22c59a465310d90627416c50c528b3f02d721be10df48df646af01ac81acc06fc03888385c189c8c4f43228305c2d3a2fea8b2c05ae437c2f31837d411c1091c054c46e3af318372c18a52a0831ee08e0848546c321b110d8c8d5e035901ad00d780d7e037c0387c1bf6071622b78418d08028629440f81f65189c8c4f62b92194818f6858a030603068115e236e0c5285ae432319d0a19014f48238211f08a7285e003eca73b837d042282d7418a5191c060c060d01531115e86e443580d7a8314a35f90d8086c246af01ac80d680e27037283898559a31ee0b62862942b3115204626231f06272313d0c8c0c7b42d021858afe411c10c528566045d812584604054c484523139189e8649030b0168180ce0c1e14b544d046af035bc1afc0da706df8371c0dec06f8070f9137089ea10634359035dc1b2c06d2071501340546a05b14314a159889fc05ae628b23139189e8646157b231ed0b4088bb030b101bcafe411c11e7ec24642689142508bc049607b721531264405280b178de703d6418a50acc044010ba8abdc10fe0876024d22a180a6c1329137504704314a2d3c0932092e063da153114ae2ae9848d07d94797a313d0b4a04704314a15980b5c8646157b2168108bc0496060f02c181ebc854c47a3a296911bc8a1e02688216c2644162f6d5106294535015310b4a05ae43249134d0fb288be55ed2bce14928a8d612341ab80d740d860364836680de806fc03831130589882b821509aa628200b12082d8c58bcb03c169625d418a50dca0e1602a6219205fd512a42d8c16c50c52c48662469124420c686b206f781be80e0a0e1602d7312a13ac28536064782fe9175417e2080285b14314a15980880108a4635016818928087f0417a12691154045e046f2130980fe05b805f302f785fd410051176042a0935040142d8a1100104d12260b62844004330ae0910fe0b7b0a2e04c28200a16c58900ab8242a8015491684100508e0862942b30266988be8d9e46cfa1b410d6006b206b3037b80dca06fa036081c480b5c846e445d812580a98864902d0222a8160c082f462787d986cf8418d13348f17442dbf039489099a8200a16c51ffc04a2025302538129e0e7e077381dd01dd60ef6077b83bf81dfe078147838207808240b770777214648872885b04f3058b10d9c86d046af035981b0c06c102372237908e088be09310485a1faa13b013b409db03b723b698802441a45351109022b88bf605fb813a51b5685a506af016b91ade0da70a1684dc823821b391b3e8d5e0359036ac1c4e06e509470ba05131411c18816115c4367236791b3e8d5e035801ac81b0c06d41093241b1090a891a21b5044005fb02fdc459c8a5604dba369d1abc06ba06d5960d837c21be50df48d5e035801ac81b5606d406cf8457117ec0bf74b5d0629548510ed00f0c85e004f3045710d9c8d9e46cfa1b411abc06b00359035981b560e27036a01c100dca06fa070b01c48189e8c4e430310f4c0b5c8652063da1914191c09b71f818eda8314218a50acc059c0323031ed192c0c2f0328832980ee284e905fd215310edc85e805ef2148809a20528076fa28786d5085410b17a19c919d4865e0332035580d550b6a2a9d0c02875618d21a9e86aa432f019900cd00cea521705a5838905b046078149071ce191284b3082608e0c2160c530ffe21cb10dd51dee0f9e03f603f6d0fe005197e3f04ee02190a4282886430087210ffe03ba01ee81f0c07c447c7c379821904e38804c15b02122a581d0a700512050f819a10cd2865e065f832ec0cf20cfa0340034781a9e0666033601a480d3d097e0a3209e6801907965a82078a82d8b0d850b8205c2028c83f397f54c36b43590169484d411c17f5486b20362137e8200a17800c4ca31f51812213e03b5092c86bd09267e061d0608e0862947ff0fd7c86840faa028c90d3d0d6406c4037d038a816bc8b5f42d2909987ff402a823821bf11bf6a31346af01ac81afc06f803620237916bc915d16bf433584cb09da523b431f4276027681ffc4335213283ced0fca851915fca1ac9fd54100508e085b1454f815400aa407cc4f77a1be10df28d5e0358036180de806f2116810874242c3ff81f540ffa428cc05582f007d987ff10c6d1f5c42651fef0ffe218b03e580fbcbf604e770ffe218923e9884ca3fba84d04304218390098573e95b00b03a19a90cc20d2a07ff8b1f87ff01ee084c63e1e1ffc430043dc109947c3c16c15214402615cfa4c810cbc0cbb066d019c80cec0d0703510353c0d58162f0a788581d0cd2866a466b232fc0cc20cc60333019b019d60686034901a580d3806a5068b10ae90a700511061f030fc84ed0b560c8818d211be88f7524b22b38244c100111be85b043142103108b8055402b12856416de88f76162020d90b98890f02f490af42b5410010b608628420c81724721e0ad6431a22b6c0adc1942080088df42d8218a11ffe42832150823dd08a042a3020621550106c8b6f42e482e580ad88621459da321c0c540542452f0c2b8557880742b1410010b60a98a446fa16c10c50855405b7b0a40106c890f0487015b10a8485e902e40423031a4100111be85b04314210640b920b961c87815b10c42863442440326c2a14100111be85b0613c023dd529a040c42aa0227c106c895e16df05b0613aa2abc96cc10010b60840c57c6215504eae0b6f427a0117012bc060810aca29bc4fbc3ff80f9c0fda428ca73b9f818f1b83e430811146c04f284b3424d212d8100158d81032155e12d82c0704704314a17780bb83e1c4842837ed16bc8b5f435901b101c550846848884d184610ffe1e1d8fef828c85816117c2abc2b8cfc0c793c56c163d5006c83a68a7e029c029dc0a2404454334219a50cbc0cbf065d833e80d000d1e06a7819980cd8069e1ed90133a00a410050b628ffe210da2a7c0aa0055207d522798788686b206f3037ac0f98c21d023828b4029ae78fa167c04540b090ffe210281f953dde92a37f5506c4037d038a816bc8b5f4fcda1264fce43ff809d809da0831a3ced0d64afe6788686b206fd81c460fdc2798fd0c1f147e061e2611be8470448f824b811ee88db429294f082d8a313d189cc1e720f802d7916bebc2e4713a35780e125a820c5286f846fb235781acc0e27070b831ed0c8a2ffa0c528652032882d79201017fa080285b147ff02b688380855002a8815480f740f9e07d383ea91f5e0826057dc1d182003017a008c2798088007cc4a6b22d1c499c06f846af01ae81bb406f402bc28b4021f411c10c528d860713901782d8a18a51ffc415342e102ffc180c0c07031c818e818ec0758078301f180fac0fde03fc031ac0ff88afb057d1059913b40f3e483804d0c0a32047060bb30640090a9338437c235780d5c2b820200a15980df086fa46af01ac81bac0dda03600159411bc88a682f304014238215981b0c8d87436221b151abc06b00359035981afc06f806ed81ac40dd80b5f55c10159411bc848c09c3222a8105e887a021605798238305b4090a8d864362235780d640d7e0358a2bd823830570457a88db4357212301abc4dee82ac07fe428c9056110b6136146af0361882b6046e499d06c087e72fea9254703127efa85117f450a36031324ce8388c3ff880500ff703ab01e000f020f8703e201f501fb40fdb07f703fbc807c8af7202e105001ff48a36812b061e028c904241ffc413460838418d0d6406c4037d03ff881881f9608e085b14314a3ff846262a351fe301e450fca84f105a38fea90d6406c406cb01be81c540e3602d722cf80b3c0485463da14d809348576021e021ec1956861c061b02e1d12cc410a55c121ab91abe8d5e035801b381b3604c2132f407f08dd0ffe2083213c6064503c48194847047ff01f95168e04601fd5211b90d640d7e4362036580df40d5e02d722cf80b3c04854eb0810f024d43ff810b62b824433813280d5c8d5f4358a35780d6006b206b7835f81b4e06f8070381b280d8806d21fe301e450fcac0d9206208db823822d1c0b5c848c0a168121581a084d0443da44782d8a18a50acc09b6426e219249e143ff8818a0791551abfc694880d7ea060c0bb823822d1c117cb65608e08ffe03f2a2d1c117c2d987f55040142d8a18a508dc8d7e46bfa1b051abc06b006b301ab81b3406d1036c036ec1c4e06d4036803818105e84b204cb22e980bc28b9a204ba137809a004c244dba2a180a500a5704f5031ed0c3814321ffc404f1e770ffe07fd23ff880e2a8f9465da1981198e865e0330819900cd00cfe03488339c1a3e0d37203801e452b12100f4292bc408200a35f90d828d5e06b301ab80da0082f425910108200a1c49463e8d66042babaca02ea13c602ac10050df88dfe46af01ad01afc0d6715c13fa382d8a8c08189e8c1b05c3a37f96b7086b406b3ab8284b7b81b87ff402987ff013b013b409db079da1e450a33013e7a56af3a3ee8357e7f4c846106bf24c0c50dc18a51ffc056603f2a2d1c7f5486b206cb0375c0ddc24b842b28aee118d405741223906c9c9c8c468812014641ffc2b8203f2a100508e094d6437c21be91abc06b206c301b0008dc88de445501150105e88bb090b3faa0fcb3f030f230afb1fafc01083462346d0cbc06610339019a9647c510c131cac7d04b78b4ec20041a450d24865e065f819c80cd2162f088b04005c250b2282064b1f569dc146413cc16261fcc241d11b8ebf190dcb0ffe075722bec74d43ff87f8c07da47dd83efc1ddc0f9607db8396c1eee07de5fb0093147f5489e6035901ae40d8806c8037d038a87fdc8a7e053bbd049fee235f90d828d5e06b301ab80da02b82157f0a988088c87984334219a52a8e865e065f81495e7fc237d08e0aafe0223219a10cd2865e065f819c819d63fc80242a247c0b4a08be047ba16b911b6852502ce14f0917b0115046dc18a10c528ffe057d81ff01cde078103e203ea81fb60fef03f2a2d1c0a323faa435901be81c5405ae42ce0167818f68c960443a46e50cd08bd6032f33d8835881b01fd343ff9f84c1d29e31c1005457aab82539d136211bd05b14314a301c0c0807b645a38118416bc858c508d06f88b133f91872f21c990e488b470230822adfc3cfc7c2812fc32080284704225022581d348e7b45a38128011b693c116bd0e9a473da2d1c09400b5e428c81be92780f18613cc3f720763a3eec1f7e0f9607db8396c1eee04a0139d9fa18200a16c57ebabf2502a8015440e580f9e07d383ebc1d8c93fd025005530499c3cbe7ec0bf5d428c8ec6828c8ec78b02a146475d416c50c52bf404603018100c740c76073b016e81f9c8ed645a3812800a320b5e437c21be50df48d5e035801ac80d5c0d86037401bc80d8022bd4e1522cf8a81cf0ec7e72bf3a028c81d840eccfc560a3238ee080284705f928fc9910de04390242038ed2c7604a004f302d1c0af08b5e42bd2156417d4108545df134c9f8fbf1583b0a279809400b47083a248c05af4574d0ecc86f8437d2279809400d5e03590418d0df853d227fa14090abf255300a9404a00b0321d7929e85a5a13cc05190a7a1fa1873722bec72d43ff80eac8afb0e990b271cf508df43142aec07ca8851c053b829e814de052505230149815f4fbc60cd2866a465f819840cd80cdf74b504464334219a50cd4865e065f8198419760672033b034781a4c069906a7819980d240696066f8346c1a540d3b7db707e878530ffe07ff8fa987d828b2e039881d401dec07be03e701fa11fac0fda47ef01fc51f6c87a65e652f94415f6051802f40502427fa3e1c1e323e1b8314218d1192c05b05f5d81591718c3ff81ffe086a071b838f81c9e0e560398039991cd40e6e439c839dd1cb48afb039722ca82812147809fe8f870a61c100111be85b05f500fa25086cb8c6080088df47ff03ffc111c088f022401c701cfc0e8e03a503a7c0ea4875403ab21d601d6c87444234014601cf4859602503ddf87ff0f2347d04bcca5ea8017a8176eae7e11be862847ff823dd0c6885a204932f9cc573ebe77059dbe7587ff02a9c5dbc16c1287815b21ffe0b1f420023ffc08b20466059d810310aa8083644d3056c8200a11c10c52856602200128078321063463da1ac80d7206c4036401215167e08a7048f221dd107c0837549d0afa1f1c21639f284f8e83f8c3ffc43088fff1f1d0f9107c928b261ccd0fff059303df87852893a42f90400446fa3ffc111e044803a9216581cf4893a09f2046987ff871183f44100111be8ffe07ff8f779111c088f0224023b811de0478038e039f81d1c074a074f81d490ea8075643ac02018080c0472075b2f8480e988afb09febe158ac005b18314a530d29cc85fc4323018389fa414680bc009e62e173de70223219a10cd2866a432f032fc0cc20679067d01a000d320678067f81a4819be0d1b1ef1814680bc009e61ef7af7a50b608468429c014407be20b6f44bb8bb39154e38e2138d05b05e030b6f84cf08718134e84b05ef4a2898234439e90940b792126c093a073d228d9eefc16c155928669465fbc7d82f03c7b82d8a18a51ffc0fff1edfa3018180e0639039c81f181fbc05ba063581ff11fd687fe4add8f3bc0acc0fbf457d814680bc009e6031321c410e2286b0035901c101c2c43961ffc0fff1ed9239a80f820fd607f7a3f9d2b763cef07dda2bede1dc9cf05fd410050b628ffe07ff8f671094c094e071f01c800e800ee703ba03bd81dee0efa43c0a1e192b763cef028d0178028328502080088df42d82f64110d62ac94334219a50cbc0cbf034c833fd4b7c10050b628ffe07ff8f5c10aa00551039603a5c0f7007ba03e703e780fa08faa45bb01f652b763cef7af704640e439df587cb22bec0c528566028d0854413cc3c640e88a775426b477361ffc0fff1eb022cb81ef607e947eda1fc92b763cef07dba2bec2ba6851a04f3170a956587e29e952f4e8088c86684334a19a90cbc0cbf0330832ec1a3c0699067f81a481a363cb47a9508df431422cbc0b32056a455bbcc182d8a3ff81ffe3d40439881d400f7c07e847ed2f4d43f8cf4f50bc03c695ae50ffe03e4885447fd424d812743d3203f881f214c443ed90bbc05dc428f0ffe02f0039bc1d5c07c403b4a28d8498ab29a7a2c87280398856ec531004464334219a50cd4865e065f8198419760d1e067f81a481a363cb4788109e6028d3cfc8200a11c11ffc0fff1e7ca1128112c0482074781d401d4c8eae475ba56ec79de0e9a457d8f3ec088c86684334a1978197e0d1e067f81a49e2045c28b8ec24d81274f1621ffc0fff1e6c81fd90fe207c803e483fe92b763ce75564aa4740cd2866a465f8198419fe0d1b796907e0457d84ff428123ce1449b15888223219a10cd2865e065f834780d2405642b233c7a5e58011190cd08669433521978197e0661065d834780d320cff03490346de5ec237d0c508b2f02cc8ad78359035781bf607110713a31d846fa18a10b3005990ae13cb41e2023ffc0f7c07e847db22bec0a3409e63ef304005e588f1a02064f1642d84237d0c508fff049b024e80a743c89451b814781efcab02451b0f2141e56bc8404f307e8515f60f765564a19a10cd2866a432f032fc0cc20cbb033c81a000d320cff068d8138178ba3c6812ef0668432f01a64288681c2531087be03b2a28d9e3dc13c15e7416c1559286684334a1978197e0699067f8f0e05b7c27995e743ff81f0e0fda16b9256ec2b6004464334219a50cd4865e065f819841a3c0cff03490346c788085b0455782dbd780c4b620a90f1120f7007ce2c5f0401423821128112c236e080085b0425c0103177e82dbe1cf68a36046da35f90d8086c246af01ac80d680e27037d0389816bebc2e16bd062846a781ab10b74237d11ec842e2580854a2fd10470437d1f9385cf10109d7285b082d8a2df81e7484f02c4d09e62c4d06b20362160682f5025584d5c2ff90bfc85e805ef826ad138c84a904b7115c8314a3139189e865243970a2b6cb50ffe07ff83f9c0fe88feb073383a981df40f7f03e801fa47752850e053b8f039df4ce5bc314c389d1c548d5e035901b380d622b8208082266912ce04b46e833c04457d056ec088c8669465f833fc44f685b042f52cf0857d056ec088c86684334a19a90cbc0cbf0330832ec1a3c0cff03490346c77e4a27b42f5012b84d5c10010818bad204d5a16c116de930f455382abc2b143ffc1e3c84f21de603ffc1e6ebbdf1c9c2d4111454ae621ffe05e00a7a21fd90df88dfe4288828ac144e0d5e035a03d991d9c8f4f43670359c12f404b115c10996826f0eea8776e8afa0add811150cd48661068d87ecc158e8fff02f0053d10fec8dfb451581ac81d9c86c41bcf393b8314a3ffc7270ab98432c0196814560c7b4767238a96e7886b20358ab829dd43a619dd3a2be8addc100111be85b043142e97909bc3a7d5da12ee0116de85ea05c782e38088486684334a1978197e0672033b019e41a9e06ac067f8e7e1135689be04df829ec0a4a0526047ba18d17704857c02d10514dd81c2be9c28c4b3467f4ed6c15f408df4222a514c0cd08669466b21978197e0cc6033901a001a3c0d4f0336033ac0cf00cff03490355c1a2c3b5f02b20ed9876ca23de0a4aea360b60853002a12138109a4143e16df08df567b8ea90272023de11be8a76057d0111528a606684334a33590cbc0cbf0663019c80d000d4f0336033ac0cf00cff03490355c1a2c3aa4047ba4e41755aeaca0b60ba811d67aec850a4a3b2f4221219a10cd2865e065f832ec1a3c0d2606a7833fc0d240afa1d7fbae58221218a10cd08669466b21978197e0cc606a7833fc1a2c054244df014c5d414100111be86285d78a15f0088a95e80334219a519ac865e065f833180ce40676033c834981a9e06ac067f81a481a2c08f742980ebfc0a848526031a217c00b44092643282211c0a0825de14f63ad204d5a89ed080085b04314212b8172e040c42b62109418fe39120c6905b05d71a29ec088486684334a1978197e0d1e067f81a4815f40b6f4987943f857d0237d088a86684334a33590cbc0cbf0663019c80d2c0d16047ba14c00a8485261d68a17a913dc3ffc167646e611be8afa0222a19a10cd28cd6432f032fc198c067203400353c0cd80ceb033c033fc0d24069606ab83458754808f7429804e4109c0baad1d590150909a454260c508c97031a22f5818fe46e60b60862842f8018d116de8bd6029302a9c7506150a0800862842928ea542a0205424244a14c40c688bd604d5a770c0c888419027d045182d8218a114ec09c6464b818d116de8bd64cb705641d42229d80c5089c6464b818d117ac0b3a2373154b0c510c7f0ad924a30c6905b045b7a255828e0263e1ffe0f1e42790e9840c528fff057d0e625088aab98432c019680cd0866a463da19780cc20e2a465d8346c0d6406b106fd853d06e78ab82076722c79582c17607270954e57310fff079ba13c015f4e96608a411a21ffe1e031cfa8aec00fecba041cc4a18a109a213d50223219a10cd28cd6428d01978197e0cc6065d819c80cec0679067d0341c1a1c0d1e06930353c19fe0692068b02678494606345d1aa29ed0e0ce8c9d19c17a05fd493f02d84100111beba225d14015090a4a08f742d102499108e25da08008628452f8327873f28425097339a704f388705080088df42d82148814de0525047ba1688124cba1105732109016dea38d202b040042d8218a11ffe0c9a05b7a1418471a0f6642062299808b239f41d9d05d81ca8211190cd08669432f032fc19f40cff04cf0e7e113dce44c314416c10b8a0b8f09a9154e73db2b9d435901b100dca379e0a990614052f8506831423ffc72fa39881cc4a1344088c86684334a19a919ac865e065f81984198c0cbb0339019d819f40d070687034781a9e0cff034901a580d4206a5068b0267829e224a3031a23258734039a607b322998738607dc42b2017d9cccc18a51ffe39a707a7ae6d81d9cab9d435901b100dca0e2a1bcf0ab4c63dc237d735805424292823dd0b440926422c84055471a89ee0c508a6f064d88718182c1886148c87060c280a5f0283218850a8489ef13cf0fff028c828b8145e0ece47b32e4d47a7c3ffc727a858e058f03b39573a86b20362038586f3c273b05fd217a013548ad742928b3b9ca739508314a3ffc0a920658032d031ed1c54b93d435902c78573a3b3a1ffe393d458f03b3958f40629428c8ae750d6406c407150de787276396d432c0196863dc18a172a084464334219a519ac865e065f833180cf20cfa0683834381a9e0cff068b0267829e224a3031a212e908008614052f81509148c09e705072211d0bcc3ffc72703c7a1ffe05e00a7a21fd91bf686b20362011150cd48661068d87ecc158e8b1e07672de780a32e4ee158e8aa744f7058e4e7710322c5f32ef188f0fff1a8f39179a840ece846fa19a10cd2866a466b21978197e06610663019c81a1c0d4f06758337c1a2c14f11c8ea22d808d0844e047ba29780a8489ee0a0b06285b312d45d14be044e1c87863487ff8e4341e6e89866a090c9f15cd0628464b8193057342ce8149c12261ffe04de1c6201f710af815bb0ad8018a1088a86684334a19a919ac865e065f81984198c0672033b019e419f4068006a7833fc0d24069c068d83458099c38e11c63a237d71cc8530047ba2ce844f685e94cb505e916df04e24fd9850ec421c856e0ac50628429c0d9c909c49fb302f8018d144f685e902002237d0c50a10e42b622b7816740641047bae32c124c88470281097784b78261c591c21ab0b9906344298817c027143ffc15b438704291015180a500a5707a7a2be82b760fff0ad8011150cd08669466b21978197e0cc6067d01a001a0e0d1e06a781a481a2c04ce02b20e2690a700a26051387ecc1d9c87f65c28a17a06efa0bfa470b21ac842f8418e080286295c2a217a070fe8d5e03670369c0e120bfa45ff22fa827e88576063da38a91c5689661bfc21ac81acc115c435883698085004d01775882f8314218a51c4e0c7b464b018d10c8005e9063f084393bc8054242aa014b809e8831e15f415bb1c22856c0088a86684334a1978197e0d1e034901a580ac81fb307ff8e1450bd00bfa4384a1c291abc06b0036881ae00da804d00c95a12194d2c16c1088a91ae0334219a50cbc0cbf068f01a480ac82b5a12de2ac944c7219a10a70434617d40be70a0201001080285b15c0f82e1d6cca86fc46fda37f90aec0d5e035901ad01b4e06d206b381340136e89ba4254820f8105e8846164a810310aa80fff1bfc2ae0809620ece47a7a24e8113c2171088d381a46af02598701ad70a2886263a0d9c0da70200a25986b84915c49f2a26dd085008370268220bd20b61b4a0802862947ff81ab80da20e270268031ed136e86d446d521ac00d640d9e06ff845710850082f441d81745183e3f1a1ffe09861a9083cdd13b4373c1bb80df910b880966026621b391b3e8d5e035901bf01c4e0e161483056ed13dc100508e085b14314a3ffc6f28373d076721464133486ce46cf2367d0da08d5e035801ac81acc06ae06c301b440dc206fc03800389c0e3206b8036a01b941bbe0e16036081340170eb79e1bd922f9818f68a5705ed842c10a9889ba4c95a12c8122c047c0417a11b1117e29ba08e085b14314a2fe90bfc8bdb063dade816f46054c452b012150b540cab45d5ac708314a32980ab22ebe0acc04400afd0470449db742850f36a88314218a517be0be60271231ed0a62aaba1ffe093a029d058bd1d9c8ce6433a21464197e0cc604cd21a041a7e067e03672367d099c0d5e03590389c1bbe0e161bbe22f7c271418a50acc044005fd217f917b60c7b464b015f91ffc0ada02f884e284b70dd990a74162f4673219d1197e0cc60340819f8867411c10c528fff1b9e83b390a32374944b302f686b84901042a302a1814ac0a5703672367d6dba8d5e0359036180d920e27070b0121518f68bfa422f0329c24d43ffc6b8c36fd6dc504704314a1264195429ba127c1216080285b14358837edb7fc1191b94410050b6286294547015240cb0065a1ae1031ed1c4e8e2a46af01ac80d9c06b106fd8266913368b8742602f5082d8adbd914b60a8605438d7086dfa370404cd21b391b3e8d5e035901bf01c4e0ddf070b02e1d6e1605660220011150cd0865e067d01a00099c04e245efa2748314a2f9c17f48bdb063da32a80ab2b1c212dcd9ca080285b1435701bf0105e84c0170f0fff057b815f00fb8966f1b328d9c04cd43ffc6d2e854502940295c1e9e8a261b7322bdc0af807dc4b3782669133689661b32b67087ff8db1d12dc36ca07b3214b9b3941b380e12224c1337040142d8a1598088005b804b302f68133686ce46cf235780d600d9a036881ae00da804c24268020691634d7190b8813bf088d062947ff826690d9c8d9f46af01ac80db00dbb037e0389c1c2c09ea063dadac517b40bfa45f5019440fb88a171b540f6682d8a3ffc170eb69807b32daa00fb8b5db1b2c87f68222a19a10cd28cd6432f032fc198c0cfa03400353c0d240d1606ad813386a5894f16b0b0c37142f047047ff8da090a1c051005130d7081ecc8f4f5ae3012c42cfc899a5aa3212280d9c8d9e46af01ac00da206d421170fff1ad881f716c9607f6457d056ec088a86684335219780cc20b1e0aa7032ec1a36ac16088a90d10cd105b142b3058ec0bfc870946af037580df8056505c3a2eb82bcc16c517ce1f7727e90668466b2d45d0cbc0cc605238353c1a2c14f10a8505b045f3817f915ee15bb05b7a2a9c163c154e0f050ced0158e88d6422d2b228238216c51ffe051a1ae10d76d6b8c0f665afca35781ade0d9703670369c1b8e070903860387c1336854c4259012c41e9eb61c4243012286c500b8745f38175817f48c4e4312a2f6c0b22309a1bf6b5b84359021180da4351702680111513748af705ed84fd02ff4100508e085b142b3011000942892a1b0282e1d1bf48dfb5adc21ac00d64085a06ed81b481bae04d002b2864ad15ec85fa0af1040145f3813002df68bfa4417a357d0d6286b0035901c681c5463f60802847042d8a15980d5c0d860368837581bb406fc026801594170e8be705d70130015ec882f42590266d1b3c8d9f435801ac80da806e504db215310914092a090b05b14314a26690d9c8d9f4b37a35780d6406fc03800389c0e320e1605c3a2f9c17f48bdb0c7ea31ed15ce0652175f05b144bf825f86b702e1e12cc0bda04cda1b391b3c8d5e035801b440da804d0136f0401437e237f91abc06b403670359cb2ec237d0b60862847ff82b680af815bb0222a19a10cd28cd6432f032fc198c0672033c833e80d000d4f03490355c1a2c0d5b02670d5b80fec851a1abc023dd090c358507b32d51912dc04e04537829d80a621501031a22dbd0bd2064442e5056c831423ff81ffe052e1a962138909c08c970657a31f818fe04b810d5856c82b3011000a6004e2427022f7c12dc099a46cfa1ac913b4100508e08fff0a788d4b01ecc8a2e1aa9a25b81334b5464367236791b3e8d5e035801ac80d5c06d1036a01b9409a0054c4245026d912ee84b22d0108df42d8218a109c08a6f0298014c411ee863445b7a54040bd20c0e0c89047042d8a18a5133486ce46cf2367d1abc06b00359036180da20dbb037e0389c0dca04854268015313560892705ed82f6814368c7b461b8b878314214b809c485424270217c00970063450d58321c190c15b21ffe04de1a82214380a340a2e028c81fd91d9c893a6a1108df4334219a90cbc0661065d819c819be1015447ba2278e67416c513ae8bfa425f2dbf857d02c78086233b44539062947ff8d37d57308cba032c019681fcc0fea07330399c0ea40ea603be03df81efe0f9f03f401fa418f68e274715235780d6406ce11520a9951d9c885b049d028ac15f40b1e114e22118676896823c010401423823ffc68f03336422502258090204820483039fc1d2c0ea6475501d64081c0411047d023f9a64c16c50bfcb44f17fd04401a4822a1814ae34b4442d810c468ae8e7b4359011b11aee0daa0372838581c540d7e53be08a0c1abc087e3c6d062942200d2901cf6b47b5a0c81ac81d6e8d770369036b80dca0e16071502c984312d2560c5284401a4988a0c164e08db46bf21b011abc06b2035d01b441b560e270372821f855a431ee1c2c86b20360348c9a45a1ac80d80347b459388db8314a1598088006b906bb81b941c2c0e2a043b0153145060a6b043f031ed5b788bdb44f90440035b010d1a2bc100508e08fff049b015100a8c34644437021bc1c7e0e570733a1ce85af604a01141838ed1cb6857c0218b34187ff8d13510b6345b075303dfc0fd233a502188ece82500d14068aa84311cf70d9f06fd96629532a1ac80d881606421887618218876685ed017d05c3c3ffc6886877a07cd81fa51fae0fdf19ba2128068321d9a1ffe343e43a801ef8684e1fa208e08fff1a17a3b980f720f7f43e103e3808fc0480025001d8515f433370e2c07c987ff8d0a8684a8e7f1a13877c87ff822380ea4b3a51a08b3e0823823ffc682e8e96075323aa80eb208fa047f012801cf6b418457d33378e2c0eb787ff8ce9467c8b41107bf03e7da0645819674c06c443590cd9d532c16c50c528fff07f303fa81ccc0ece457d0cf2515b405f6043d0ce913c008a2b058f012c84538b3b444bd045710d9c8d9f4b37a35780d640aeb037e0389c0e320e160b008bfa82d8a18a517b60bda0b45831ed170e8c36175f0fff19f0039981efccf5e2c0c8d864362235780d6406ce06fd8cd4d532c353c31a43ffc15f433c819ada1ac81b3e0dfb1532acd4c2c0c0fe607f503e7c1d9cb33766df0fff056d0ce981fcc0fea07cf83b3967488a2b058f08a71108c1e0042590ced10a02097a08ae2573d28361b3a1ffe0f665874222d811ac866e4338a19780cc8069906a7835382a9c32ef57012dd1428b093b5b05062947ff8ce550d6406c4070b038a866b6960602fb01fd917f48bdb063da16a16eac10051b3e0dfb1532ace11109c33674f00217d80964083704cba8a05097c04e405ed060cc5fd43ffc66a6160603ee217d866f884b204b3276c8200a265d4502897b05ed0780117f488375af70fff03f4a1fc909401c870ecd335b43590367c1bf62a6551520cd9d9aac12c48ae4100508e08440024a0213810fc9e00435d212c8106e0d5e06d3b34682b3011000d880ddf1148258182bf4cd4c2c0ccd121b0c8d8746af01ac00dac334904cba8a0512f60bda367905b144b301320af848a0517b426ee1ffe07f650d72f4f823823ffc1cce8e6b047d823fc09400e3b599b8716039e42c795944100508e08fff02200cba910d4086e0437810e0120e0484038e038fc0e500e5703988399d1cd6073a040d810405b7886b2035b0367c1bf6070203888598910b60434457d0cc280e7885960627218600b628b8744b302f6809b88da749dda31d82d82cbfd14fe162f4add819c90cbc068c17c6a2ab83530cbea5f2885b045570cbe90b8886b60b6286295140a2e1d099005f405d7a30d809d48dab53ae06d682d8218a10c28063446070b6f87ff8cb6d573a86b2037281be820e832e043f4a2c9d5cacbfa95fe62ffb55c12bf3c6ff411c10c52b2c8451f028fc0a42107446e3a1b910dca8d5e035801ac81b5606d406cf8a995279e1a973c0104704314a3ffc6524859a059b01cc01d3e077a07cd81fa51fae0fdf031b01d9912740afa02188cabd1b3e86b2037d0ae550b1c2b282c7905b057ebaca8d14560b1e114e221183c0084b204cba25e862d21eca0fe48b2602d721be10df286fa46fb235780d6006b206b3036ac0e0806b603888385c562c1f8a1ffe2fea442d8bfcc15f43286449d03b3964fc861e17e7216403b243ffc64f2075c076721d880ed40ecf193e03b5d164cbdce0c3c2fce42c72b288200216c11ffe320a44a30251c094a071e039f01dc80ef2077c477d81e0864ca077042880c99861101e16163cc942080285b144bd0299822b884b204b307801109c1e3646af0371c0e12054c426c8135809b42dbc45fd21ac80be84ec211be85011908a1168645486b2036c81b7013d6322b191903b795e6008f743392339919d4865e065f819900d0a0d0f0355011150c508539029e0141913ee8614642504014294012c413fc8997420e025ecf004c88046fc237d5ff686fc437f235781acc0db6036d027ac559286684335219780cc20672066f823dd11aeaf30044d03b790a5004b113fd0c9606078634846b219b919be865e0330834380cd48682080088df42b301100627686fc46fd237ed0dfc8dfe46af01ac00d640d66035a0371c1bbc06f80384835d80d9406d6036f01b101c542290436d0359c6396057e58c68c78c63aa840a021b011e80e6808e61769088682002237d102e088f022403a9c1d5e07454288011a163ae8b1e60e7163417b98eb695810c7351f3407ea03f70ae04602c2f730fe331426395045a602705f65eb1228318c3a1638163c310057b983fec6306318d07b72c694635c8458022d0b0b008008401446fa11c1197606720206223dd083004860f0021215109cac8e110c866857402197814bc0676033c834380d44b6ee080288df442302abc116c082f4259020dc132ea12644b70247c14d405a50213215310b5c8ccf4291014a00b380cbf03d6275f10d64100508802dbe5068a1188109e21fa62ec308803f02c6050a200a26602b040158b122118155e082f42590265d12dc097a1593a22d87b7410050b608a2b18b183ee81f7c30c94423020bd0964099744bd03d7d116c08d64337278290cbc0aa753d12b3418b0278598a74100108029e15432f032ec08188886420c019a93c00866104bd8213c19be216d16df0235d113c1e82080088df465d819c80818888643352198419be08d6446ba116914fc100111be85b047ff82a6c0a9c0a9e624d0400446fa16c11ffe2ffb435901ac40d6c06d906df037fc0e040711188822a6c0a9c0a9e039501d241ede0f9a07cfac44514560b1e02b0a1a311a34868e432f032fc198c06720349019c011ac88d7422c0b6f80f5c845a175d88f7984407d887ff8c30c61fa310018840c4150fd0b0c71f6d0fff07332c31c72d4c3e91456051005130c34d0c1c1638163c2f7342e90fff03a92c31c3a641005421630d54423020bd0964083b04cba8a0512f40bda02e8a181861b2b0e8586383ee81f7cadfe1ffe0fe607f503d99116c08d64337219c50cbc0664034c8353c1a9c154e0a788c4787ff8c34c0fec8c1b1f8d30ce1868ac31c61101f821ffe07f650d72f6587ff8c325618e0fe607f5229c87dd03ef914e410050acc05f6057db01182d8218a11ffe3091183a22f180bc80734075383f9961248a2b058f08c58566830934b3fa19a10cd2866a432f032fc0cc20cbb03490ac150ab82b5a080088df584da1978197606720206223dd0aa8089b056b2235d29b01a4a11be8fff033701a441a5608d7456ba243c59dcad0c5634c2203fd416c10c508fff0300018040c040fea584383fed164cbd9614560b1e159a08a7460340f6b583d8111544ee054010bca4d78311419a10cd4865e0330885e50d4a0a760c452b8160db066e433821978198c069903471e1387ff886c00802af7303f8839dc0f900eb6180d03db90a20305b4423020bd0964228142e20b0b180943f3d60ae845a15b92ac982002100511be85b1581ba12f812f604c805c3a20bd0b880bda020c020ec0ba2840c4303018441976866043d6219780cc20668067781a1419ce044544af823dd0a78044e13f504004200a237d08e085b148ae212c812cc04b10f0022e1d44bc87ac4214817d0175e8c36053509dcc090a8486047ba19c919ce865e0330819940cc02f3e0819097a05330bcfc8ae42c9875b42c983f8c1eb13c043dba0b42249a53d016c24506963b0384a1c291abc06b006eb01b500aca30040f0022138085215e6080284b2041b8265d450284be05ed0595109c813721c2c2fa042fa012f817f4915c45ed81369503c18a50d9c8d9f46af01ac81b5606fc0713838597f0418a554ca86b206d7038581c542fd74367235780df82fa042fa012f817f48bdb08362a81d18f68a6a55f1040144cd2266d2cc4897b0259037f9105e86b41acf2f6b057d0a4940eb82f05442d81d800eca0e7a071d01d880ed40ecf0763a3b5d5e0aaf99157f010010802af9445578be71453886b2055b836b80dca0e2a1491286841bfc840c435a010601ace21804417a213841a20ebf4b3fa19a14eae865e06a794f186d501b941c2c0e2a54d706b1036c836f97cac1444144e0ebf4f010ebe97c3822190cd0866a432f019840d320d1b103105b08200232ec0d32040c4aa720cb820021005155e229c515702adc4300882f427b0213c13d422bf075fa87b10cbc0cbb06a78103129e227572cff061e17b28bdac5edcabce5e850fff07672bd995cdc3ffc428a05f617ac23b390d64ae7608c82f4217a7a17d85eb086b206fd81c444394a31d45ed0389d24a82fea0c528e16071502fe917b60c7b4836221ed576c12c8417c159808802b9b4359037ec0e2221ca518ea389d1abc0dde0384815f8aec489cc5e0a885b5e5d096644bd041802aa02278106c84a942d104004334219a90cbc0661065d8337c2c0410325bec237e148e044e4573040150608ba345dd42f00435901b945b6eadd742d081694106e106c50b42295c0962054c452d81d9112742f0707778b7cc11be87e11788211e411beaede44750ac085dbc87da43d8259fd08b4092643342197833b41440144c1e825d1a099a44cda25ec09647802080285b146fd81c4454caa1ca4627a3139463a8b9f05ed0305c1c4e915c56c78357812f60bfa46d38780109ca083709b92d01435901c604336adb742d282d5820d88a5705ed81830325425ec43f4100111be846402188b9d515f42ecd4205010d80e6808e61564a19a5197e0692157da2a9d4fc418a55d748f975680a1ac81b5406e5070b038a81c6c2db753c3a16900df88c7b46af018301c3e313e121e15aa5d4a0400446faba34559286684334a1978197e0cbb033901998081888f7420c0155011361e00441b225ec0952265e080288460f00212c85d1a099b48ae220dc5bae86b206fd81c4445028c4f462728c7517b40c170713ab63c1abc0bfa46d38139426e41b391b3c8d9f46af01ac00d6406fc071381c640da806e5070b2787824c24b882002237d0cd0866a432f0198419760672066f8103142b423de080085b047ff02be85cca8a9b02a702d981e2c89db0223219a90cc20d1b069d82edc2b14b9000b60ae5b07dd03ef80f1889db0223256ec2878509a080088df42d8218a11ffc2e3f570d018080b64079244ed811193c0606684335219780cc20cbb0339034ec081888f745db815500a4a05624557224b839c0100111be85b05717a10d80e6807215564a19a10cd2865e065f81a640d240b6f455393f6846fab89513b604454334219780ce408f74292888591454237d08e0ad91435901b105b6e85a50242a1219617415b10bd0192a080088df4238216c10c50840205578ab250cd08669432f032fc0ce40cfa14f3233ac0cf00cff047ba1790090c099e16ff83c695a0286b203622df582d82276c284c852504d3a17240ad004b0422704898992844596eb048582ce05ae82002237d111e04480224810180e98857c16f2210c45bc6046843a0a337d13b64c5a579c39ea524a20c1073d21d1508d0866e466fa19780cc2066a0223214e5161484990b4ab6de0c528e2a071b0b6d063dc2d682c0c86c44b4b21ac81bf653d20b6286284314a24990b440634431f031ed17d60cab461b02fe917b42e1e3c0409ea457f22690c53092642d12d938250071603b0c38d849708a6b061715e582a2015180a90093f02500716016ae0ebb473d858190bc01916383104704493216840f32ad985a0304704314a1b100d900e2a16c82abb4090a8b56114d0c7b835901b100df40485459f05ae84bb030a82844b40478d4abb525c418a50e12870a470ba35780d600d660713837b80dcc0df6163c8c7b85ed21ca8238224f8212a8a924506a19c0c490ec756ba075e8384a1c291abc06b00f1b21b5017b44f9615f605f63e8b0ffe07ff83fdc0ff80e6e073781d581d5c078107c381f100fa80faa07ed03f6c1fdc0fef03fa23fe90a34040047ff0b36909d8054a0add8b25408189683169d213c40f22acef456d0ab250cd28cbf0349016c11ffc05660220013c4594c8791437e215501abc0dde037c02dbd15fc05ea05afa16702b64b254206410011ffc098604ef813c41e768791564a8103159deaac94334219a50cbc0cbf0339019d80cf2068006a781ab019fe06920b17886ac11be85b043142b42011ee85301687018d10be005a204e32249916de897742f5012b80a0809ab453d865082d822f580a4c09ab42570b6f82d205ae831423ff80fcaad0143590b3f9192cb3e60b62a1ca42dc2acb8314a1b100df40e2a12570c7b831a22ce9523c16c10c5085f0031a22dbd0bd2052605c789ab82d82155059c404464b17a19c90ce8865e066301a440d2016280a1e0ad68334219a9598c065e03308345c1a3605580ac5040047ff0b1ec1e7689da164a810312d062cc04b03236190d8886c646af01ac80d680e1f06fd81c58594c8c760b6086684334a1978197e0d1e577b2cb1456d2cbd822d08f787ff0159808802cb4565321bf11abc0dde037c2c9787ff015980880b26e1ffc07de42aa04e890b382ca316530b08d168e06b2037d05ae82d8a2efc17762e1e0df88d5e037c02d1c2d74313d189c860c06178c7b9611a1ac81bbe06fa057f07bbc3f2c32ed0cc0865e0330819a019ce162f088d053802620516886748b40242c18a10aa805625641a13890be0056e433508df49d1258a0279208364487845082d824a3c4c7c1379635481c0222c18a50acc0a6b0329018580a9885ae5565829582d0415981bac0dda02b28af6825e04be0263416c5130c2c3045df82eec170e86fc46fd237ed1bfc8d5e035801ac80d680dc7037c01b580e3406c40369038a81ace16060b418100108028ffe15d92afe555fc2c3803c8a267c13b604464334219a50cbc0cbf065d8353c0d24040c420c01550105eaa4d44bd821e815d413aa586c8a6b5773062942a62295c18f6940802d3225f957f2c2a86af0d7e847ba19c90cbc066855932c1442c70b078584686b2071b0af515fcc3ff80e2221ca4627a306c3f2c58191b0c86c44363235780d6406b4070f837ec0e2c8c7657ae2c074b03236190d8886c646af01ac80d680e1f06fd81c582d068c760802abf2456d05a0c473eabf9435901ac41b3e22ae10e5220bd12cc097b132f0566022001b101bbe06fa071502bf95d943ff80fbc968315ecaafb10ab8af2a080285b142b0a8e7d57ba86b203588367c0e2222ae0417a313d12f6099745cfa1ca82b30375c0ddc0565577920a80fd98ac7868da19840cd4ab26168e24b845f7829ad12fc12800b2c10634359038a8498a932a1ffc2bc54553886ad45002ede0b6085614346234690cbc0cbf068f01a640d2458ca155c239f55dc02d1d25c418a518d40bef02d3041b110f62bda08e0abab0c530ffe07ff8515c57301fd20da0266a16be8b5e4fcda29a814d6405e1afc86c246af01ad00df80e270713231d8563a869456341ac45704a9961bbe0e1607152b9187ff832e8196e1fda08e0862942cd02cd82d7418a51ffe0566022003dfc0fd2057e1148017f917fc85f405f584e8cc2743ffc164e1fda20a61006163c78ae29e2311a080285b04423020bd1074115c5140a25e80b880f5f445b02359277a19ba080084014220019a10cd4865e0330832ec0cf20d07034c8337c08188468420c02278086889e704bd810a4132eab5a10e501fe95ab416c5173e04b4062787ac82d8216c516de897610ca8171043940b8747b7217d018742ebe19be86714330819900cd40d4e0222a1500311410010b60862842b0a155008188cbe4663a32fc0cc80d27069b85539178e05e40ae30401442302abc105e883a08ae225b812f42b27445b03d9c1ed61e2a559308d64213219b90cbc333a14d49116080088df434621a390cbc0cc6065d819c80ce0040c447ba226c46bc313d189c840142d8a159808802acb460d817d00bac228145fd220e817bc89ae021a2213827541001158e9f4c414108df447b01d811274842e5592962f4966866882d821ce0277cab26135e4a3a520010060acc0d7e037b01be01c3e08db42d72313d160c16820da40dae037283859569418a51afc0dbf070f8236d189e84fe06470a5a956c815310dc88dce435801ad029b80df70b5d04704314a19240a5805ae483b04858295054c85f5829ac53808bfa4960854c8627a32382a6416c51bf65a8e110e8a7f110d0b2707ff816487e343ff81ffe056602200aadc0fe887d0078f2a9950d640ddf02bf09ced14843ff854682ab143dc03e1d554e1e265524aaad472b2744831f06349532a1ac80d8806fa1552a1c85498a14f4524b08df42382a3e5197c8660465f8198419dc0ce7047ba247c090aa5c746bf21b051abc0d66035701bf15364100511be8ffe073703ea80f22906143302198419ce08f7448f8a9f50d6406b10360011b911bc84600417a22a83f2c11c10acc044003620377c0df4106c4242a2bf89c5414b02a6411b946260d7e4360a35781acc06ae03682a6282d8a53d04ef82e1e1ffe0e6603a92a3583588367c1bf6040142d8a53d0b344237d0c508ffe1523214781c9c074603dc03e1d11d61006432f09e99095223a9036209cec5426266e0c50a4b842d7232580b38063445eb056c87ff0a8d0546a8e560737293144e762a060831a95981cee86b21509838a81334a31d44bda302948ea8f98238216c50c528ffe07ff81d280ea48756526289cec20c6a5660359035dc1b2c06d206d701b941c2c0e2a12892a84c1336899a45cf02fe917d609ce04e7831ed0a98a447029604858200a11c10d9c86d046af035980d5c06c1115ea2379117c0460266f06e5418b0400446fa102810d60436039a01ce011cc08ea53ef065e065f8a7990d240ab710871e2492628418d524a06b20390a35dc0da40dae03728385813b629da442d894490b88a79e0d322dbe53c8a7321a4c0d2e492d05b047ff82ae816de8699432f033f80d220d2b12519e218443a19a10cd29e2a432f032fc1a4c0d2e067f8925949460ab73c4908de4230136282d823ff816de869a465f8349c1a5e0d3f02b8215c5492c85a20be50beb053589d6948daa4d40b60862854d4218000c02060203180316c52569063549281ac80da40dae04cf8a1790a820a7e0b17a5854310ca520531229885349210e3c43040042d8216c5498a1063549281ac80da40dae126e8267c51f215bb14c6210084922851105b7a1e210b880a6604bd02e1d0be813a6080085b054a6040c8268a9808b17a19c919ce865e0330819a00cc028f9110f05b04831a1ac80d88296e453d058bd0ce48ce7433a219780cc20cc6067f034d80cfc099e0a1e09aa926e8100111be84704314211110cd08669432f032fc19b40672033b033e80d320d4f067f8267849460634464b092e10b4205a50242a121811ee853204932a5340818845c4288a94b82d829ce85b7c10010804043049b505b0431422f18178e05e402f28a4941e3ea91d143aaa3e40cbc06720693058bc0ae2a2994557829dd26d4276c09dc0a7f02a0014e40a78053e14958a4a9524a3c7e524a1e4a4e8884004201010c049b4a4c50831a1ac81b5406e5070b038a81c6c9e1e1976a90f0cc1056602200931420c686b206ef838581c54057e2d1b06d0484d88de86af06ae832f019840cd00ce70b178444869ba56ed0cc80cc751f30fff057b815f029ee1f72428a283851ed046e420e08db913122a1814d6192b42fd27738200221780860103211be862847ff02618498a1fa14831a2bdc0d6406c40369036a81b5c06e5070b038a80e300e3613c38267c519c8b2f02cc016640ef207ea03f7031781f6c954e434ca1a690cbc0cbf03488349c1a7e056a42f90157056fca3300bb2a31e0e7c0772077d81e084f8a1dda11be847042d8216c50c5086295454214700a3c07c003e281e2516de89db034ca197819fc09aa42f402fe90be80beb05c3a92e118f685a505ab012150a58064a460f87bc8200216c15132074c07dd01e311f7c0e5a05b7a276c1a6e95bb43320217808604f32512a2893439a01ce13fcc3a9c1d5ea0ae11be85b0431423ffc50e28b6705e302f1c0bc805e5031703c7d13b62875432f019c80cec0d2606970353c2c5e057242b8a1111168c84910249015700cd2931d42b30668067f0111114f426aa0b6086285415a18000c020602062d81e4913b6285e42a0829f82c5e8672432f019a01a8e088742b00622846fa3ff849ba04444334219a50cbc0cbf0667033e81a4c0d3e067f826780be428401421a2178155e20ad457321684092224b84213229ac12dc4a3a0800840c421823be853b8289c0a2209aa47ab23dad0bd00a66443b0f6f07cd01f441f5607ca42be056280d880daa0372838581c540e3602002237d08e086284314a2618498a278713ffa2058102e04490477010180e8289db0aa721a650d348d36432f032fc0cc20cfe033d0343c19f606a904bb0267849460634464b092e118f685a50242a14b00a988a5b053301d150a2206140a0d27c54ff3040042d822a6c0a9c0a9e49e50400446fa9f9d08140436047501c8513b6154e434ca1a690cbc0cbf03340349c1a5e0887455f249693ec210010b608a9b02a702a781e2c89db1277224dc2c5e8ce6465f8349c1a5e925a4f8c865e0334035584f9e962f4673a19841a6c553a0888888644ed815000a72053c029f0216c086096aa0d32553a080088df42d8218a1128c04a4038f01db113b627a2455f09e990cbc067206930353c2c5e04444334a32fc19fe09a75251813510a4a063442f4023dd17f485a205ef8ae68334033f808888a7a134f08df43142221d206406684334a1978197e0d4f0356033fc29e209a75251813510a440a6f0292818d10bd0054c447ba2fe914cc05a205ef842bc3b8416c50c52a77c05c3a17d017f48bdb063da41b114d605a94e6d062945ed0259817f48beb063da295c0a9884e621b5062946c321b191abc06b4038481c593ac410050b6286294358837ec0e04082f45c3a13040ab405f404eba2ebd1b5686d6461b035780d600709038a054145fd416c10c5086684334a19a90cbc0cbf033081a641a9e069c035282dbd2a9c095e0304017314c0c18860c2818d2080085b05395a197819760699020629cd05b7c4c8c831c9314a7a42178155e0aa70aa720ca861b0cab909e0eda87ff82178155e0aa70443219a90cc20d1b069524a68200a16c50cd006850348834ac1a8e0d561343a15400aa40fa707d7820981e2e85190200216c10c50862944432216c10bc040c465f219810cc48cc7465f81984198c0664033d0343c1a4e0d3f035481a101a6e097605b7a2a9c4da685d802f001f654dca86b206bb836b80dca06fa071501c604d340621430301720181c060803e6215b10c688f474f77a1670192c052805fb8192863dc3ff80d800deb02372116008c20f5e428421415184e061404f3a2c590be4060802d082b990abc311e4d5e07d95359a9b210d6406c00388811b9189c845806138508836201b941c2c26c142d28946d185c92e208e0a12648362121512340bdb048b0153117f488de44e701b0513348d660da104f407af2847408c25b0a08e085b047ff855384d2086b206bb81b101b5c06e5037d038a84d34062142e4030380ad8859c059da16b9090c45920c50844006138946c20d8887e031f083440c6886141ebd06c006cf823791336889a0254812c41e8e860813f505194cb3040042d8216c50c50862947ff01031197c86604663a32fc0cc206640693834fc0d520d3705b7a55380b8806080623a18850abc0c27030a017c80c688ae6431f017a40b42064442ce016b90df08d5e037e0389c0e320b87463da17d0655c2ce8154e15b24b5885d812e002ef80bc00bba12628100508e08886442d898e50d6406b10360011b911bc88be0230020bd114c08aa021001078090a8d8646af0369c4c760fce29e905b14aef062982002237d08e085b042d8a18a10c5286b90362036a81b5c06e5037d097c4170e85e605e702f3c0f208ff6442f01031197c86604663a32fc0cc2066406770339c0d520d3705b7a2a9c4c0808f74243064ad090a8a8602940169409d287a942d7225e80c10059c03da218850ad8861402f4863482382247c090a8a5602a6226e9136e8a66048d812a4096207b442d721ea50b42060804fba2499140c188608008401446fa11c10b62862942b303018180e0604128d82178090a840c4243032f90cc08cbf0330833b819ce08f752e3a35f91afe8d5e035801ba40de806e80379068bd0b420926422c02c69156c881a02ab03f39167c0454161d047042372237908b0048c0493216842d7410050b6284a604a70253c1db492c045fb02fdc110c885b0b1621b391b3c8d5e0358036ac0da804e9454309b784432216c4acc257e12628418d0d640d770369036b80dca0e16128b096710cc20ce74b3504004330257f8200216c10b62a58742dd0217808188cbe433021989198e8cbf0330833180cc80cee033d0343c1a8c95ae080085b052892171016de8d3743320331c10bc1032080085b042d8a2ddc10bc040c465f219810cc48cc7465f81984198c06640677019e81a1e0d46067381aa40d080d3704bb095805b7c36190d888d5e035901b382c58418e08e0a550477f81e101db4962c46cfa1b410d640d660360811b911bc88be0242a24590934237d08e085b14314218a5498a10634359035dc0da40dae037281be81c2c251612892301c0c080b7a07932946c090a8486052b023dd0a988a6603db2949908b009264284214150b4205a206152279d0b5c86344304016700bd2191208dc8d7e4360a35781acc06e9037a01b401634899a44bd8ab6845f0169408dc858c508d0d7e82d8a18a50bcc0bce17f505b145c3a17d04a108bfa44cfa26bc09b0054c453521268220017d0097c04e942752266914d4087e4368211801acc06c142eb130f05b7a17a826a410010b60a4dd020622a6c0a9c0a9e49dd056a456b216700bd08f62088886684334a1978197e0d2606970353c0d241047492d0400454d039581e2e89db0218010311976865e033404448200216c149228a9a072b01ee01f4c0fae078ba276c088c95bb472f0b4702fb02bec266a85de463aa3024230231f90f68cbb82430485823821bf11bf6a3135254a35780d6408be0433835f80d880485445308de8238218a50d8806fa0715016b918f68b3f0845229a8242c11c11ffc04860242a92a03f2c9284200c16940b3c16ba0ac485614aa70b1f829302f584d5437f9462686b402300359c417c4ff425c2567a15f60b4709fe84b84a77418a11ffe057042b8a19385a34100111be85b0523da102810d60436039a01ce00e42888644ed819a10cd2865e065f81a6419fe069205b7a17a826161352080085b043142842c47ec86021232216d0178c05e5078fa276c088c86684334a1978197e0cbb0683833fc081889e744ad04d4920d88e7d48440eda1228a53d10df88dfb46af01ac81ade0d8e037c01c240d880e2a1184891102cfe1e32428a078c4831a1ac80d7206c4036401be81c5424442cff0a6a045f0169424d4100111be847042d8218a50acc04400334219a50cbc0cbf065d819c81a0e069910d581998081889e745b7a106012bc0877041b22268113e0f1a447ba247c090a8b3e048f216b90a58425e13b6228a4223229180cd089e7432f0d078200216c10c508ffe054d81538153c0eeb03ea23c5913b604464334219a519ac865e065f833181a0e0d2606a781a481a2c04f444f3a8438148c0634452f8150929e2064c064b81f6115be05e0113987ca8200216c11ffc23d2454d81538153c0eeb03ea23c5913b604464334219a50cd4865e065f819841a4c0692068d82b590ad485e802ce08f6d0bb0158a428a07ca4ac501be81c2c05ae45fd2168417be2b7e080085b0431428ef9178c05e402f283c7d13b604464334219a50cbc0cbf065d833fc0d24040c426a2106856b48e7d47760eda4755040042d82276c3eb404464334219a50cbc0cbf065d833e819fe040c44cf08e3416de8f0711d321ac81bf614f420c706b9036201b200dca06fa0715038d91c5c10010b608ffe07fb81e4513b61f5a022322dbd0cd08669432f032fc19760cfa067f81031133c05ea025704d484c308de514d405a502a6216b9458a052208452221917d60cab430e019a1184e22e3032f08b683c4411c10c528485424308d590a44053c02a6229ac18f68b3f020021598088023640af4010311e348418022a021dc48f410010acc04400523011190cd0865e065d8103108300877048f21150114e1e96080085b0431428c34466a89db1145211190c020f070334219a54626065e065f853d019760679067d0343819fe040c44bb02678134e895a04d523d590bd0221d452d829980a0c3dae0802862942b3011001db423130a7a03c69167c045402d72236d0b4806c1463da35980a5806d0048f221dd107c086713370e26506a230282d8a18a5189c8c4f430c030b837542e1e1a3686610335167f837e237f91abc06b406bf0359d15ec116008c222e3117b0f1a857d84b84a7bc18a5189c858a061704d382d7410051c3e87124713235781acc06b4035701b400d84082f443390518200a18a50acc0440059f011500b5c85a402c4031ed0a58091e443ba20fc10ce0584446f21bc90d6035fe0b60862844ed88a29088c860107b5a19a10cbc06790687025d8507c236d162e8b1a44558169013d422bf187708be02d28b178238215980880048546c3235781ade0da7043b04dc848f822dd3c2c336a0cf20d0e04bb050584bd0299850b4100542ea105208dd135e42f308d74a6209f6846fa32ed0cc0865e0330819b819ce08d7422708f78200216c1083004b2020628a05198e85c40332034dc5b7c10050d620d9f06fd8414cb314226c47bc16407e3c16403f348a253e8e553a0a58247a0b60862844ed88a29088a8bc602f2819a524ee26aa0c528e160715017f917fc8beb2a0b21bc0b6105b0505402dbd154e0ac74f200d1b82fb02bec2ff489fc2d8c197869d4367c1bf68442136e84e617f505b047ff83f981fd42dbe0a72111a1bbe0e1602bf05fe8314a17d815f6170a05afa17f91c2c93af435901918a2a436a81b5c06e5071508989150c0a6b2ce3062944eb283302a6430b8655c10050b628d9f06fd8418c170e966242fa012f8132e84b20f00221383c6c8d5e06e381c240a9884da17f52246473581ce80e44a1c644170400431423ff81ffe2145110b088391f5c0c56062d81e491f7c89db0557811150cd08669466b21978197e0cc6065d833e819fe0d1606ad81031133c09aa44d3a32bc0bd0095a02a123d5914b6221d435901c444394860e189f06294372838581c54054c45fd214a8dab416c10c508bc602f283c7d13b609aa4a6304459105a87181e2e882a435a16c208e0862942e2087180f188aaf10e521ac80d7206c4036401b940df40705070b038a843a205ae42d281690090a8c7b4243014b00a988a5b053301e2143d6865e0334167f82002237d0acc0440065d819c80cf20d0e10bca103111ee89760613810600a0a8c4e443b8116008b40e1f448f25b091d768d5e022a01bc057fc18a52860211905fd2313d17d6064618f705b146fd81c442d762e1e13b605ea0223219a1436a19a60b608fff07f303fa81e3c89db0add8111916de86684334a17a80cbc0cbf067d033fc133c26aa43088b2607ffa17a8fa38b6f867308f78200216c119760699020622aa85b7c16c1154e0ab70557a19e8f0b0cbb8222a14e4282c82a05b7c2ca83bc44c8c388c1be90ccc843831a42d7916be904045351f9b8314234380d440a0f4282a326c615418d10bd20b3a0ad9089e106d054c452b8c7b82fb02bec2016970b496293af8b1a07f687ff83d993c043d3e1c761e00475f225ed0b6c3ffc0b283b3a0b223f1a0cf20d0e3c1705f6057d8aef8433046e87ff81fd9428a1f82106c8669465f8666832806348258859f914d485a2197e06692cff1e0044bd8265d1b3c8d9f435801ac80da806e5070b041b117b60a57108f90b0844d846882d8218a1124c85a2056d8843815ac8bc60c6905b147ff81780177c0bba03fb23adc0e7807d903f022e1d15f6502615f605f609fe85fe8f0107bf43d843ffc1df492c0457d8eee8200a16c50c5284a604a70253c0f0c85e004cba1b391b3c86d046af01ac01acc0e27036a01c48189c8c2e063da295c858436a80dca0e16083622f6c14ae09ba45fd213982a64309c0c3405061ebd0d5e0de905b1470fa1c451abc06b2037e03858170e85f417f50b87425f0997831422b590c8415aa11be862847ff03ffc146e051c051d028ec0a3c0728074781dc81dce0f6f03dc03dec1efc87c003e083e1d0f8a07c60473823ac18b40c5f065d07e100ec084a00fd2a2bdc15f60f76503a213b013b409db0277015000a7c0f2b43c4a1464418007c842cb01780419020c107ad278580cf20d0e03511e0c835a021980d8411ba0c52897a05330153113ae8a5736ad05540443241b82b142abd061c19e00d0c793a0a988a6a20d90fff10551e158f011f0587ff03ffc413e8aaf105d282ccaa7416c11ffc0fff105601589154e0b6f434d232fc1a4e0d2f069f82d18968c3ffd054c3ffc0d18865e06971e10820021a651a6e865e033201a30198e0ac742aa040c9046a15503e8e154e0f0b033680cf20d0e0351022dc12ec207d428281a911eb48cbf0f0107c843d0c1001200c840c432f032f9198e8d47065f8199019b6067a0687835181a6e08b70aa7016c116de8976028283d6918561e020310a18203d0c780c409a1ee9503420618334a19a92b948cbf033081a4819ee12f8131f05b04557811150cd0865e034c8553896cc16c11ffe1f5a098e21550088c8669465f82dbd0ccc066c034301a480d2c069e059d815b10bd405c90f181fd3828702798405a8a27028881e851eb4a0350fad0784d0b1c07bc4230822ac11b68d7e4360a35781acc06ae037e01b4029e81ea0263905b04557811150cd09e2a432f018800d324b660f9085960fd70178020c686b2070b038a81c6c200e100e22abc0ac284454334219780d327ece401e0f2b4222a19a10cd2865e065f81a00200c86920271215503fbe158609bc80323fa21f5a3ffd131b066d019e41a1c06a20222a22dc12ec0c2a0335214240cc20f5a43441fe18222a19a10cd2866a432f032fc0cc20cda033c81a001a1c0d2e0351040190ccc066c034901a200aa81fdb02b1222dc18541fdf027103cad12ec050907ad2145909ec7c1617be056e05fd217a056b416c115761fd2427022dbd12ee8b8f050f0114041b43ffcf08416c1155e04454334219a50cbc0cbf0340034b80d320cff0fd9815893f8207894a2109a787ff878410c5284e04271212e017be0f5a45fd22f6c18f68c2f029a01690655c46b82d8417a0159e0bfa45ef85718fd423ffc088a866a4330834a858fc16c13eb411ae3ccd09e60593814643f401f9908e10bba05df042143dde1ef21954405e21148b4f25af1063482ea1ac80df40b5f4fc80b5e85afa2d792080849905a7908a8314a178020c6905d4359029a80df40e1605afa4b1c5af411903e860f76457d87de10a1c0a2b03e4227980bc0163409fe970b857d1f7385ed82e1d25de2ffa0d601b7a13cc1f6903e42721c2c6813fd0b7d840b90bbc051a2e171f4f44ed02c783eb213e4046ba78800f129f460a0484ff43e8a94f409f18500c5ff44c6434cc1001088a86684335219780cc20680066f81381108e235a1e5685f60fa31f4582002337c1a3608d642120ac68f0b069982c807bc8a0484ff4abd415f03d86858e04f307bc513b409db0277014f81e5687894f97a15100a901606436221ac81bf61c42058f07c8820022c780f7887c842f0014683dfa07a14f8283d693e34840202aa07c181ffe0686034901a580d3c1e30059d856c87ff87c4d0cbc0d2e080322d18155e4b520b608cef034281a300d401e4f455387c25155e1e510ac504004206232f9197e783e14cc097a030d031391c3e8d5e036c036ecaefc14a009620c1e0f010313d1c3e871046af01ac00db00db704f589ff8f75a1438f7542d7916be85a502d213788f7082c781ffc0fff0222a3359198c0d1606ad832bc2a141001080285100513028ac1eb487a143e4217802bdc8445470fa1c490cd08d5e06b3019780d5c06d0065d81a003d40040c4423020bd12ce099744b7025e809c03cae3d28850e029f014400a280a2605158780c1eb487a143e4259d013cc05e00af72387d0e248d5e06b301ab80da01ea00222a19a10cbc0ffe080321115155e066a42b0a2b190cc20aa7069d8bb78200a1060105e844644bf019a5132e8cbf0254812c419fe09a70f1309e60200278ac0f909c870f31a10080a3405540f0aa197819b406790340034380d3206a20f33079093ce0056143472780d198c09da04ed819c01e568789446ba22780f429e0204bb03d691854141a11748c2a0283225d913b404e24222a15b80cd28cbf3c4904ee0a218780c563c16c13c849e4d432f0335c0cdc0cef034281a300d401659446ba276c09dc04524f27a2a9c158e8b8f02e309f783050257c4fbc10011ffe06800697040190848084705a304b5113b41382167c459211ac8cdf4330819a8443418a50df0070905af22d7d0bfc8ca702d2937882d8a36ac0df80b8742fa012f84ebc16c11ffc0bd742e4017244fbc22190cd0866a432f019840d320d1b3c270fff034901a58167615aa080089db0223219a10cd2865e065f8401919fe0419134f065e0334088689a6108582d825538235c2b1e168c4b520cf40d0f06a3030a812ec141a0cdc8670432f033180d32068e0aa70ac78a628d1b84bd02998b3f410050880082f43572359d1abc06b406b501b381bfc04342cc5040142d8a2a7c0aa00552072b01d281d2e07b803e703e78103e082605bb02dec2d08051a3bbf04464add819a928860661251b1db602f00772939620c4f438821ac00de407cc42cf0b078314a2bec3a22864506478313d16be92a30e230c7b45ef24ec4713c18a53b7a8d5e037a0389c18f685a43b510b3a02b6212250aa80aa7022704b08220035a80d9806ce070f810d038b6313e0bc00afa0e87874903aee8522052b014a01e8e8a260ed32769d1abc06f406170b16870f9d53846fa11c10c528440063da389d0e28871646af01ac00d680d6a036701be01c3e0dea0363010d00b5c8c4e4242a1670184e091f0ebe023dd0ce48ce6432f032fc0cd00d0f0222a27680a720f2f44cd225e812dc0f5e42842116058bc113809128ceb465f819a4443411c10c5285660e9c275483ab6054c4eb0a35780dec06f8070f816b9189c85a04653031ed26f08714424b01ac01bd42c5e08e0862946c30389c090a853618f7062946e3a1b951abc06b2071381c4418f68c2e189d04400ea1a35783a78054c437221b951b9c86b0035901ad01c3406b606cf837dce9f411001ad406ce037c01c3008681cf60b5d0629437a0389c214631ee0c5284400627a387d0e22871246af01ac81acc0d9a071381b941adc06d0063da153108680a6b029a013084cd418a518d40a5705ed872c4396e8c4f459f8387d0e20871146af01ac00d6406d10a6e26ac121148a6a09a10afb09fe8bfe8238218a508801c9a0e58211f0090c1cf5082021ac80d6c0d9f070d81c4408680c4f46272194839620629463da389d1abc06f805afa2cf8e604237d0c52844005ab072dc397c0c4f462721818184e0652063da389d1abc0d6a03670371c0de2070c021a0153114b6061a07af2144039808584460f022681e8e9ccd0222a19a10cd4865e0330819c819be08f7422d0468846fa14f01334899b44b7012a413f48685432f019c81a1c08f7422d05088613212c44cdc18a51c3e871146af01ac81c4e06e521250bdb0e588313d0c94871043580e2f830607cc8238245910c52844006c321b150d8c8d5e06b301ad01ad40d6f03670369c1b8e070906d301c580868054c465505414e2fc11c114ac0a5702940722516ac05a50242a36191abc06bc037881c301c3e08ae0627a1610613411c121c84592080285b142a2015180a90049e049f871610e580e9703dd03e78103e082605bb058191b0c86c54363235781acc06b406b5035bc0d9806ce06d381c241c3e0da6038b05a100880043402f0018a5189e8c4e4e2da6fc432568bfa4268213944cd4266d096c8c1e0f9908df4314270c5165c0b2f02cc81cc40ea0077903df03e680fd407ee0b0321b110d640dfb0e22a2ca83f0c71081e368afa38771c3e42ee05fa116ae645a0b628b8742ef1c1882d82276c088c86684334a1978197e06990349050f056bc62c115ee0afb05ad02d5c0b5805e0384d040142b30161529f02c1e337c1aae42688704438281c170e0d870611c9e0e8e07731af6843501c701c7e701a381816c60e600e9f03bd1c068447038dc1cfe701a0b628e57074b01ee41f361606436221ac81bf60b8745ed1bb68200a11c10b6286294d7b06f9910dc04380242060cc37e00b87437e237ed1abc06b206d38387c1c5409ba462722f6cce8418a517b40bfa44dd2369d0da88d5e03580389c0e206eb60b629bd74367236791abc06b0036881bf00d7006d405c3a2f68325684d0426f1b958200a11c10b6286294ddb82e1d0df88dfa46fda35780d6006b2035e0373c0de20e1f0375037a80d880c4f4ddc85819166e1afb03f1230780b0888ae420e010804cdc100535fe11c217b46ea60c528d864363235780d680709070f81c5817f48c4f462721944182e31ee0802862944b30265d133684280d9e235780da207060dcaa137809a01ab0435801c280e200bfa4627219442fc4100508e085b14314a159808801b2b45ed06db50d9c8d9e46cfa1b411abc06b00359035981af60d86037481bd01c4e06b8036a038580e240bfa4627a3139173e0c170328826ed18f6886e043b21d4410340ab6030d1b418200a11c136b20c4f470fa1c410e228d5e035801ac80da206d4070b02fe936ba886e27cb1ab042682139412cc265e0b628b9f0d9b1b5585f58c7b8200a266d132e84280d9e235781af60d86037481bd0156c1b4644bd03cd81d0e581a080284704da0a225808982c5e08e086294b032231c166e2c5e0802844006b50369c0868883727cb040142382110010dc081b0208026ed133686d4421a21ac06b5c100508e085b145c3a1bf11bf48dfb46af01ac00d6406bc03670369c1b9e06f1070f81b580dd40dea03620313d361e886e0437810e01c8e89d642fd09ba8200a11c10c529b02459b81d4435f607e2460f01611115c84b2020e099b8200a11c12c0c8896022601044156c2c5e0802856602ab210881076266e08e085b14314a28dc0a42072903a401f081f1c0f774d5b02e1d0df88dfa46ff235780d6006b403670369c1c3e06d606b38313d189c86060d6ca27682ee01e5a1ef48c1e03d12289835a693191977061a0200216c10c508f5b4bb801e590a5c04454334219a50cbc0cbf067d01a000d320d4f03430133809c484e042f8012e00c688b6f42062149012bc089e13f50bda0d5821ac00e200c4f460d8f7a835c01b50c95c16c10c529a7e451b8393c1d1c0ee603dc81f081f1c063803c52276c088c95bb0334219a50cbc0cbf067d033fc352885c416df040144bd85db0274416c10b628b874c2701bf11bf48d5e035801c241c3e0e0e05fd2313d0bf084de04cf03de9183c07a245230269d12b62dbe08e085b14314a68a5166e073003a881de81ef60fd7063781e3913b604464334219a50cbc0cbf067d033fc34689a4905c3a61380df88dfa46af01ac00d9c0709070f81af80dd40dea070702fe9189e85f8426f0267834a60f4e460f07e28200a2918134e84a904cda265d0850097a055b0231c58bc18680fc48c1b0627a387d0e208d5e035801b601af40db70379027ac080285b1460d81615160e85d00210827fc457431391c3e8d5e037481bd008028b1642c6210b055b42a98160e1f8a0802847042d8a67dc189c8e1f438821c491abc06b006b3036180de806fc0713838bc1adc06d005c3a663d080285b14314218a508800728073581ce81036041003912675c086809db0223219a10cd2899b432f032fc09520b9f025a0353c19fe064a0392231ed148c0c96288305b14314a6794170e984e037e237ed1abc06b203848387c0d880e2a05fd2313d0ca20c7b430619c18314a673d1abc0e270ce90313d0e208711435801ac81c5e0e160cea217b0ce8410051036041030b10629432519bf8314a305c185c31ee0b62862943848387c189e8b9b060d8305c17f48651063da1c590d6806c603a703978b03460d05fd416c50b70196c0cc6010050b6284400cd186421104e081b020801860189c8e1f4389235781acc0d7b037a035b80da0043404cd22eb812fe08c71637047042d8a18a50acc0b37031b01860189c8e1f438821c451abc06b0035901bd00e080e1605ef02fe90ba82c5a2c0c88960226058c8200a11c10b62862942b3014800e900c6e030c031391c3e87104388a1c491abc06b00359035981af60dbb037a01c101c2c06d005ef02fe90ba80baa058da285c1334884f118f04704314a134431f01925451b814841c9e0729074701d201dcc07b903e103e380c3004004200a16c10acc044006272387d0e20871246af01ac01acc06ae06d581c000d7006d4037401bc80da0192b42fd05da010ec082f42ab0576d108c18b4025481e5913b404454add819a10cd28b6f432f032fc154e0cbb033301031106c889a044f03de90f448c1e161d040142b301100137489b7441f08768200a11c13210886e021c01860189c8e1f4388235780d600e27038c81b5031fa26ea0b628d8646c3a1b191abc06b0035a01c241c3e071a038b0313931fa0ba717f5190546af0387cb5dc100508e08d86037a05819112c044c030c058c8314a17e817b60c7b430b0cab82002100508e085b04314a159808800b37063d01cc00e640e9f03a881de81f360fd707ef81860189c8e1f438821c491abc06b006b301ab80d7406d106d581bd00e0006b8036a01ba00de406d00c5d813401e6c89da0222a19a10cd2865e065f832ec0d32066605b7a2a9c2ed0082f443b01558108c09b64206212a4106c889a02c207e282d8a11000be818b4043f0275d175c2c5a080284c104eba21585d7c100508e085b1457d02c982e8e17bc0c43a10e00bc017db42dc05fb9313495d3437c237d91abc0d6603688385c2d0c1342080285b1422005fa12fee84110384a38591abc06b2035d01b441b560711043f01341189c85f402eb09d78200a11c13036886e02420206c082005e002d8a1100308818684c3821ac81c2c05fe45d502e9c189c871246b3035b80da05d060b628440035b0367c0e22043404cd21758627416c50880185805ff21c251c2c8d5e035901bf00d6c0d9f038882e1d08680c4f45cf899b82d8a1100309c8b9e05cd8313d0e248d6606b701b40b73416c50c52856605c3a1bf11abc0e07070f82f790c8a313e0b6286294c14860cc2bb005fe45ff22e1d17b606fc46fda35780d640e1f0715031390ca231ee0b6287094385235780d6006fc036a02e1d136c8b9e137506294bfba1c250e148e1646af01ac00d640e27036a01c4413748c4e45ed97f882d8a5f710b7005dc0bf7260392ba686fa46fb21ac81acc0711070b97618200a18a50acc04400bf4210382fee87094385238591abc06b003590389c0d7006d40388821d8189e8c4e44dd219140c2c31ee0b62862942ff22ff917cc0ba705ed831392d5631ee2fd2862942b3018d821d6574e2fc6160646c3235780e120e1f2d370401423822258089817dd0b5f05fe8b6205b182f005f252fb015d32fa305b1437d237d90d640d6603888385cb7ec100508e096f90b0321128089816e54b54874e8200a11c10b628b87484281bf12ba60d5e0b7c81c242c0c844a022616e58238218a5146e052002908393c0e520e8e03a403b980f7207c207c7031b80c7005e00bb385ea00bfc96a91ef5040142d8a5e111abc06ae035d036ac0df8070605c3a17e10b881791027425035109c099a46cfa1b410d640d66070b01c48b7ec25ec080285b04417a5e240f1489db0add8b6f8aec22f6812d6070a498109b782d8a15980d9c0da7070381c241c3e0bfe4627a2e6c170e8bde46fd237f90d6006b4036b038381ace05f84200a5dac09d094294427099a84bd81005105e93cf2cb905b142dc05d7d1abc0709070f817f9174e313a0b62856606dd81860189c87104388a1ac00d640704070b017f917fc8bdf02fa02ea817bc8796450b8134413b40f5b4222a14b8a0942b682e1415d30b9e217702d7c5bee0868266a080284704437810e42bcc17800c52971d472781ee40f840c6e0b92017f917fc85f602f401e5913b404464334219a50cbc0cbf068f01a480ac80ad742ce171e82b301c292d5206b006f701680168e2d6e0b62862942b305c2d0e12870a470b25aa41abc06b0035901bf01c4e0dee038882e1d189e8c1727d916ba0c5305b1437c21be91bec8d5e0359035980df80711070b85bec170e85de0627a2e6c5ff4177017ce17fa0b62862946c32361d0d88969606af01ac00d640709070f838381bf605fe45ff217e1170e8b9b03288625821a099b82d8a18a50bfc8bfe4b6d8313d189c8b9b0322819449f8416c50c528566070fa1c410e228d5e035801ac80df80706071381bc81bdc06fa05c3a5a2c0bd80b9b02e7017e10b0c0ca72d3905d405d3831391c3e8d5e037a0b1a870b21ac80e220618189d0bfe4b5a24f8d0c8a06fc4b550c4f82d8a18a50bfc8bfe45f504fd117360c7b4627a389d1abc387e0b628709470b235780d6406fc038882e1d1836313e0bfc8bfe45cd82e9c5c3c16805adc18a50bfc8c4f462721944a5bc36190d8886c646af01ac80d68070906fd81c580bfc8bfe42d8a18a517d605f409ef8c7b82fa05fe8294054c859307d987ff165a8259025e84cbc2118417c15f0443414a00962054c46e3a1b951abc06b2037e0367c29e8265e0f908b2a0f790967105f0c7b45ed89ba83672367d1abc06b2037e0389c1c2c53de1334899b425f025ec170e896a105f05b144cd2266d097c0966170f082f4259099b833b092685930ffa87ff03ffc0d140d5a0657930a8238216c50c5285660384a1c291abc06b006c3037580df80e27036a01594170e857a45ed02d380b4c162e27cb0ffe068d834ec176e2b1e164c1fca1bb48ddb46af01ac00e120dfa038a14f78593016407e7c58a016de85c515ad15b311bf048542960c7b8200a16c5094c094e132d05b04a6c862882d8a18a516fe05c0063b818f00e6c0eab02dc816f020f890850384a35781b0c16060b0a161389af067282c807e485afa582c5af419c80cec08f7422d0926843f04ea823088db823821694090a8b3e0fc9057c088b15f108e10eba425012c085b785b0822c88d685ed02f6c170e8c7b461b8cab860d8b878238214a02bdc8e1f4388a35780d640d86037281531093c5766170e85f413af062946272313d185e06190a36945d846fa32ed2bc8198217d632ae0cbc066103340339c26be23de13d4285e0bcc0bcf026e0790823825758314c24fc242c2f680bbc2ffa147c052104db078a8238218a50b340b3616b70fff079ba3d990bec0a6613af04004334219a9277e865e033082a9c19760cf7068d8158908188425131d05b0492815b1846fa1a651a6c865e0330819a019ce0446449b8127047bc56b9126e049c2b4f04464334219a50cbc0cbf034c81a48ad3454bc46fc11190cd0866a432f019841a3c0cf70987898f82002562110bc04300206232ed0cc0865e033081a441a3e05640a7a027980bfc8bfe45f502f9c0bd013f529a706b220c709370889157e44f3053d00bfc8bea05f38534d28f01f9a0bb805de170f09e60aa7a17a02ab655d229e817fa0b628b9a05ed017f90bec3c3a11be9568432f019a00d220446449b823dd0ce88cc6034801590aaf4237d0ce40d1e047ba1590126e04464334a32fc0d240ad742ce053ec5afc16c1093804464334219a50cbc0cbf068f01a640d24056408d70ad68a7a0bfe82d8217645b7c2798a99c15092a0205310a200ad7846fa16c1264408f7449b84d7d0a6006684334a33590cbc0cbf066301a641a9e0696068b053c40a84943c2a1308df4a97224dc0938132211ef05b04a90a11190cd08cd6432f033180d320d4f068b053c42a0211ae274508df4222a19a10cd28cd6432f032fc198c0672067d01a001a9e0696068b023dd29e2053002a1254250bd00bfb45ef8138909a4133a0c508fff08dca321c59dc2f6c63dc4ec8831c11c1117c121611be8628459d012200c6885310a8506f846af0389ca7bc10842ab418a513cc13e942d8a2ef817742e1e283418a211341226197e1a920b6284f002fb02fed0bfc93dc45cd017485c3c530d189e87104388a1ac00d6406fa05af21698169c047049c4862989ae866e82f20564865f8cde86af13f785afa2d790b4c51e208e085b14314a4f8c170e8c7b49a601c5916be86b4024f024fc0d8c121624ee19a60cc24f7a21a4337a0c5294a90a4e252bd296e12c045afa2a3c0df08bfe46af019149f3411c10c52854a024f024fc17fc8485432293738238252650df486b2038881468627c2fa80b4c05fe45ada2a3c09e406f9437d21ac00d640704038885190627c11c12910149205afa1520093c093f0627a121520ee387e0c5286f8437d235780d640e270388831ed189e8a8f27c705b14314a51f50a940b5f437c235781c4e0c7b43228305c9bd416c50bfc8bfe49f182e6c9fa416780c529378463da1278169c4e9a0d601c420d601bca19ee86610335044282d8a389d1c548d5e03590387c1bf60c4f43070b8782d8a18a50acc0c6a05f5017f117362f7a183431ee14ce045e093505b0453b81314a1ec3ff81974065c1ff50711189f04464334219a50cbc0cbf034001a6419fe144342d8218a1178c0bc702f28138914de26aa24a016c2171e2dbe13568bd60c6905ea13570b8e15ad09ab42f50b6f82d8218a109c485f005b7a18d1171c05c502b6231fc190e150a0c52856606478bde8238215980880091b10ed044006bb01b58a054237d0cd08669432f032fc0ce40cfa067f823dd133c052513550d5e1b57065626c7047042a401278127e115c4242a41dc367419a10cbc0cfa034001338271411000a88049e043f04e88a01047082d8a18a517de0bee27e10bdb05ed13f486fda4b850d64049e049f9360823821c2526ae8d5e024f024fc1b0c12160bd42b5a0b382b5e0b62862945f502f9c18f68b87471521ac86fdc31ed0b4005a616b705fe49f182fa863dc389c63dc25984ddc4a1c223416c50bfc8bfe45f3817b05c3c19a8222c29982864159816bc86f846af037581bb4056515df044643352198419ee098f44ab13bf8200a20e8106e26da198e10320c281886181e18860800862847ff01068095804aa262b0b9a13770b9a0bdd06fa435906c082d8219a116de865e0d330d5e1c4f0629437e237ed1abc06b2037c038a89d44197833741ac871543578703c37ec5c3c18a50e128e1746af035981c4e0df6063da16985af42d7920ea389e0cc2339e0bd831ee11be939609af81119093808f74339219d10cbc0cc6034881a409a6c19a10cd2865e065f834780d244d360a60112f26bf0cf749ae219840cd44d7e167e2d7e1b0e0714202f06b00df3047042b3012151b0c8d5e037b01be00b402d7e0df40485459f0b5f837c0b5f85c3a2f9c2fe411c10c528b3e02cf0121518f686c6435a07168238218a50918048546c321b191abc06b4035e01c58115e859e18f704540b0b0cae0c6908aa105f06f8267106c4090b0937088b065e1a8f065e1a1d0cf64966932882d302fa8266a2bbe08e086294384a385d1abc0d6606c30389c1bec406e167e31ee0ac815aa0c5286f846fb235781acc0e27070b831ed0bd82ffa0acc0b4e043d82d790df08d5e06eb037680aca15ea0d6406fa05a38b5e8417a2298242c18a51bb48ddb46af01ac00df00709038a02d7d16bc8bfb42d30323c63dc237d11ee849c262f12ce0cd10cbb081906b21c2d0672432f019a0443c15a90cd28cbf0d251006432f019a0222c19780cd0111a19ee866125b50ad642b5219085ebc3ffc1fcc84a01d9f05b045b7a15900b920b9715ad08df4314214701474150a0a988a1b46e3a35786ddc1ac036a4237d0b6086284597816640fd40b6f42e482e5c2b4c10010b60862842560106816de8bc602f20ad6885886fc8384a357837e413c009e43c3a0c528566032c832d818f68e2746af0369c1c0e05ee1377062946fda40d10d640659065b038a863dc19a822342dbd154e158a08e086c40966048587ff034981a7c05f215cd065e06930570847ba1978339411c10dca06fa02a6212385afc4229194e17fa0c528c8f091ca434c5ff426bc4cfc10050b628ffe07ff820b8094c094e04a7812a01c7c0720073f01d001dce0774077583bd81dee0efa477f03bfc0f028784040f0104816ee05be093a04a2c95141ac837d4279825188629493ea35781c4e425e080085b04222a19a10cd4865e0330832ec0d320cf704c7a263912de423a09582dbe17d613a619ee424e24f62d7a0c528c6a04f3049ec9434428866fc2d7d167e0470493d82d79248a048546c3235781ad406ce24ed06fa435901ad81b3e49da197e33fe08800434132d062942b30110015f411f646350497d0a580b3f05afa1be50d6006b806c781b5021b40877048f211503bc419780d0a27ea08e0862949278279824a60b5e45afa4914191e0485483c0bfe86af0709837d21ac81b3e45720bb42dbe08e0922e4924235781b0c048544f31245837c02d7d0b3c1de208e0849805a701264246a123946b3036bc0e100e170274017e05fdc18a50dcc0df6086a054c8314a1920191e054c45afa37390d6837de08e0856605af21be10df286fa46fb237dd1abc06b00359035980d680d860364836ec0dd20dd606ed01bc00de8070e071781b001c2e0dce0242a159413cc1201454301258125e0a67046da178018761207055b0b1b82bd217e40b188aff42c081608325418a50a98864805fda22f8142c049a42f0030ec16368aee156d047042b30458d22e291b102d202d790df086f9437d237d91abc06b00359035980d740d860364836ac1bac0dda038c835e80dd006f20382038680d800e170242a15940aac053604f304415117c0440046da11b90934885b02f0043340acc04400655a2fed09d205e805ef21db910fe852804ed02b6815de88af430901624160e859c0443a19a10cd2865e065f834780d24056415af0470423e027988d6c2a9c5b7c11c10c5285660220045c90df086f946fb237dd1abc06b006b301ad00d7406e906eb037680de006f4035c0363c0da80db7037401bc80e080e1a070b837380aca055602d2046082142854c448d824580ca80a6b021f015e80bc00ab6215d04704314a1598091c0529048b8295817bc0bfb42f002fa80ca20612055b02c3815fe2c5a0b482d7a0c528c7b4713a1c591abc06b4037c01b1816bc8b5f48b2a2cf83bc411c10b4a12160c52915b063da389d1abc06ce22b9092e202309e6132f113d4243045391bec8df746b301ad01c2e0dce04f3018a50bfc90f0221104704314a2d7916be85a106550329c0918048e08a0815310bfc90d30dcd04ec0278013c822441dba08e0913605af22d3c22588485427910e4823821be11abc0d860242a14d813cc44060cd089c6432f06808238218a50acc0b4f0653812151b0c8d5e070381c24884c237d0c528ca702d303bb90af81110046da237908b0085b0443a19a10cbc0672033b023dd126e425a0acc0d7f436021ac00d640704070b02f782fe419502a6435780e1217fa08e0847c085c0432c5af418a5088006f846fb235781acc06ba03648389c1c2e0c7b42ff22d3c17d60bea043f822f824d411c10acc048e052b02d7d0df28df64358035980e080e1705ef0bfe8314a36190d8c8d5e035a01be00e12071605af240d42ff413c8858418a50c92064805afa40205ff419245afc359870bc32fc3434197819f40680026704e085f582fa843fc18a50acc0440037c21be51bec8df746af01ac01acc06b4071381ae00da80704070b8373818f68876214304704314a2d3c09320c7b42a62389d1abc371e17b626de0c2819420c5285660220027f8123c8612043ba2c3809e40aff02a62329858b41984335418a50acc054c44db0195017bc2fee1acc1b060df42d7a090a8b3f02d20c7b829809268242a1ac8362442404c7c31ed1954153220fa16c20a1427ae16de84ac08190c9b0c4304d0136d06294372838a80a98864918f705b1437c237d91abc0d66037e0385c20f82e1e12ae2dbe0b62862942f302f385fdc1c251abc361a1b0c8d5e0df104704314a28f8147e15321e7c85f61f7f066a43308d1b8238218a50d8806e507150121518f68a560535854c8200a1ac482b410011ffc078003ea040c882d241010d641ac6080289e6082021ac80d800d9f0828a219810ce20be080288de42372404113348420042b882f820021d700ec410320c50857c02b522b590ae0864202d106348238218a50d8806fa070b038a8090a8b5e45afa17f9167e0ca718f70470481306298339219780cd00afa110f047042d8a18a5146e0f7b03e081f18170e86fc48100dfb8238218a50d5c86b146af01ac80df006c4071502d7916be85a605a7031ed167e121608008fff03be03e7c20641230242c14644cdc237d1ffc0f8707ed08f7865d017f916be8e1746b30df682002237d19760672020623dbc1f3423de

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21923 26018 == pos 6 ||| pos 7 ||| neg 8 ||| neg 32 ||| neg 36 ||| neg 38 ||| pos 42 ||| pos 43 ||| pos 51 ||| neg 84 ||| neg 96 ||| pos 100 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 6 ||| pos 7 ||| neg 8 ||| neg 32 ||| neg 36 ||| neg 38 ||| pos 42 ||| pos 43 ||| pos 51 ||| neg 84 ||| neg 96 ||| pos 100 ||| neg 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21923 26018 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [27, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 63, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 0 0 (by decide))), (sz.lift (by decide) (m.bitC 63 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 15 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 3 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 6 ||| pos 7 ||| neg 8 ||| neg 32 ||| neg 36 ||| neg 38 ||| pos 42 ||| pos 43 ||| pos 51 ||| neg 84 ||| neg 96 ||| pos 100 ||| neg 107)) (b6 : f 6 = false) (b7 : f 7 = false) (b8 : f 8 = true) (b32 : f 32 = true) (b36 : f 36 = true) (b38 : f 38 = true) (b42 : f 42 = false) (b43 : f 43 = false) (b51 : f 51 = false) (b84 : f 84 = true) (b96 : f 96 = true) (b100 : f 100 = false) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [12, 14, 17, 65, 73, 77, 84, 86, 102, 169, 193, 200, 215] := by
    by_contra hno
    have : (pos 6 ||| pos 7 ||| neg 8 ||| neg 32 ||| neg 36 ||| neg 38 ||| pos 42 ||| pos 43 ||| pos 51 ||| neg 84 ||| neg 96 ||| pos 100 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 12/2=6 by decide, show 12%2=0 by decide] at ek; simp [b6] at ek
  · rw [show 14/2=7 by decide, show 14%2=0 by decide] at ek; simp [b7] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 102/2=51 by decide, show 102%2=0 by decide] at ek; simp [b51] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u3.mpr trivial
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1 extraU2 extraU3)
  have b6 : CertH5.Sinz.extAssign p w 6 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (6 : Nat) = CertH5.slot 5 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (5, true, false) (by decide)).mp ⟨i, (coord (q i) 5 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b7 : CertH5.Sinz.extAssign p w 7 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (7 : Nat) = CertH5.slot 6 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (6, true, false) (by decide)).mp ⟨i, (coord (q i) 6 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b51 : CertH5.Sinz.extAssign p w 51 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (51 : Nat) = CertH5.slot 50 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (50, true, false) (by decide)).mp ⟨i, (coord (q i) 50 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b6 b7 b8 b32 b36 b38 b42 b43 b51 b84 b96 b100 b107
