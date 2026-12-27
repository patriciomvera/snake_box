import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 469803011) (leaf 738238467)) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (.fork (leaf 2348867587) (leaf 4496351235)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139))))) (.fork (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 20341569134595) (leaf 11545744547843)))))) (.fork (.fork (.fork (.fork (leaf 20341837570051) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 78582687194285503361908741) (leaf 1105927)))) (.fork (.fork (leaf 12644987756547) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507)))) (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91819355463811) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 22541666164743))) (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))))) (.fork (.fork (.fork (leaf 40134926082057) (leaf 84122371432583)) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 92919001325703)))) (.fork (.fork (leaf 110511187370119) (leaf 110512261111943)) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481)))))) (.fork (.fork (.fork (.fork (leaf 118482109776547054372307076) (leaf 118482109776551452418818180)) (.fork (leaf 118482109776551452888604806) (.fork (leaf 1138699) (leaf 14844279480323)))) (.fork (.fork (leaf 23641312026627) (leaf 85221748859011)) (.fork (leaf 1155085) (.fork (leaf 42333143932933) (leaf 42334217674757))))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)) (.fork (leaf 95118293082253) (.fork (leaf 119691183116071077963448452) (leaf 119691183188128672001376388)))) (.fork (.fork (leaf 119691183188135269071143044) (leaf 1171471)) (.fork (leaf 43432789794823) (.fork (leaf 43433863536647) (leaf 43433863667727)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 81604190059559036492267526) (leaf 87420906365063)) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 96217938911367) (leaf 113810124955783))))) (.fork (.fork (.fork (leaf 120295719893919480815894662) (leaf 79724190736521)) (.fork (leaf 114908697059469) (.fork (leaf 114908697059465) (leaf 114910844559503)))) (.fork (.fork (leaf 114908697043081) (leaf 120900256599719085723451528)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))))) (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389)))) (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 29139004465157))))) (.fork (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840616371454885892) (leaf 117108525703317)))) (.fork (.fork (leaf 117110136316053) (leaf 117110136348821)) (.fork (leaf 122108149311589196837830788) (.fork (leaf 1237015) (leaf 17044108140551))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (leaf 47830433718279))) (.fork (.fork (leaf 30238650327047) (leaf 84023517438318590189256710)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407))))) (.fork (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118208171532423)))) (.fork (.fork (leaf 118209782210711) (leaf 1253401)) (.fork (leaf 13745439023113) (.fork (leaf 48929945346069) (leaf 48930482233367)))))) (.fork (.fork (.fork (.fork (leaf 48930482233365) (leaf 48929945329673)) (.fork (leaf 48930482233353) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 101715094446217) (leaf 119309428007049))))) (.fork (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))) (.fork (.fork (leaf 26) (leaf 2080612379)) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2080595979) (leaf 3959676955)) (.fork (leaf 6107160603) (leaf 3959644179))) (.fork (.fork (leaf 6107127827) (leaf 6107127819)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 12550643867))))) (.fork (.fork (.fork (leaf 10671579283) (leaf 12550660251)) (.fork (leaf 14698143899) (.fork (leaf 14698111115) (leaf 14698373275)))) (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 85837127663781805736230924)))))) (.fork (.fork (.fork (.fork (leaf 86322065875085) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935)))) (.fork (.fork (leaf 52228882915351) (leaf 86441664369572614550765582)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))))) (.fork (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 1318945) (leaf 35736342749209)))) (.fork (.fork (leaf 35736342732825) (leaf 106113677910161)) (.fork (leaf 123708011454623) (.fork (leaf 106113677861009) (leaf 123708011454617))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123708011454609) (leaf 1335331)) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (.fork (leaf 54428711542787) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))))) (.fork (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528357404677)))))) (.fork (.fork (.fork (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 125905692598437)))) (.fork (.fork (leaf 125906229469349) (leaf 126945623549545180858433668)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103))))) (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (leaf 127550160255335989672951942))) (.fork (.fork (leaf 127550160291368085226799238) (leaf 1384489)) (.fork (leaf 26940786647049) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))))) (.fork (.fork (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)))) (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))))) (.fork (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 33538124898341) (.fork (leaf 24741897609229) (leaf 59926403964965)))) (.fork (.fork (leaf 33538124849165) (leaf 59927477723173)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))))) (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460010125) (leaf 130304812884133)))) (.fork (.fork (leaf 130303739076749) (leaf 130304812884109)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 34637770743847) (leaf 61027123585067)))) (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 91277957943849737030778894))))) (.fork (.fork (.fork (leaf 105015105904783) (leaf 131404458746027)) (.fork (leaf 131403384938639) (.fork (leaf 129968307114532419996565670) (leaf 1450033)))) (.fork (.fork (leaf 35737416622125) (leaf 35737416622121)) (.fork (leaf 35737416605737) (.fork (leaf 91882494582086001678942224) (leaf 132504104607919)))))) (.fork (.fork (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 106114751733905) (.fork (leaf 132504104607913) (leaf 132504104607889)))) (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))))) (.fork (.fork (.fork (leaf 64324987412517) (leaf 64324987297813)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 103915996881045)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195878797998850196)) (.fork (leaf 131781917195880447467618452) (leaf 1499191))) (.fork (.fork (leaf 30239992635415) (leaf 65424633258023)) (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))))) (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))) (.fork (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902)) (.fork (leaf 1515577) (.fork (leaf 35737953558569) (leaf 35737953558553)))))) (.fork (.fork (.fork (.fork (leaf 66524816023607) (leaf 35737953542185)) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 106115288703145))))) (.fork (.fork (.fork (leaf 106115288703129) (leaf 106115288604825)) (.fork (leaf 136902151184537) (.fork (leaf 132990990575935767857922200) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605))))) (.fork (.fork (.fork (leaf 139101174472885) (leaf 139101174472877)) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735)))) (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))))) (.fork (.fork (.fork (.fork (leaf 69823350956063) (leaf 106115691372703)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 4362592305) (leaf 8657575999)) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997))))) (.fork (.fork (.fork (leaf 4362477601) (leaf 8657575985)) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 17248559293)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (leaf 12953460897))) (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808731320451)))) (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 97926681115941660810297348)))))) (.fork (.fork (.fork (.fork (leaf 125908377215173) (leaf 136617030250594996665729156)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56629748359175) (.fork (leaf 56630687948871) (leaf 56630151012359))))) (.fork (.fork (.fork (leaf 98531217821735768159698950) (leaf 118210990497927)) (.fork (leaf 127008023109831) (.fork (leaf 137221566956385805480247430) (leaf 1646665)))) (.fork (.fork (leaf 40136939708425) (leaf 57729259986953)) (.fork (leaf 57729796874309) (.fork (leaf 48933166948361) (leaf 57729259970569))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576))) (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 110514274869385) (.fork (leaf 119310502125705) (leaf 137826103698209809360273604))))) (.fork (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)))) (.fork (.fork (leaf 1679437) (leaf 44535388921925)) (.fork (leaf 59928551710789) (.fork (leaf 51132727140421) (leaf 59928820162629)))))) (.fork (.fork (.fork (.fork (leaf 44535388872717) (leaf 51132727140365)) (.fork (leaf 59928551661581) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)))) (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939107644646129676) (.fork (leaf 100344827939109294114897932) (leaf 1695823))))) (.fork (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 61028197523471) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)))) (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 100949364644899552838074382) (leaf 131406606491791))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139639713815582235803861190) (leaf 1712209)) (.fork (leaf 44535523156041) (leaf 101553901350691461298454544))) (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (.fork (leaf 132506252353737) (leaf 123709085524113))))) (.fork (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 102158438020455122562727954) (.fork (leaf 102158438020456222074355730) (leaf 1744981)))) (.fork (.fork (leaf 64327672045589) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)))))) (.fork (.fork (.fork (.fork (leaf 134705007206611) (leaf 121510330785941)) (.fork (leaf 117112149942421) (.fork (leaf 134704470319253) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 1761367))))) (.fork (.fork (.fork (leaf 103367511432038939215151174) (leaf 103367511405016791359471638)) (.fork (leaf 135804653068499) (.fork (leaf 122609976631447) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 66526426865737)) (.fork (leaf 66526426865689) (leaf 66526426767385))) (.fork (.fork (leaf 103971162662587912732344344) (leaf 123709622509781)) (.fork (leaf 119311441764553) (.fork (leaf 119311441764505) (leaf 123709622509769))))) (.fork (.fork (.fork (leaf 123709622509721) (leaf 119311441666201)) (.fork (leaf 123709622493385) (.fork (leaf 123709622493337) (leaf 123709622395033)))) (.fork (.fork (leaf 1794139) (leaf 67626206978075)) (.fork (leaf 67626341195803) (.fork (leaf 67626072629275) (leaf 138003542139035)))))) (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 51132995575837)))) (.fork (.fork (leaf 68725718491165) (leaf 105181121531399715726983196)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103053717661))))) (.fork (.fork (.fork (leaf 143871470702081848601313436) (leaf 1826911)) (.fork (leaf 69825364418639) (.fork (leaf 69825364353055) (leaf 105785658228184424664186910)))) (.fork (.fork (leaf 123710025162959) (leaf 140202833862871)) (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140202833862815) (leaf 140202699579551)) (.fork (leaf 123710025212113) (leaf 145080544100153216969932960))) (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226))))) (.fork (.fork (.fork (leaf 6913040483) (leaf 7181475939)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 7181492323)))) (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 6913024035) (.fork (leaf 7718330435) (leaf 7718330403)))))) (.fork (.fork (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 15369789635)))) (.fork (.fork (leaf 15369789603) (leaf 15504007363)) (.fork (leaf 15504007331) (.fork (leaf 15772442819) (leaf 15772442787))))) (.fork (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 57731139264549)))) (.fork (.fork (leaf 64328745918563) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 107598678076773038304034852))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 1892455) (.fork (leaf 65428391780451) (leaf 61029808365639))))) (.fork (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)))) (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411)))))) (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 1908841) (leaf 66527500755017)) (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66527500738633))))) (.fork (.fork (.fork (leaf 66527500738601) (leaf 57731139051561)) (.fork (leaf 66527500509225) (.fork (leaf 132506789404873) (leaf 132506789404841)))) (.fork (.fork (leaf 128108608430249) (leaf 132506789388489)) (.fork (leaf 132506789388457) (.fork (leaf 136904835899561) (leaf 128108474212521))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132506789159081) (leaf 147498100627510491568734376)) (.fork (leaf 67627280851043) (leaf 67627415068771))) (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 1941613))))) (.fork (.fork (.fork (leaf 68726792429645) (leaf 59930162339885)) (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630956) (leaf 139104396091621)))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291535)))))) (.fork (.fork (.fork (.fork (leaf 61029808201775) (leaf 69826438094895)) (.fork (leaf 110621361578709332567834702) (.fork (leaf 110621361578709332567834670) (leaf 140203907735783)))) (.fork (.fork (leaf 132507192058063) (leaf 132507192058031)) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423))))) (.fork (.fork (.fork (leaf 149311710744885116767158446) (leaf 132507192107241)) (.fork (leaf 132507192107217) (.fork (leaf 132507192074449) (leaf 132507191877809)))) (.fork (.fork (leaf 132507057856721) (leaf 141303419314385)) (.fork (leaf 149916247450678124873580720) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656))))))) (.fork (.fork (.fork (.fork (.fork (leaf 149916247450677025093320880) (leaf 1990771)) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 2007157))))) (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981)))) (.fork (.fork (leaf 66528305913909) (leaf 68727329300533)) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104664461525) (leaf 139104664330421)))))) (.fork (.fork (.fork (.fork (leaf 134705544077493) (leaf 2023543)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223)))) (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 113039213249465437307715638) (leaf 140204310323415))))) (.fork (.fork (.fork (leaf 140204310192311) (leaf 135805189939383)) (.fork (leaf 151729562424653919393988790) (.fork (leaf 2039929) (leaf 66528440393817)))) (.fork (.fork (leaf 66528440295513) (leaf 66528306077785)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 136905775456441) (leaf 122))) (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615731) (.fork (leaf 8389615723) (leaf 8389615707))))) (.fork (.fork (.fork (leaf 8523833459) (leaf 8523833435)) (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411)))) (.fork (.fork (leaf 8255266907) (leaf 8255266875)) (.fork (leaf 8255135803) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))))) (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 70926889607261) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732084797) (leaf 68727732019293)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067180253))))) (.fork (.fork (.fork (leaf 139105067180221) (leaf 139105067049149)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 70927023825015)))) (.fork (.fork (leaf 70927023825007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 115457138711701987074490430))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204578889967) (leaf 140204578824415)) (.fork (leaf 140204578824383) (leaf 140204578693311))) (.fork (.fork (leaf 154147487882384119948886206) (leaf 70927023808577)) (.fork (leaf 70926889590849) (.fork (leaf 141304358904001) (leaf 141304358772929))))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 141304224555201)) (.fork (leaf 141303419248833) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717)))) (.fork (.fork (leaf 4309253) (leaf 4210951)) (.fork (leaf 4227341) (.fork (leaf 4210959) (leaf 4227349))))) (.fork (.fork (.fork (leaf 4243733) (leaf 4210967)) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4243741) (leaf 4210975))) (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4358437) (.fork (leaf 4210983) (leaf 4260135))))) (.fork (.fork (.fork (leaf 4358439) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (leaf 4210987)) (.fork (leaf 4243755) (.fork (leaf 4292907) (leaf 4227373)))))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 4309293)) (.fork (leaf 4358445) (.fork (leaf 4210991) (leaf 4260143)))) (.fork (.fork (leaf 4292911) (leaf 4227377)) (.fork (leaf 4210995) (.fork (leaf 4325683) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (leaf 4325685)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535)))) (.fork (.fork (leaf 4227389) (leaf 4227393)) (.fork (leaf 4292929) (.fork (leaf 4243781) (leaf 4211015))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260167) (leaf 4342087)) (.fork (leaf 4227401) (leaf 4260169))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4227405))))) (.fork (.fork (.fork (leaf 4243789) (leaf 4342093)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4292945)))) (.fork (.fork (leaf 4211027) (leaf 4276563)) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797)))))) (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4227417) (.fork (leaf 4227421) (leaf 4243805)))) (.fork (.fork (leaf 4325725) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811))))) (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813)))) (.fork (.fork (leaf 4276581) (leaf 4309349)) (.fork (leaf 4211047) (.fork (leaf 4227437) (leaf 4243821)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211055) (leaf 4227445)) (.fork (leaf 4243829) (leaf 4211063))) (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4358523) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (leaf 4292989)) (.fork (leaf 4211071) (.fork (leaf 4407683) (leaf 4432411)))))) (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4424073) (leaf 4473225))))) (.fork (.fork (.fork (leaf 4505993) (leaf 4424077)) (.fork (leaf 4440461) (.fork (leaf 4407695) (leaf 4456847)))) (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (leaf 4440477)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719))))) (.fork (.fork (.fork (leaf 4456871) (leaf 4424105)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))) (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))))) (.fork (.fork (.fork (.fork (leaf 4407727) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4473273))))) (.fork (.fork (.fork (leaf 4424125) (leaf 4440509)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4555201) (leaf 4424133)) (.fork (leaf 4440517) (.fork (leaf 4407751) (leaf 4456903)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (leaf 4538825))) (.fork (.fork (leaf 4407755) (leaf 4407759)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4407767))))) (.fork (.fork (.fork (leaf 4456919) (leaf 4424157)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))))) (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4473321)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791)))) (.fork (.fork (leaf 4456943) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))))) (.fork (.fork (.fork (leaf 4555249) (leaf 4456951)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (leaf 4440573)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 9663807499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9664815120) (leaf 1204235)) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880))))) (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214951990)))) (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))))) (.fork (.fork (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13825564750) (.fork (leaf 1138779) (leaf 15033171979)))) (.fork (.fork (leaf 15033524320) (leaf 876555)) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875))))) (.fork (.fork (.fork (leaf 16107266160) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 9663832080) (leaf 9866182672)) (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92368640737296) (leaf 94567664025616)) (.fork (leaf 95667175669776) (leaf 98965710602256))) (.fork (.fork (leaf 100065222246416) (leaf 9664159760)) (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144))))) (.fork (.fork (.fork (leaf 109960827043856) (leaf 113259361976336)) (.fork (leaf 9664421904) (.fork (leaf 14698020880) (leaf 123154966773776)))) (.fork (.fork (leaf 9664552976) (leaf 15771762704)) (.fork (leaf 131951059927056) (.fork (leaf 9664618512) (leaf 16308633616)))))) (.fork (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))) (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11543085075) (.fork (leaf 12080021523) (leaf 12080799796))))) (.fork (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13825064979) (leaf 13825630286)) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315)))) (.fork (.fork (leaf 1794195) (leaf 15033171987)) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1204331))))) (.fork (.fork (.fork (leaf 1925267) (leaf 16107044883)) (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216)))))) (.fork (.fork (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680)))) (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 113259898847256))))) (.fork (.fork (.fork (leaf 10201292824) (leaf 14698086424)) (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 131951596797976)))) (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11544059948))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11678277678) (leaf 12080930868)) (.fork (leaf 12215148598) (leaf 483363))) (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))))) (.fork (.fork (.fork (leaf 13423108168) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 745507) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 1335403)))))) (.fork (.fork (.fork (.fork (leaf 1925283) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (leaf 94569274638376)) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176))))) (.fork (.fork (.fork (leaf 11274772520) (leaf 12550733864)) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616)))) (.fork (.fork (leaf 113260972589096) (leaf 11275034664)) (.fork (leaf 14698217512) (.fork (leaf 123156577386536) (leaf 11275165736))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15771959336) (leaf 131952670539816)) (.fork (leaf 11275231272) (leaf 16308830248))) (.fork (.fork (leaf 100067101294636) (leaf 11543207980)) (.fork (leaf 13087637548) (.fork (leaf 113261241024556) (leaf 11543470124))))) (.fork (.fork (.fork (leaf 123156845821996) (leaf 11543601196)) (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 11677425710)))) (.fork (.fork (leaf 13087653934) (leaf 14698266670)) (.fork (leaf 123156980039726) (.fork (leaf 131953073193006) (leaf 11677884462)))))) (.fork (.fork (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 13087703092) (leaf 109963242962996)))) (.fork (.fork (leaf 113261777895476) (leaf 12080341044)) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116))))) (.fork (.fork (.fork (leaf 15772057652) (leaf 131953475846196)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12550848566)))) (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 113261912113206) (.fork (leaf 14698332214) (leaf 123157516910646)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131953610063926) (leaf 12214755382)) (.fork (leaf 16308944950) (leaf 548923))) (.fork (.fork (leaf 1597499) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13825065019) (leaf 1794107))))) (.fork (.fork (.fork (leaf 1531995) (leaf 15033172027)) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179)))) (.fork (.fork (leaf 1925307) (leaf 16107044923)) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715)))))) (.fork (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13825065027)))) (.fork (.fork (leaf 13826023502) (leaf 745539)) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))))) (.fork (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 876611) (.fork (leaf 1597547) (leaf 1925315)))) (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990851) (leaf 13422518344)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 15772221512)))) (.fork (.fork (leaf 131954818023496) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 13825171534) (leaf 14698528846))))) (.fork (.fork (.fork (leaf 123159127523406) (leaf 13825302606)) (.fork (leaf 131955220676686) (.fork (leaf 13825368142) (leaf 16309141582)))) (.fork (.fork (leaf 15033172059) (leaf 15034179680)) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155)))))) (.fork (.fork (.fork (.fork (leaf 1925339) (leaf 16107044955)) (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747)))) (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 131956428636256))))) (.fork (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (leaf 16107069552)) (.fork (leaf 16309420144) (.fork (leaf 113) (leaf 17))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8df04df85f3c3fde176f1aa4823f416fa0c5d0bb587dac11d61eb306d985ecc3f161e4b0ff985e2c15360a491a80828941bc20d110488822fc175e0db9047482694127217390bcc8310c195208e10bc982a0c15b138c9865a8a32619aa0b809864c26cc17660db30bd98792c2f162ea09da4c7aa42f2a1f21044c8a5c42c812d4986d9879ca6a93224912a4c58fc6b2225f094a4c592c12961eb30bd98322c3d960c9904a083212549316b318d88982244931f1d048987b544b221f9b04ed8351c1b22172d06f08344419920c11048882d84117e3d31050682e0410b60a5b06ad8316c2cb60b5b0ffd8221c3d8e0847144485f3418c6290906298214c10661f6312a885f0a51131f1d1928899c42da93f098f808bc262d6609b305d987acc1b6617b306458792c2f161f191284c24e4195217989484ca024481226091f04c7c045c1317950f90834d24c130e130b5982ecc3d6617b3068d82a6c77e13409869985e4a48130d211c04c7954126928098709828ac1a561eb304398226c2e363bf18bc98afc61a66081299f8c283414aa38d11198824d26be3165b0fc3497c63e3a091304ed8351c1b220de106088244416c23d3105c08296c1ab6165b05ad87b1c108e26811478c7f0c104620f186c18260c5ee308531bb8c790c15b927718474826942e712b718fc18317266e30c8b0f598f5c61b16164b17504d5c63f360a8692b8c5904153229719e68879ca62e30d1d10b8cb344150d3e7185b68f1025ce30bf305844d9c611c20b089338c21f43f853a718bd587eac3d660db3044d82c6c5d61347186998dc4248e30b151c38c2bec51221efa9838c2b941025207193508b0c27f6326a11d084bec61702179b042d8356c3f360c5b05ad832ec3db60847044889a842fd20d9898d8c7acc16660d1b04094bac6556235209b58c5e6c3e220b809d58c346c18252ab185998328c182522b1868d85c6c3d6608730b59834ac7fa21f009858c33144f2120b1845682e3a7e6308ad0656858fa6e631eb30bb549cc63fe60b089d98c7acc17e52b3184c5829cc165523318bca88f027a6308af05d787fbc184a0bb906548269411d21f19064582a2c3d660db30b258212c2e723941056c4b0c63e3a0913041187f0c12860b431190480c645a20a8a9fe8c34841aaa0e349be8c5acc17661eb30bd98346c153635209ee8c7acc1a352dd1859e82b726ba31f1d048989a8410461fc304a182b743d060d3d042982e64158e1f9b065d48b461b66084a9e68c36cc15152cd18fcd8d3462f360b809268c22c44ea138d1850682954106930d18f8e8244c104623510fe14dd462d5a0d1c93a8c96443f360a3b19a8c5cb42de1235184698214c2d4a1e4312a8c260c15b93951848982b2418660b1504698214a5ca309130f728799410a60d8305694c9463e3a0bbd0b6a4f146130a17789628c2bac18b93451851582cac3d660a730b598262c3e020d211bc8c33a4193127918bff85c245d22177f0fbf83044732235918fcd896462f3637609cc8cb0444d423191842382e0416b60d5a9748c2d24752136918b2d8296c6ec13a919e4887e6c147622918b5685bc279230ac71480822b44e21249184ed82f6c51231f9b0b2d82e1c157635109788c2f0417013711859985e4a4e2316f10f1d8596c6d413311842382d6c1ab632809688c36cc13353511935088a041b3139119d1087a1a5223094504908a18412693e118fcd8596c2f360abb1d08c36645423081905c04c8463ca20b709108c24841c620d709608c26d419b609db065d82bec1b220d9905cc8232479020a5b04f08596c2db23b6091f0cf2041b313de18b8e8a1841c6a09210b9087c042d660bb3063987acc2f660a73068d82a6c15d62f209170c5c7411360a9b0f5985ecc2dd608eb062e8320c3fb93f618b2d8296c17013761860882e024ec3088305a94ed863d8e2901058a4cd862e3a0c6b1530836cc3efa0d7d0fb58317252c317ff1730829e43cf20c2e9730c5ffc3ffe0b970b3c8205a54c3086b063587acc1b660d1b064d8d484166608129430c5c741c260a2b069587acc10e6176b044d85c6c6a420b131b904f6863fc608730b8d4d6861b660b1a92d0c7a8c18b939a18f598322a53431775041a822ac1b660e2a9750c5e64127136a18f438fe024d431f1d0f7e82ff415b932a18b8e82bf43c8a08350515834ac3d6608730bb58226c2e362f219a908dc861666081306098258c664308a3062e48c8610a63d218f4182b725a4316e905604d4862e3a0e131f1085e4c14460e230ff14f8861a66166304094d88618b6094704614e8862cb61e3a9510c5c74155616ab0f59836cc14561f6b041a8a0861afa30218fbe83172404317530f1e82e0a5f833e410fc54df06156a0cb5049e821f415b933c18f5987e2a47830d210f804f7062f861fc3041e82e0a4b831f011ce0c317453830c73053982baa43831f9905ac4fb0614ca08c29760c26e4167136c184f487c024d831e4704888230a55831f1d048982c0c2e0617c29660c27c42ffe0d9f063f82c2251830b6d1a204c30619420b809060c2c7410461fc31ba0c7d4c186608529da0c28ac1c561eb306d982aac115616f50b3a8e5062f06244094a0c36cc2d553141871982c52428316a90bac4f9063d66164a9720c27c4121e098f05844e9063ea608529520c31cc3e0132418f80829cc18e53c41848982b1c6883081d0429491063e0617c29c20c27c43ffe0d17054b82c227f030cc9068e4be06172a165515c049e0617ea0db50bfa4ae0613e2171d12c082c24177e167f062e496062e3a169f0bcf83172630308ad10c0c27b41a393e8184f885c7c2e7e0b089340c7c741bfa16fd056e4ca061c220b809140c5e6c790317c105c04b2063e3a0819060c82e0415ba308186ad82d6c108d3f01850882e025e0309f10bff8367c13be0c7f1980c7c0416120bb31680c5ecc3fe5350184f88327c137e0b089480c244c2ffe22010bbf87dfc19fe0a9f06df85ccc116608529100c244c2ffe1f33065982acc17fe0b9f053f85bfc10a5) (ReplayFast.packedGroup 6 0x1fee9b6ac7904100222d51fb08cb563d8e3354916acc3042f42179b0b1f87e6c13b60c911aaa82444175e0db91a284dd567aaa24d093aac2a0c3f4a179295aac2b1c66ab24d114808f5562e8a31d896aac36e46f21355586c885e841a223e9494aac298c2f2531558b8e88454144a095104e482dc42de61ef304f987acc1b6608730b5982d2c2ed61e73046587a2c1a56291504578b254412a36950f808790463223ba5062e82cf4734a0baf0fa189b947d2b08bf1792858fa6d2b171d0f54883942ec209f9062e82f742c812c95860682c34111a08bf17dc858fa612b27b9069a482562e3a3b151a0a87c0441ca0c5c9d8ac5c743c823191170a8317413520899057c85ba41af1291585dc832a41531211598b28c7947bc92e158f8e82cf415ba098316688351c2f863c1594808fd843d8d341584d482a6419ca0b650f518304c1a360b1b0f59836cc2d6608cb0f8082d4413f13de58b8e8bb9418ba09a9054c836e46dc931e584f8823ac5f4a3a649772ce6946dcb091105d749b963e3a0add13408260c1702179b052d87e6c2cb60d470f638a404104520e58f5482d4415320899047282d943dd20b710b7987bcc3d660db305a58232c1af20af898b2c322c3d1629250f59821cc16a22d249d32c5dac11d60aeb0f5985ecc14e616f30ff9831cc6a021f010f6482d4416e12fa5935285ecc3d9227309dd2c7c742dba09a9056e82a641a8635a586dc82eba4b4b1655049a4e6961b720ae9064c4c6963f3621a58bcd8ef127d4b1fdd058d836cc3dd526a58bb5823ac3d6617b30b7987fcc1ae21fd11a80492963d5209a912e04a296184a20a49852c7f842e7120a5865482b627e4b0a11042c4bc96141a24089b92c790417012725849085c843e012b2584898a1a4464b174304294f4966f821f1c9692c2fcc13e635011c92c7b2416e12925864587a2c3d6608730b5982fcc13e62bc49d12c384c184a0bb9065482a6419160a8b0f59836cc1696089b0465835e42f260aa30b7c49f162d420b809de2c5b0417012bc58f808d404478b1fd11ee2c7b241ae12dc5855082e026b8b1f63056e497162e3a1e63064282f8c3dd225a09f62c798c2f252ec58b8e8384c2d66176b044d87c0418ba17930f5487a8c16660e250fee82d4c13d617b306cd4bd162e3a0a2b0715834ac16561eb306d9821cc14e6176b044d87bac2e36098b174c831727c8b1745189c4b916708a09129b22c334c10a52645865882e02748b0a871dc287a1a648b09130be287f1416292c4593408e5641969244584448e4a2708b0a3b0f1d87e6c2cb60ac70f4385d1c41820d1c9dc2c7e6c2cb6179b0f1d8c3045b0b2f110b784d616430a0e1292c2c37b410a5398584d1830b41b2a228490c2c322c3d161eb304398226c2e362a858bc98ca161a660c129142cdae469093c8584d082e02590b2761062e4d2161c26330515588304c1a661793044d82a6c3d6617b30bd5836ac78313305868d8e86416353d058f318220c2f2535058bff87ffc62720a210fb88c8143efe0b971860898162f363a058fcd8cae2540b0a0d113c4c816457216c1135c8c3042f361f9b05438351c7ff231590be74ffe66ff231590bb74dfe67f020b7f0f33834dc171e0c9f04df87fbc2c7e0afd0524827c41bc2091105d7836e411d209a5064c8322c3d660bf306c58592c161209390bcc8316411c23d30907cc26f415b93f798b8e85dac17d60c5d06b18595459b13379861282ee419520a99064582a2c3d660db306c58212c3f321758973cc2ee419520a83054c82d4c5a220a8a913cceee416660aa306098346c2e361eb3043985acc1a562fb9869a890244f7317950f804eee62e3a0e1314848798c1ac61793044d82a6c3d6617b30515823ac1a6a2eb985ca831726d730b63101c49ae63ffe1e97155ccb34465730a8718ac48ae612261fff0bd082684162e1e9706cb87e5c1702179b052d8356c3f36165b05ad82a1c1a8e1ec7042383474163a2681040e8856262730c8915ec484e615620b809f1cc7c74130608230b1e85f627473171d0b59831cc3d660a73064582bac3e3209a9062e4a0e613da303987088c5c2407309a306ca8e9c43fc61f8d066888ac257b317ff18ec85bfc2efe2ac10fa38332412b609871ba84c7662ffe1fff136c87dfc46520b96936cc7ffc49b20cff119487e5a45b309f90fb282f8a59b31ee90f5e4d3665a0208ea926cc7ffc433209e70bf38345c2e2e0a970f4b8265c3f8e0817048b8385c4ab20897057e8f1624ab31ead14ac4e5663f820b8094accf96462b30bed068e48566748208229f2cc2a1c3d0e1f9b0b2d85e6c170e3259850389a0471913c598fff822c4115a0a4905f68347460b30a870f4387e6c2cb6179b0f1d833c41bc2165105c0879042e220a1706dc823a4134a2a691f844866611623be89f4cc2a8c17c52e99870987a8c13521fdd054c8220c19ca17930f3182f8a6933171d06398a92414e60d631628482662e3a0e13051585bac481208350f808595417660c73152485ecc14e61e63054d82bac2f260c5d05518354c13521fdc9d0cc7acc1b6609ab0fd58f0662d1a0d8c960cc2d5418b934198b8e85ba43dd225c0940cc7acc2d653019864582a2c3d660db306c58212c43813be984f885c7476521fcd119482dfc11fe1e67069b82e3c193e08df04df85f3c3fde176f1b348378c15fa08fd05be831742ed61f6b0475829243d660db30bd987d2c14d61e4b0ff985e2c16120a250fa6824b41bc20911046882ebc13f20db90474826944a11366992a487b546b222fa89534c27c43d523b490f9085d841132246985848ecc4191528698f8e87f0c10460d431e904bea613b60a3b06a38364419e20de106888304412220cc905b085944175e3d3105c0836e411d209a5062c8216c61923b49062d87c043ff6088706908a224193217cd06458318c3d66294906c58ba8276533329119482e3a665331291194c22b472513d29868e82c741bda252985b68214a72530cc91494c304462e131298b8e8384c16fe08ff0f33834dc193e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d429261c800c5c0628c38f3185c8447fa0d349fa1c5ffc2efe26a10fbf49d0e2e3a3c83062e4ad0e2ffe087f1350829fa7a8717ff057d82a1c1a8e2e430b7f85dfc15660c8d15604b90e2ffe0c8905448890c3efe3243947689a8244870d2d16214f10e73fa3d029621cc10c70862443846482c52708729011b4887b1a60871f1d048987f943dca0c1106648387419a60b81042d8296c1ab60c5b0b2d82d6c2f8e1ec704238214c15ba09bd06de824ca750709b50b6c8278265070c1305998fc0a79072ab10b518fc0a6907176b057587acc14e60a2b06398bff27e070e1311708aa126e070d1b0b8d87acc10e616b306958bff27a07171d14308e3445ffa0b951ce04a40e1a5a17cc9881c9ff447fa3e038f318a0225c070e130f808800c17662a038f3185ecc44070a9b0bc94f00e10a60ded04994d00e2ffe1fcd07168f1343ded3003845c8216240072a4914048bff63e022725163a49ff6126a0835139282e54693123fd971e8384a7bfb0d4714fe85d1a6bfb3c810b4c497f6157623e09cfec2954522129fd8fcd8d3f263fb1eb31738487f61c2616f306f987acc14e6176b044d87c6c787922fd8439827ca79fb333d1a804b3f618b608ba9a7ec596c1576317d06cc4a3f63e3a09b5143e483f61c26176b047587acc2f66090b0fc587fcc2f160a9b06348d4042f2608e105418aaf262fb1f1d0bcd82e1c17020a19056e499f63e4a1669058a82bec3df61f9b0b2d85e6c15762dc505cc4a1f62f360d5b0fcd82d6c148e0d47042382e0c15ba1e4305e148ef62ed608eb057587acc2f660a730fc5828ac2f160c73061a879543e021f61155ec2b6419b209b90fcc4f2f610420b80965ec2ee42d520a98925ec5dac4a7a1eb30b794c2f62ede0c451f1e4fcf63e4223c0979ec27c41142333d0584820c47b89333d84e4835c416e20a310f2887c024a7b31e51c9ec272412a20b70989ec5e641a71213d972685bc27c7b3a8d0bb74b8f614560d2b0f59821cc2ed6089b0b8d8f0f6607a1792961ec2ee415320c990b5482aa46831303d8b8e82ccc10260c1306b18cc824fbb1f1d04da8241c1a0e0b870f5a820346bbb0ad5056e4977617c2093110f64a77649ba38dd048882ebc1b7208e904d28326419161eb306c58592c2f320de1049c49376193e38dd8646879944aba1f1d05c382f1c78820add068e8790c130e093304ad836f43e8e1fc292aec7e6c150e0ded068e4c576141a08d490aec38b415ee17450ff78ca7415223504952ec5c7450ba1ee91a0c83174689a176b0f59859ca50bb171d07098ed243e0216b305d9831cc3d6617b305398322c1a360a9b0575832642f260c5d067282a8c1ac60be2974ec36e411d20c991da48aa766b1a0c8a994ec7c744dda35ed13f68c3047c3a1f9b04dd8e3b43f760c5b06ed82d1c1b220bc3058685e0c2e861e43045f82ebc15ba0db9047485b746fda0c989f0ec7c7413b617bb06a38364418720bc30586822a42f0617430f21822fc175e0add06dc85b74153237ed9cd08fde24fdb179b052d87e6c2cb617bb06a3836ec6ed935ed8f8e8dd842f361f9b19864c7b6178e258c90f6c5acc1ae61f010f2a8b4824ddb0b870fc38211c3f36165b05ad85eec1b760d5b1c76cb4b4107128ed842382d6c1ab637609fb6c2a6c5edb17b305d94ddb610720bc30ba18216256db17cd06088c94246db1eb105c04f5b63e3a0a3b06a38b63461820ca1042d8296c1ab60c5b0b2d82d6c3ff608870f638211c48da098316e889eb248db09130458830741a2216910be18a224106617cc93d6c5c74731a091105d7836e45aaa24a5054c4d6b612260e2d057b8ccb4555a1f9b051d82cec16d22fcd06c18ee32555b09130bcd826ec158e30c10429822c4194a0d830b78858ec3c760c5b0b2d85cec3f761efb1b264ccb63e3a0a5d04c18d4b25a5b3f2505c04d4b63e3a09131d66858f45f9a1f9b0bcd826ec158e30c10429822c4194a16f10b1d878ec18b6165b0fdd87bec2fb20b150532821625f9b0a3b0bdd82bec1a8e3dcd0f72822c470993dcd858a830e42fb226cd18608264414b617c30b2d832e41b7608589366c5d242de13acd9fa687e6c14760d4705e18208c161a091104618251c18b6085b1ec64fd361226179b0f2382b1c6182085315aa822c4194a0b0d0b78878ec2cb61efb0ba382c547d820bc29726c5cc41701364d858a8299410b20b690bec4c9361b7208e9064c4f136427216f09626c358c18b9344d8f5485e542c81384d848982c542de20ca518608214c14b6165b0f634ee3610a61ec70b2d8296c7b1b30c116c6c22c42de1358d940c87c024b1b0c1d04994e63619160a8b0f59836cc2ed6089b0f758d4324d1b166504294ea3662aa0af70be4887d4181a0b0d0446822fc2c7e2df518068b2544e1a36e49786c2ccc15460c129386c36e415321ea91a284cc36167617bb061c858f416d1350d8b8e87c741c2609130f818260c1b060add042982cf42da60c5d0bc9826a4172a0da30fee4d0363d520b81054c828446b49300d8b8e85acc18e61eb30539828ac15d62bf5869a824d4172a3df58b2a831725beb0c8b04c587acc14e616b305958b25243eb36d50b848ead46f6a30c10bd0832842f36085b052d8796c1ab6163f0fcd8316c2cb6095b05ad85eec11f60d47045d82dec128e0dbb0f63859ec108e290105bc8d1d4115e291506458262c1a221eb30539822fc2d660b2b05068c25258eb1795069a4d1d63e3a0911068882164117e27b516da826f41c3137b59f9a8dd524f6b1f1d04898c34410463e3906c18bdc25b6b1f1d0489826f415ba08c315028f8e410660a330ff782f9415093ab5971a8ad543f360d47196a8596c14b60a7b0bbd87e1c16f22f351f9ac285449a12f358f8e87f0c2f862681041e858fc15ba17bd06de82e041c220bc1045f8a8143fde17450f424b8d63e3a30c10bd085e6c10b60a5b0f2d8356c2c7e1f9b062d8596c12b60b5b06a382dec3d8e167b04238a40416f21fc30be1820f415ba17bd06de83444169208c9045f83614540a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8ab04f98262c16122f3d04e4835c416e20b310f28825442f120d890fa085dd41932089905ca8d76e17720a6892edc27c43f6e391305f68a96c14560e2b069587acc1b6608730b5982fcc1b160d0b0425822ac13e6272505848ccf413921f4f05b8831943ca209510bc482e241b12174f0bba834b4172a0d1d06348361c557a0b5b06a78996e13f63a5b8f9282c5254b709f1144d88e4c703616b304d982ecc601a2a490f59836cc2f6609210b7987cac1a360af30b5582dac3fe60b0904e48c66c3e9e299b981e8d9aa633709f10b8e8381416621e710bc4836242eea0b9504ea831741bc2173d053187bb44f01289b8bca85c841a69209b84f885c741c26381b0b59826cc17662a490f59836cc2f66090b0fc587a6c12361ff30bc582a6c2ec60b090bc982274124a08e104b682ccc16a62abd120dc2a8c18d1381b93928e0243e01301b84898214c11c63a9314818790c2da93beb92488e1c41b2208c911754f7ae48122ffc96f5c7ffc3c8a084504a28a5844ed60c8d1748859dc3f6e0c6512488e1c41b2222eb858a883ac3f360b871a8882aec2cb61e8710e1483ae19b62c111d4182ff44825276b848b8205c17ce1f311b71828ec12761f9b04ad85e6c170e16bb1fd8485ae3e0608c915354b9ae485629089b35c384c17662a0315244a9ae3e3a1fff182988aac3d722e610fdc831e43c8a2dcb050b8305c411629090631890ac122e26ab05f38db8c14761f9b06bd85fec3e0e098505f68a40c3cfa1fc10b6a49aae11423f8b18068814c68a122ab8b8e8384c3ffe3ccb040b8791441162dcb14848318c485609171f158db8c6e960be7064182ee411423f8b1806828ac40a61eb311c98efca7c570a3b0f1d87e6c2cb616db063d835ec158e0bc70f7d8ff2c1629242b87098798c777217931fb68fcf27f97091304c285a1416f208a50be08214c7526174304484b72e2e3a0e1304418594c16660c13068d85c6c3d6608730b5985dac1a563f3d12d28317279971fff1f05831644316374b042282514122e0be70f988db8a6e970e130fff8822c6dc60be717258594c16660c130b8d8dc0c10e61e550490834ac12692e4b8b8e8384c2ffe3f8b0515838ac1a561eb306d9821cc11361feb0b8d85e4c631616829fc5c9e2c3caa0921049a49e2e2e3a0e131b818bff41766300d0bd985c84153633f30bc98c62e13ba328490c5c28ec12761f9b04ad82e1c2d7626a105cc836643cd2317c9645cb42c691731030f2a8b80c4006179514614822e3ffe08b105f3826c4122e2d0b18818902c3caa0b9512614b42e1c260d13044188ff4693227fd0f2a8bff27c171fff060b82a0c190622d31ab98adcc51e632f310058edcc4817171d0fff826c44de609169005c7ffc43e6237297f9c28ac3d66176b1df9c226c52aa0c5c99f9c5c741c261f011a418800c17660c5d0bd98298c440521f38b8e87ffc6dc60be71379cc40c2caa1e5513494cbce14761e3b0fcd8596c170e1747135082f0a51e716c30b8882e042f361f9b065d82ae41b313b73845882f9a56e71fff042288dce5ae609169eb9c5c4417012d738b888bec26ae71fff1a5982ff44d4216c305c385e1c3f0e08470fcd8316c2cb60b5b051d82cec19760afb0be387b1c1ab60b151ad982914108a0945070b8245c17ce1f3104788b2041bf216989ad9c2e043c821eb105f68244c3ffe17c10b4c85da4114a0df90429823c412660be706318800a696736330fcd85b6c3e0e1e4705a48332411221fc10be0836641576165b0ba38a4cc17852d338f8e8244c10661fbd04614a4ce3e3a2e33046187ef452052e3397498244a6c671f1d0fff828ec197608fb057d8351c17320d99058a82f0c18fa2bd3048b89b4c108a08211ce988a4417cd2bd384898b2041032096905c085a9465a6085a9ce9c5c743ffe091713698790469062c4d100149b4e17020919167e8216a65a71f931b1048b4e4aa63f530fcd85e6c170e26a1041185d1c41a7165b12fe4fd4e150e0d470be18208c4d421efd0bc38316c128e08c3040e8944a4aa70cc90b888b94c4d4208231f29cb3441a8d2e53848982e1c3f0e1f9b0b2d82bec150e0d470f6382c54123a17c3066988c9260a70c8d1dc94814e10020aa917fe8acc4153127939ac88351a772725910fcd82a1c438523938bb582bac3d660a730515831cc3e0224090f2a8ae8c3f6d2e9384198a40a6d270ba3060949a4e69060c5c9d49c244c10a63c41049948a4e1c260c13068d82c6c3d660db3044d8266c16a617929f89c2ccc75612f1386df832346ac527138489826d411a60b829989cab043e8e0cc91689c256c130e251386968347272270a5514308f10c126a0963152489c926c2729a10bba879546b1a1f2a9909c5c7418ba0c690bb587acc1215241392718f48c3e3a17ff15a18fd0c191a0b9f0b7f82b74137a0dbd0bde85a6419760abb0fcd8596c158e0bc70f7d87a1c520226e29b71c22b42de126e384898232419920b1504998214c19a60d2d070e4938e41c628ed1fa14a38e4e4a380917fe4838e2ffe2c630b7f82acc55820d470ba387e6c2cb6179b055d8d7f26ac717ff053f8ad0c15660b871ab88c48a7cc70b870fc387e6c2cb60a870f638a4047f0122638fcd85e6c65012c638f8e83224151231a3056e82e1c3f0e1f9b0b2d82a1c3d8e290110e14ae8e4e4a093499d1c28342caa3da38555835ac17d60bf50f5e8258c3dd931a38f8e8244c137a0dbd0bde85a6419760abb0fcd8596c158e0bc70f7d87a1c520208c9066482c54123a09331b224dc8e11460c129391c7c742ffe0add1350827f4127d3d2385c38211c3f360b5b065d8356c6bf93123848987eb410da091c9711c5ffc191a1f0d049f4e88e3f160d1b056c87d9410253c2384f88384c1b5a17ad051b823dc1aea1f2b12e1822aa5f8709f1070982714178a0cd70697879dc19b21f8b04258970e3d660db30b59838ac5ff921c386968fe027d870d4905844bb0e3e56166b1361c35b42ee93ac38b8e831744e8616a31f524f30e14760a5b1a014d30e6b22) (ReplayFast.packedGroup 6 0x3faf850689eba5f5f1fff14c78245a4f5f2daf0b598d2646cd623af8f598228c7e252daf929b8384a6b5f1fff14c78205a735f1fff15e78c6be531e0c9690d7c5ffc505e0d1916e788f3c3eee1ef705068384c2dc6232f053b835142cee2f2f11fe8344c3cc629089797cbc945c121f0111c985acc7ba2299a9197c7de44a260a870f438261c3f36165b04ad85fec3e0e0ac705e387dec3e8e16c504d8830446036288906298a40c18c629089417c7ffc6f9e0cc514c782f9a5f9f217112894df3e5b9e1fb693e7c283472253bcf978b82c22579f0a0d1acb4cf3e7ba20bf291e7c7ffc17ce2dcf84628f9126b9f0df310fe829cc1a661e630f8d8204a7d9f090b0645829a4113126cf92678944a759f17950fb082d44175209711667c59045a921ef29267c2a1c409e09869467c5ffc3ffe370f19c782e5c192e0ab30ff682434571d334f8b8e85acc18e61eb305398322c15d639a5165e83172429f08730f454f93e2e3a16b30bb58b0643e013a4f870c82612549f17510fb082aa44ae13c4f9f9e87c042f2a0e349227c7c743f8617c3041e89c4a409f1f9b04ad82e1c158e1f4710384ee3e6be21ec695c7cc63c6d61338f9f8788e3e15660c8d16c7c2fb4531d358f8f5982ccc15463ab094c7c9644631f1f9b10c7c2a1c4a253e8f84da82e042f361f9b066d82bec74b609e09147c2284649a2c8f864587a2c3d6608730b5982fcc13e62f3c9f87c5ffc5e1f0d11055f4dc3e2ffe1fff0fba828345b2e0c7f05cb8a7dc122a2901056385b1c3d8e1f9b062d8596c14760cbb045d8221c14b627f70f8e85ffc73ee1ef71acb830bc69860bed0b1e85a64542225f693fbc5ffc73ee1ef71acb830bc74220d9905f6897de46da3b969cfbc22b45b1929f786968d3da63ef0b9906cc825a459012ef7856387b1c3f36165b065d8296c742122f7858a87e6c15f52cf7845687bda69ef363705f68244c2ffe2e3719db829942e921e6506328f9dc185e35970f7b85bc414761e3b0fcd8596c158e1e8710bbccb5c10a53e779a6185ff41226327704298314c6bad3277856385b1c3f360c5b065d822ec110e0cc71a6187c7414ba163d057185a6452060c21048c4cede3e3a09130bff8c4dc3dee3597061782d244b221f9b065d82bec150e0b15070e8334c182209111bb08216c14b60d5b062d8596c16b608bb0ffd8221c3d8e084715b68214c1b7a08e3056e824642c7a1698929bc8b5c1a2623fd14714c4de116216f11f1bcd64414752e378bff8e8da6c6f17ff1e1b8e8de52c235970f7b87a44740d3c3785f685ffc51ae0c531aeb8b75c2cb60a5b0f1d82aec5b1a1ef71acb82514185e3a111a458207a5baf289704894d75e2ffe174906328207c108a366b116b87bdc2de21e3b0b2d87a1c65af0b6d070e48b5e62061e5517fe8d20c6e063a869c6bc79a415b928d78f8e8244c2ffe25910fcd828ec19762d8d0f7b8d65c185e0d9905a48304412220b81052d8e95c2cb6167d0f6389b4c11c608529d2bc216c18b61ffb04438a40c5c0e16d49a2bc5c7414aa286119508cfc4172a3f9786398a92414e6096316284ee5e18220911170382462472f0d8705ad827ea5b2f0ab31a0b4d65e13e208a10b228c0347bd60a2b0715834ac16561eb306d9821cc14e60bf30685822ac13e6098b1d8b82c22512f1efb0f4382c5419a60e1c978bc7e146679371785438f8443d0d3b1784e4835c416e21e5104a885e241b121f010fa08985a522f171d16aa8e6941b72333b0f804d85e3d0e0d1c930bc5c741932089905dc829a4172a0ddd0bba4d05e13e20e130fff8fe9c1b5a0bad0bd687fc4152e0c8d0f3c8934411ee094510b3828ac1c560d2b059587acc1b660873053985acc17e60aab0bb5822ac13e6098b13928d59c49220dcf1db387c042f2a1e75042087e0415322767847282dc276cf1e550f7a82d041a820c990472835c26acf0d9106f082d843dea2f810f3a4859e5136381b0b59826cc601a1eb306d9822843e5616ab06e7892441b220de105b087bd413aa1e749fd3c27c42e3a1fff10b58b7ac66f6254705f38e44c7a762961040b8ff1c5136381b0b59826cc17660c7318068a9243d660db30bd9829cc124216f3048587e2c1a360af30ff985e2c15d60b0914cd82724122e0b310632879c42ca209510bc482e241b120e171b0982e5418ba0c6919f98298c557a0b3311498305c3e4616690f9282814162a097b062d85bea7f8f09f10fff828ac1c560d2b0f59836cc10e616b305f98362c2ed60d0b0425827cc2e36272505848ea1c1392091705b8831943ca209510bc482e241b120e171b0982e5418d22abd060b87c94162a0afb0f7d87e6c2cb6179b05c382aec7f6125478fff8ca1c14560d2b059587acc10e60a730b5985dac2e36098b05f6822b4116236e3051d878ec3f36165b056387bec3d0e0e1d1d438245c18ca3e870f5c8b9843f720c791f9e8285c182e0a9905548d1427d0f09131f1582c5411c636449d43c8ff4607a3e029943c7c743ffe2c0714b08205c17da08b11b71828ec12761f9b04ad85e6c3e0e0b870f2385aec4d420d9905cc8b81c15ba0d3d05c08cbcc3fd20c2114994b81e3e3a1e7d0b3e8a40a740f0bed0456822c42de23911068e4b01e13e2171d0fff8346448122e090f8085acc17660c73152487acc2f660a73063187e2c1a361ff30bc582bac53360b09048b831943e6236e3051d8f8ac3f361fb9063c87cec1af61f07060b82614124a08e1155e85aa418ba0b3d070c8308456f70bed14814cdee191a1e791df5893444bb63d3b1e5d890245c1223930f8085acc13662a490f59836cc18c60c8b068d85aac16d6091b14cd87d3417da0911063b836e42e3a16770632826c46d760c5d0bb1834cc182617dd0f8c87da41a5a0985068e8d5c41af536bb8b2a8210c14c608350f76837844f013cbb8b8e828ac16561eb3053985acc2ed6098b1f9e8244418ee0db91cd28d14466770a9906d4831727a7709f11c8982284601a3deb0515838ac1a560b2b0f59836cc10e60a73067982fcc1a16)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e730455879ac3dd60a1b04f985c6c2c8262e12eb093584115a08f6b170c27c42e3a0e1315278794416a250e106d685eb43e260b7506418317417460cbd0ff15438613e2171d070985ad4b2c20b09046a87b242d7a1f3d065e835c42c9209490f2485ce460321f6506929f5863fa61792aeb0c5c74a0c24d618b5a96584aac308d532b0c32f48ac30e131a388204ab2c309f10b8e8384c12aa4341062e8320c3fba0b750bc4939863ca60d6cbb30c5dac11d676410f5985ecc1a420c8b0fc58306c1a36178b148a8b2f419322d55066087e641c6a093506ca87ed410ea08d90fb2834946d2550618fff8263c2ebe6d80bfd0c384c3ffe66a10f1b8263c2ebe1f13054b85cfc77fe08f70450834b49b421eb30b5987c043c826da184f68c5c29b43171d06458306c1a362915165e8326418ba16bd055e838d43fc60d9505d15fa867d7e352106418349411460b3305a959a869e420a2104508fcf42d661eb3068d9d282a543171d07098a924556217930f698298c8b0174a1869699304914253813dc09d304e5824800a450c7ffc2f6e0b7705f38315c3eee3159113182a1a9e43470131608322c3d161eb3043985acc17e60acb04f987c043c820d2d04f885c74db820db1330088f141612098904e4835c416e217d104608594412a20e3504ca82e5418ba0b3d2ee099882ac4333bf17cf598863e3a09ed068e82a1c2d0e1e8704c38361c3f360c5b0b2d8256c16b6179b0f8382e1c158e17070fad87d1c13f663c125e09ff042d2a1e9504e65ff069f82328105308be7a9f831f1d0bff82944116e0ab705a682b74187a2c30a5e0c29bc648a0d450f7758f0612261fad063682532bb831fff24e05b7063ffe09ed068e82a1c3f36179b0f839c704958249c1868887f9ae3831f1d0fff85a543d2a1f1705bb87b34139a68c105888318c2fa216e904d78269419094ac1ba6082e02e5831fff122285a5ac583171d165e8326418ba09e92660db4043e0174c18fff891141bcd64c18fff8343c1a3e2445058b5a3063e3a16950f4a827bc2d6209cca060c5c7414560b2b0f59829cc2d66176b04c58fcf4b8017b41864c87d041ae24b418f6494d02e68316d11c9254d0613920b08b1a0c249411b143418b8e87c843ec20aa9071a82a6412aa0c8b0545831743d660db3064185cac3ce608ab0f7587f742d6a164104c682dd2ec83176b057587acc14e60c8b06398fcf43e020aa9054c549062e3a08a1069a824d4172a3e4f0f598322c193216bd066089a4af0830a0d23008288411423f3d0b59831cc3d660a73068d82bac1a5a4b813ec08263c2f6e7b819d0385d1453360a0ea5c0c5d7c16ee53819d0385d14533609eebec0c7ffc9b026d81922282a5a9b031fff12228f07c740e0be6a2c0c31742d460c12acc0c27c42e3a17ff0fff944048e020b2f0ffb8329c115e0c17055785cbc10520ab305068c034c8020a2b069582cac3d660873053982fcc2e160aab0bb5827cc131629173c008bcf4579e1ec906b882dc43fa209490b2487c041882089905f485af4117a0bf4a380c7ffc177246010533830dc151e095f045f8325c1052338eae80d60041c256d018b8e85acc18e62a490f59829cc19160aeb165e83264e2030abd062e54406bc020bb923008a7bc117d5e018bff87ffc115e0c17064682abacc032c8f161e518062e3a0a0d18069900414560b2b0f59829cc2ed6098b2e00cb2f419320a99062e82aa46d81640197928f82288031e5306095e00677fe0876ac00ce8941a262dfea400c29242e122f9ea800c83fc1612400184e48c8427fff30c10bcd8232445ed27ff8b608218277ff08ad12224affe55821f1d04da8f7027bff317f161e4b7fe2e3a29151d128322c3d163585069987acc10e61ea30bb585c6c18ba0a63040948bfe3fe62f6d167fc2fcc3fe61eb30bd98322c11d62916907fc7b2418620d7097bfc5bcc13e61eb3043985acc2ed61e8b148b4f5fe13821ec10f424d5fe3e3a091304da8808252ff324d18bfc384c19161e8b0f59821cc2ed6089b0b8d8c0f42f261e6315f84b1fe2ffe1fff148082acc3d8e0b970f7b8596c14b630c09bdfc7a84170127bf8ba282314198a350499dfc36c4657e25bf18df4b6fe1b661ef29adfc7e6c2eb525bf8bff87ffc15663abe98dfc2fb42d822fce9f5fcfe5c2e392ebf84238b0c26d7f2dc5184089a82757f2f0f05cb4aafe2ed60c5c995fc27c4141a300d15e78a58474be28e30515834ac3d66087305f9827cc16122f1704e48251416e21e510f8088844527d253f85a287d1410dd293f90af8837c787e2dc50bcd8296c3f36165b054387b1c52023f9e9e1fc5ffc3ffe0b97048b82acc18ca0b4505f6827c43ffe0a2b0715834ac3d660db3043982fcc1b160d0b0425827cc161209c905b8825443ca2178906c482e241c2e3613069682e541a3a0c6906c38aaf416b6265b060b4837e13e217ff061787d3c156625db152d8351414560d2b0ba787acc10e60bf304f98e4f41611215f87098b17c5c960b330b298304a74bf171b1b81821cc10020d2b1c0d4b17e2e3a0e13064182a0c7f162ff314044817e72a225129fcfc2fb44a252f9f8bff87ffc5b3e16ff06cb82acc191a1e7919894b67e3ffe28cf05c282054142a09e514778303459de29ef1c4f8af3c55de0b451a4f832347f5e09169a4fc5ffc7f5e081e9c4fc5ffc3ffe271f1577833143dee0c8d05f349c7e1c2617ff1e0f832343dee174504628207c19de22790f908fcf41a42366b17808344c16660aa316e58389412da22929e0fc384c3ffe0be70ba282314122e0e17113c87c847e7a16b31b358d2643d660d13059982a8c5b960e2505ca88264452529ef8bff87ffc6dde0b9704868325a6ddf17ff064683434157d2aef8bff87ffc102e0c8d06174b3be2ffe1fff063f83234152d28ef85f687ffc571e2c6f14c782a5a6edf17ff0fff82284601a3deb0515834ac16561eb30439829cc2ee60aab0bb58206c13e6098b148b8ed9c10221ef506fa859542c852c6f90d78e6bc3ffe35af05a28bebc635e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x78a99a418eb0ab1531ee106245a2a613da094313ee5c2a63e3a17bd063e87f0a815309f121949dca4161223c526605dca62e3a0bf30ff987acc2f660c8b05d9823ac19322cbd212458ca63e5a3f80a194c27c42e3a0e1306f882384124a09c906b882dc42fa2165104a885e241aa277493b648322c1516168b0f59836cc2f6616b305f98362c2c96176b05f58226c1096099b05e587c045e2e1e41365887d041a8269c9056c82364115216a90fcc83174147208430b9c82cf43d7a1ea506b287e9418c6179305a987c8cfb9245c906f7879bc1a8a79c90fcd82fb4431d7dc986288235c3eae0d453ce4820143f361e7aa2e4c7cb4557179c98f9d835ec749d69c98b8e8384c15060c830bc9831743f061ebd0f6982f4c2dc976c98b8e8384c19322c3d0fa087c042d6609b305d987ecc669e1eb306d985ecc10e61f8b057987c2c18d6178b054d82eac16620be90fcc82a342eaa0abd046c8233415060aed0bc95dd268e920c990fa0933028e9317ff0fff8322c1516168b0f59836cc2f66172b0be5822ac3d5616b50706835d419067e48a2a4c27c416121ec905b8829042ea209750f3a82a0c1ad97e4984f88238413920b710bc4835443f2a1e74a324c5c742de609f30f59821cc2d66176b0f4597002849336c1062e5f1263e5a3d24ae24c7b5413e2171d285887dd4c7120b010b8085e443f220e09048485cdc2d6e09710b79827cc1be61eb30439829cc2ed61e8b069587c6c19322cbd062e82af4c821638984f885c74b8121f15044a8325410ba0e1f06af82b7c17be0a01068085a741b3a0e350515838ac12560d2b059587acc1b6617b30439829cc17e6170b06c58592c1036089b04798212c11560a1b05e5827cc2e36098b064c82a64522a47090b2c8796414b21f9905ba858e49e120b0904e4907429e130e130f6485b9414a63408a384c27c42ffe550935048238412b20b090f649f8241ae20a430b24820c43c925a08aa84c27c41c260a8306ac85e4cfc120b0904e482dc41aa20ba319425f82613e20e130f64821941ae216e504188592413a65a09859c82fa2d41308d905ba85d943eca483105b88263418255c0984f885c74dd624df10514824a41c1e168f048082e7415320c8b054587a2c13161eb306d9821cc14e60bf30fe58212c13e60b2b2ef882c2441fe08d5049a838d43f6a08750fac577c611c2092505ac537c613e2171d07099dec49de266f10fb082aa415320a8b06d98212c3eb20b59050182714d7c14ef1870982e4c177e6be0b378c27c41c267b7104e285a7c2fe20c09206094904c1e20e3505ca836543f6a0875243897e443d660c990b5982fcc2ed61f0104f48ae02c1e35f71064c8b2f4b7615f71864582a2c3d660db31f278212c19062140bdb8c5c741c266be10501832742e2665712dd88326419161eb30b5982fccd9621f00b2b8d21c43d6616b305f987c0484e21ef304f9837cc1b66087305398212c14361e8b069587c6c522a0935071a821d41b2a08d905d187d941825427184f888f14161208e104928272411b20d71042587d041b660a8b064c521c63ee616f30fc5828ac126a0e35043a83654906208d8bbd8c27c42e3a0e1305e28340cd7c15bb184f885c741c2616bd06609d9043e020c5d12c085acc13660bb305018340c3d660db30bd985bcc3f16082b0ff98235441fe0b09047098d02dd63171d070987ffc3f3a0a23071185e5cd16252b10f598346c3fc552b18b5987c04e1622d55058887ebad96309f104608330419321e8b0439827cc478a4930b458c2aa4153270b19ed087a2aa163171d0709904c42f3a1f9d05118388c2d261e930b5b85afc141a533117048814c50320a2aa998c27c4a26209350515834ac16561eb30439829cc2d660bf304f98262cf6821f00a498c2c2413920d70a898c7954c26337030ff1504c62e3a715133e8900c419160a8b0f458262c3d660db30439829cc2d6608f30425827cc165660310506990041a6a2e090514824a41b2a48310bac829d416b148318bb283094124a5410b018c323ca6a140318b8e8326415322915165e838a4155256d0b3e8c27c42e3a1f15044a832541c3e0d5f0f2f838d4141a0a2b0715834ac3d660db3043982fcc155608ab04f99fb44161208e104e4879d483a3178905b85fb4613e21ec906b88592412921ef4ab68c5c741c26535105069180447260a0307018240c1a0609930b8999d4419821f010b5982ecc3d6617b30fb985bcc3f160a2b0b3587fcc1a6a0d9527a882384e6822f80a7a8d8d4411b2092506b659d46126a0a2b0f5985acc15561f0105a0827d2a6a30cbf238058d462e3a0e130b5e833043e0276410b59831743d660a030481832fc3e560a0d06ba5c54613e2171d058085c042f221f910b9b820dc12e20a0d0b79827cc3d6608730bb587a2c1a560c99165e824d42d7a0c5cae28c27c43ffe6be10f30825841a121fc7049385e9c18020e0105f882024b7c208a1240892e42bf230a8b0f45836cc10e608f30425827cc11b217650612950429723171d288891a442ed61f6b047587acc1b6617b30fb985bcc19160a2b068d82bcc10560a9b064c8a4548ac20abd3348825c42da20d95071a8c5741a696691858282cc28d23171d062e91c4499220a2b059587acc14e6089b04c591584157a0c98a648c5c74c8220abd06b1832f419325d01071a8322c15161e8b06ca87acc1b6608730679823cc13e60b310b68825c28e23171d068d82c6c2e361f1b0f59836cc10e60a730679823cc3d160d2b06f983264522a1ee90b5e82cc41c6a097106ca85b42a223171d14309004418ba095504b1838d4126a0d950fda990441636171b0f8d836cc10e60a7304798212c3d160df3046c8a4542eca54118b6882dc2c823456104098226c16661eb326d052046190616a9165e880c43eb140118bb5823ac3d6617b30fc58346c15363521069282a0c11b15be19dff8289ad7c3171d3c2090304ecc27fa1040085e543e421f610554838d415320c8b054587a2c3d660db3043982fcc2c961fcb0b958226c1736) (ReplayFast.packedGroup 6 0x7a852722c2ff46985764585a287d1417de096f3e2287c0494d23acf05a8820c42c8268851f405f1162e3a0c731b35829cc1afa2c50aa22c5c741c267c850f8085acc18e61eb3053987d2c1a360aeb32c29ae143e8a5385062e8288c1a467339057796e163eca16f8b5c2c5c74c70a0c5d29c2c35f4bd0963858bff85b9c136e1e4f0fef837fc11fe0ab32cc2596163ffe179725d48325ab30b171d0bff97a1412fa0d7d062e837fc191a7a84af42dda149752173f19f95da162e3a0e1305118388cc2617a8584118351c2e8e1f9b0b2d85e6c15762dc511f05f2162f2a4a6924425b2161a8e17473a42c7e6c2cb6179b05c382aec5b8a3510b442cecc42ce5488584f885c741c264b052e02836b42f5a1e750f95822ac3d660db30bb5838ac18ba0d7d144d52c162e3a0e130bff87ffc18460a2307118348c2dce09b70f2787f7c13fe0dff047f85e5cc2620ab30646825f410460d470ba387e6c2cb6179b05c382aec5b8a35110fa282bbc184a0b510b7c859041996087304b9570162e3a0e13240287acc2ed6089b062e85e4c1afa0a6310015201613e2171d05158a26c800b0d7d2b345ffe62ffe1fff04138323411cd77f98f8e834a416521e98a3fcc27c42e3a0e130bff87ffc138a0bc504d382b5c121e091f064f87a7c1b3e179f0fcf8345c2e3e0c8d05598283497521f010bca933e412fa0d7d0411831741a8e17470bb587e6c2cb61eb30bcd82e1c1576167316e2859046a220b510fa2831ba99f30d351b81838ac1b661e7304258286c2c820b590ba882d4419ca3692a07cc27c42e3a0e13331c9f5e4138a0bc50b4f85e7c2e3e0cd9050687e2c5f861eb30fbe835f4557d7d798b8e8384cfa726a7904818340c13260cbf05069e9e43f16084b06258292c3d660db30439829cc2d660bf30f79825ac195645490f805e9e619b20b650fac5a9e613e2171d0709932e42f2a4eb9223c836b42f5a167f3d5482dd43efa6e98a23cc384cab724db9058985afc141a6bb921dc85bcc3de60df30f59836cc14e60d8b042587c6c557a1f65399c5aee63d920ae504729cce46b4275a8a1dcc27c416e21751235c8bb0a9b73171d1810996e2ab73666904f8596e63ffe6eb90f59828ac1a6a49b985068299c117e0c37064b82a3c12be338eb75cdeae413e14eb984f8835f4f55272b9235cc7accf5730bf32d3456ae61a4a2abcb55cc596c14b62dc4b95cc5c7414560d1b071a832f474460ce50409532e62e3a1f010b5982ecc18e61eb30bd9829cc3ee616f30fc585bac1a36178b054d82bac557a1f65241883654e67266a9062e835f4f55252a0b99cc5c741c260a23071185f8afa73171d07098249482720ad9066c826e41a061f9906c585e2c3d6617b30b7982eccac7141398fc58212c3d660db30b5987bccac7340010f80598e613e2171d0709822a4b4b217f10ff88249413925d59381c8240c193a0cbf3b2c828343d6616b30f8085e548002559904ba5c0e62e3a0e130bff87ffcc9b20a23071182a741bfe08ff0bcb85afcecb20ab30646828343d6661310b598362c2c96097d0f8085e5418820ba9200082bbc3de609f306f987d141b66087305398282c109608ab069587c6c3f120975061a85f8c14da08f5067a8359419ca08d9069687e64163a17390f4387da42cb60abb0f4c5936613e2171d283487c042d6609b305d9831cc3d660db30bd9829cc2de60d1b0f4d9d96412360a9b057582dc43efa17dd0bc48a924533632853f5085d8abab3171d0f4e82674113a0d7d3b2c87acc2d66089b0f8085e54800209f306f9821cc14e60d2b0f8d995841c6976598b798242c80020b7104a8831a2b4b3411904f88384ce0b209c505e285a7c2f3e171f050692ea43e020c410fd4896042ed61eb30b7987e2c95d170598b8e8384ccb32090304c985c4c197e0a0d25cc87acc3e56166b04ba835d41b2a0d6ca5ccc27c42d660bf30f8082c242f2a0c410f64825d416e2559996df822aacb3309f10b8e8384ced320dad0bd6859fc2e7e7aa9050687df41aea6e99862e8dcc43e55769984f885c741c267b1905118388c12460b130b5f8283481321eb30b5982fcc3e020b090bca831043d920b710f79836cc11561fab0f3585dd42f1a0d6ca04cc27c42de60d1b0bf182b9416e20c41338cc7c048cd20bb2bd8cc27c42e3a50690f8085acc17660c730f5985ecc14e61f730b798346c3fe60a9b057582c2418ba1ec90fbe85ea416e252a10b68504662e3a1e9d04ce82274d3d2171f0b9f9cba41afa65e9380c87c042f2a0c41071a832f4b0321eb305f98226c7d0245610f6487c6c16e20a7306f9560662de60d1b183882dc2e033171d070985acc17660c73152487acc2f660a730531832f43ee616f304858346c3d360a9b0575838d4a54217930bca85ed490620b33120d82d4acbd3171d17fe824d4197a2a48b4f4c27c41c260a0d227482714178a0d7d25d48bff43e020e2b0695831041b6608730425827cc95d32767046c5cba613e20a2b069587acc10e616b305f9827cc3e020b0906208e49289d309f106be92ea4f5522ffd0f80828ac1a560c410f59821cc17e609f32dd45dda61c2609cf06e78353c119e09570fe7828bc141a4ba90f8087d842f2a416906be8595474be2ffd162f8a68414561eb3044d9158414c6179305299100282d309f10b8e941a494d26a690641959a618ba66698475919a62f661ff32d34c292416116a69b554949a294d31e51166790002a4d3171d2c34831743efa3a5f17fe8ca0c1c5608a306d9822ac3cd626c2ac34c5dac477a1eb306928bb0aa0d309f10b8e831043f525fa9862e85dac11d61eb30bd985bcc3fe640012dd4c2dc43d920b08a5d4c5c7418e6300d0539835f43efa2c50aed4c2bf4db530bb92e24536a619ea0974bad4c27c41c2609b30bf98212c11561f010fac85e54178a177506d682c22fd5323c50f6487f442de60d490f598382acd531f7d0b5187f72f553173f05068f08ad553171d3c5487df418ba176b057588ef43d660a730bb285bcc18e60b712254c5d443e01))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x165b05ad9f7d63d8e2ebeaefac2bf4806a0a2ea6fad7bd43fe617b305d982bf4d3aa0a2f06b882d143e8a0c1f0577828c4f5aa1f00af7ac2bf4145e0b450fa28307c15de46f584f894bd416e20d7104a89cbd610620b08a97ad2d0413e162f58ba885e343f560db30f799000413e2175105b885e343d9231fd0bd55a3d615fa0a2f34ea972d415de1f4536429ea143f861f030bc19d5d41002172139ba82e041c224b5524f25cdd614b60d5b0b2d82d6c3d8e0847335a8b0c4b8297575b55a901d42de61ef306f987acc1b660a730b598362c15560d0b042587c6c3e020c690bf187d94d0ea2dc50bcd8296c1ab61f9b0b2d82d6c150e1ec704238b0c4564a16bf0fd7834b43caa17e1068e833b417e9687592488364416c24b55155e85aba80eb0d710be89d6d43e021e4105c08216c14b60d5b062d8596c16b61ffb04438251c3d8e084716188ac9451122d3315bd5d6d613e20bb30bd987fcce56a2dc5052d8356c2cb60b5b0f638211c586266b50b5797054ceaa23c51b3859ad61226267d06c1828cc10a56ab5851089c94e56b249106c882d8496aa67550b57572d6f5aa47353a1a828844e4a16b304d987acc1b661f4b068d943542d9617e30612835943df20bb104428307c168a37171fcf51cd613e216f30f79837cca3aa1eb306d9829cc183e16b305f98592c11961f1b05a287c042fc66c850f20835943eca0ce50fe187be42df2178304a8822a416120b810bcd8296c1ab61f9b0b2d82d6c19761ec7042387a64564a2c310fb487ebc614a16beba1ac35c48baa1eb3068d943542fc60c5906b283394bfaa5c15201ac933c1a5a2180afeac28c4442223c537aa823041a821f41060f85fcc168a0db336428792c2d560b6b0fe187bb42f060bf50b9c85afc3e861faea2eac5acc17e66f550f805a75613e21ec904e49a352a3ab16f306f987acc14e616b3056587c6c3e0217e305188359411097ad58b909cb52b5ab6c850fe182d0c6ba172d585a8993543de60df306d9829cc11961f1b0f7c87d942fc564d584f882dc480021ec9346ac2b94161233cf399c5435612161f4b068d821a4b70a17e2b7aac27c4478a0b7104a882c22ceab16b339aa87acc3eca0d1b399c52d561192267cb9aac5acc17661eb30bd98242c3f16178b06348aaf2eaab561534aa94554139e0dcf325291e52d2ab09bf045f99294e8a951558fff99294b8aa4e550b3390154152d4e5594cd94a84549247152d2a9e15414cd5a558fff901541bce1fe7058b87c5c2d2e1f972400571562ffe0c7f055f9d156533652a1152491c54f0ab2c5f254a94154172a4da9041a5415667e60c692d5c5015615660c8d3bca879fc8f2a1ebebbcadee543c6e0c3723caca66ca3297b95b98a9d654e72a299b24ca5ce5613e20e1306d682eb42f5a098f0baf8859c2e7d75958f8e8244c2eba1f5d05818597469867a84a4cadfa5412be5195a9508a9248e2a5694bf4ad4a8454924715334a82a3cad2b0de1254a59a5670e2324506f092a543e7e4800a54ac27c42e3a2c5f1c89992541be20925104d8aaf4650a17dd06345925613e20e130b6882c243d921e7104a49bc5413aa165517618344c2ec56f158b8e820d417ea0b950b9e831728e2b0e13178685e4c67e61ea319425cc56168a6d150f7785fbc13de0a0f24005b456ea2a175f14cd5d456533609ad04c78227c90017915b6429ea143f861f030bc1837842eea0bf50536833b4123a0a87144887a1aac2b08e132529f054135a16670f1b8263c113e175f04df879fc90017c15ad34827c2b82b171d070985ffc3ffe66a524f28380c1206099306c982d9c15fe1eff05bf8265c197e0caf0559832343cf20a0d2df29de94bb521fceadf2c27c411c21f610f8085acc13660bb30f59836cc2f6616f30b5587fcc16121ec906b8825242c920df4a4f2c27c41c2617ff0fff98b942d261e9306ff85e5c2d7e16af0f3c82834ed0a0afd3bb49749411c21f61338c58b962ffe1fff24b283034141a0a670f5f822fc2e3e173f0b978325c157e1e79055995594beca77a536d49dda2becb171d063a821d43ec21f010b59826cc17662a490f59836cc2f660a2b068d87a6c10560a9b071a9fa84197a08d4aab2c2bf4c94a77692e9282bac3ec23240a4b2c27c4b8ca0afd32528a584eed2176b047582bac894a1eb30bd9829ccb34a16f30ff9831cc3e0217610fb087e041a5e5ba8ae32c5ffc3ffe34832bd28269c193e0d9f0fcf8345c1a5e171f064682acc3cf24ba90f8087d84ef4a6da904675de961a3244a4abd2c27c4a34a0d1914b091294b34a65a50515834ac3d6608730b5982fcc13e61f01200087e04b75165a58b8e834d4cbd22eb8acd2c5cfc3e5e4ba90fb087c02a34b09f107099dda4b3020bad0bd6828241926376f0b9f59a9613e2171d0bc887e442e6e16b7041b825c4141a16f304f987acc10e6176b06958afd4c94b28210b8e51296ba4a16af0697832bc3e5e172f050692ea43e0217953592929a413e24725069a91ae41455472584f885c743efa4004b592c27c42e3a0c4129628a26c3efa0d7d2fd4574962e3a0e13207c8280c3e060a83064190d141152171d070985ffc3ffe47c507118348c2dce09b70f2787f7c1bfe08ff0bcb85afc15660c8d05069da1412fa08233d428351c2e8e0b450fa287e6c2cb60c1f057785e6c15760ba916e287c04133216b304d987da43d660db3068d85b2ce6720d650f8251f162ffe1fff31a293b14134e0ad704878247c193e1e9f06cf87e7c1a2e171f064682acc97521f0105d4831bc3e8a7a851b5f892441b2217090464830447d1d4ec58fff92d142f2a0ba92ba294b1451360d7d2c6282a5ca0d152c584f88384c1c560d2b06d9821cc115609f320009cba41b5a17ad0f3a563162ffe097d06be941a42cce1e3704c785d7c137e0c7f167782accf50957458fa2894fc1ade096f1645835f4a0d14b458b8e87c04a70a39c0b1a2c7ffc937143458bff87ffc8ff254450606828343f6a0a670f5f822fc186e16bf0b9f8325c151e095f055f82accec8a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbf50fcd9a1b28a7b4fdd0400827c42e3a583d389ec2834601a3a5f10af8795451c60a2b069587acc10e60bf30bb58226c13e652f522b082dc4478a0d71058487d041a820d890bc48d84ca87b0b95062e8298c2e7a3da2ac1ec7ffcf9b9683d85439d2143d0d703d8b79828ac1a360e3506098230415ca0d70a7eec7ffcfbba7cdcabeec5c741c2616b305f9826ac11361f01297a85a342f2617512e6e5f7761c260a0d18068e97c42be28e30f80828ac1c560d2b0bca87acc1b66087305f98226c11561e6b04f994bd4eb1a0b7120008304c2ea21f81273085dd295bb758d11e28304c1be60a730f8d5f376671e0c96ae6ec2dc4c5ea0df30b51829cc18ba1f1b053191582b1bb171d0b79828ac1a36581905b8838d415ca0cbd22c05bd7611aa0e34a7aec2834601a0a0d1ef58af3c1a5622fd11e25ad7613da649d04be9fe741a324d1d232e5f5762e3a0e130b5982ecc18e62a490f5985ecc14e6090b06458346c15360aeb3ac68317418265e5d853182af42f260c99044c82a8c6bb5465da1ce994744a261f1d048982a1c2d0e1f9b062d826ec170e0ac70fdd9d274107a17c30fa182d0c10b2085306528f8e2e0bb34850b518328ced39405da14e96272ff3b1fff136790e74102d4f9d8b8e85dac3ed608eb0f59836cc2f660a2b068d820ac1536639daab0838d2873b0d2d181c5f676933a1eb30b5982fcc13561f01297a85a342ea20b71230682e32933b0a2b071a85c74690a16a3062e832f4549244a92c0c5da762e3a0e13214e8317416aa0e3505158a0243d660a63314ec226c2f25429d8bb5942343d6608c10515838d2e93b1f1d345482b72c93b4d1d18c79e276170e6d1cac4ec5dac3ed60aeb0f59836cc14e60c8b0515820ac18e639a5046a8f13aae3b171d0b5982ecc3d6617b306458346c153639a5054c9d63418ba17dd06095b476158e2c30a68ecb44c3e8d751d8fff82bf4102d651d8fff9b6a4182d791d84f88384c3ffe0dad05d685eb414121f13064982a5c1a22621ca70ec7c74122608230fe18360c13060b4304a18214c771e0adca90eccc444d41621d8b9f8283497526ded317287c0418b217953ff6825f415fa64a506e785dacf50a1eb30f8187cac2ce97fed8b8e85ffc74be28e30715834ac1b660873045587fac13e61e750b3a87e042d060b7104ee82b9418256ded8b8e87954b5da3a5f14718ddbc14560d2b06e787acc10e66c85055585dac13e63b410b7a87bd4172a0d41062e835c42e7a3070ad76c25f415fa64a506e787dacd90a0db30fe185aac2f0616f4a676c2fb4431e1f9b0bfd87c1c3c8e288914995a3b62ed608eb0f5985ecc2de61ff3297a9bd52bedb09bf125e992929edb702d36d68288490da6c6d16e29ea14d90a179b052d8356c3f861f9b0b2d82d6c2f060afb054387b1c108e2c3115928817c16fe1e67069b826fc2ede0baf3252825143efa0e2d335a87dac93ca508d0457836cc10021fd10fa083504137220fd0f2587e942e716c6d8b6082e0418c235bf0bcd591b611920cc9058a88e5c1a39686d86a39563290db0b8530368373ca359606d84f887d144a7e1f6f06b785d5c154e0e2d3252942342ed608eb0575820c43d6617b3053985bcc3fe60c731de75b6b613e27f8d23569bab4170a51ad0fa2894fc3ede1757055392d32a35b09f104ab87f3c2e4e5b4d0ba75bab69a5a728d04ab87f3cf55a174ea356c3164df997aad86a797a341b2227930570837843f8609110bc182d3c13e2094506be838b4c94a176b0fb5823ac15d61eb306d985ecc14e616f30f858792c3fe6178b063994bd42f32272506b890cb43e0240010584820c43c92648ca196c79043e823e8f0f5287ce29a5b2491364290134c51a0d910fe19bf3416c20de10bc1822bc16ae0caf045385cbc128a0e2d3252828342ed61f6b047582bac3d660db30bd9829cc2de616ab0ff9831cca5ea27252252835c43caa0a3105fa824bc19da371712895c0b63e3a09130581820bc11de1f453d425bf3613e24dcd0f30825842e4e0d67060082a9c3e8a7a850f8187df41afa64a5190985dac67820cd8a6e6d6b34d29a0957069b85d5c3e8a2491202683644106e094507169929416c20a0d335285dac3faa0dd50f598a8843e567914ad66c5c741c260a0307018240c1a060c9d0fe787dbc3e8a2491202683644197e0945071682d841bc20a0d2fa6970541baa448d14a0827d2be9b08010f2a827d415561eb3048587e2ce31a0cd8ada6c35143e9e4b4db252838b42ed608eb057587acc2f660a730b7987fcc18e652f51392835c4b29b2f17397a5a53613e2698d04a287df41afa64a5071685dac11d60aeb0f5985ecc14e616f3048587e2c3fe6178b063995134e89a2abd047087d84161223c50f805d136a0d20c68aa26c7c0c10460d470fcd85e6c650237252ab25c13618e60a73057599292809b33112d6a5fe3613e20e1306d685eb4177e17bf06e7835bc3e8a7a851248992943e060d910bb582d843d661f2b05ba82f541ae9758d9a388384aab1b17830fe1596362e3a0e130bce82a4cb619698db2528a7044e49718d8b8e87b7418d1618d84f887d8411c23300af46c7c74122609db0fed892443f360b5b06a782e1c158e08c714785ca362e4e08a73146dea144922387106c89b2361bb22442a646c26e45d822fc1046c592361bd21f38a246c342c10960cd90bc0831a2911b09ab2046836aaa11b176b0475902363d6617b30b7987fcca5ea0d70bb86c5ffc3ffe0e0d0b5a859d2f61b0a8305a956c362e3a0e130bff87ffc3f3a0c2305118388c1a4616930f498339c2dce09b70f278217c3fbe097f04ff82a7411260dff047f85e5c156608290f3c83234ffea5a0d069f518363de60db30fd5568363e5a540cb506c5e6c14b61f9b0b2d82bec150e0d470f6383474104639510fe155036a01a3e6318ac82a1c3d0e1f9b0b2d85e6c64b1500d930289f12c01b0b21071087c02ffeb1ed533fa827dcafea0afd051755fd6174230b0b3fac36c4128a68f50506977d42d7d4bf596e28296c1ab6) (ReplayFast.packedGroup 6 0x1f7f0f3c87a5acb2717ff0fff99f8cbd26177f0fbf833fc19be0dbf0f4b879e4f7c55e938bff96a4c122a0ab305ff8377c14fe16ff3df156a4e2ffe69130f5c8a584ca2650932c499d24c17fe0ddf053f97c4ae9271fff0f3c87c5c2d2e1f9725895624e2ffe1fff05cf879e4162d50938bff87ffc149e1e790ff357c4e2ffe1fff258982adc172e087905579dca48c9223c5353152c4e13e21fff0f3c87ee418f20de7050b8305c5efe772911e298a0aca2717ff0fff8209c3cf208e6b489d044c3d0216890bb387b9cf7c54113bb09824dc1b1e1f5f10b88c48aec271f1d3d098237419ba5fe2bd09c7c74e4267be30fae9204ae4271fff04af834443e2d421384f883654e0ba1e6d0b369da742d46703d0f5982fcc11364add05845204e2ffe5fe33df1822dc2dfe3e53156057f8e3ffe0db70fcb9df8e3d7e0d2d141c59f8e13e2713d0b8e5ef8e13e2171d07099c58c3caa0b550460833042e82508d062e82e54dac616f304f9837cc6b9e1eb30439829cc17e60e1b044d87a2c3e36758d22b08304c2ec61ea30bee82f4c1ba608993f5482c24131273632ee185ffc3ffe60e30fbf8259c166e0a9f0f4b822fc2f9e4ffd148087b1c2cb60a5b19405838e2ffe776305598239c156e0b9f2b105dd8e2ffe5b6329b182a04da0608e6adb1c5ffc2dae6d0305cf5cd8e4a7e5482a9b1c5ffcac420ab706ab900d4186d6d6386b8825c4139252f505f987acc3ee6703d0b5187a8c2da171638bff9318c11ce0ab7052782e7c3efe3c15253188f14d4c60bf30f59828ac84c56a63a1418b30294c717ff04f9821cc1a564263849a82834157e0d2d36d05318ed0c62901055987b1c12ce0b370bc78fd82d0c759a326e185b5c153e7ffd33d1829bc974635cf3ce187bbc168a0cceb3d1c35143e8a1eef06679ec0cb5854ba387099120c15ca52f53d8182fcc10160ccf0f59829cc168a0d1b0b4d90a8c3ddd59a38f8e8384c1a521f290bc79f70c2fee7ca30fa282d14181e0a0f1ae796b0c8dea0ae505f98202c3d660a73068d85a6c85472f0d25615f28e2e3a0e13289185bcc3de609f306f987acc1b66087305398362c2ed6089b06858212c1a561f1b3ac6915841c6a0935060982e54141a1fb5043a87c8c18ba0a8f0531834b413da1793068e82a8c12a616870607831a418b62abd04bd87fdc3e4a17f8a891c27c42e3a23c52c1182e541c6a0a2b0715834ac3d660db3043982fcc2e56089b045585c6ca5ea0b093ac682dc41b12178906098277416ea1775050685ad2b04760230f59828ac126a0a0d2ee15808e2e3a16b305f985dac113652f5062e9d6341ae21f4106a097704151e0a0d1d2f8204c14c6173d19d15f70e9eba5dc3aee082a3adb871f2505fc5370e3ffe5b430f4b9cb0c1a2208bebce1c5bcc13e60df30f59821cc14e6176b044d834ac3e36758d071a8304c10260b9505858262ceff95ac385188d73c1ae14ac39f628204ae58709f10b8e82834975209351d2f828ac1c560d2b10af87acc1b66087305f985dac113608ab04f994bd48ac223c505b8835c46a021f4106a0836242f12543d0bba56d0e2e3a0e133f219fe0c15ca52f53d8182fcc3fe6080b0f5985ecc14e60a2b068d823ac2d360e3522b08304c172a0c5d06b19e10afc87171d070985bcc3de609f306f98d73c3d660db30439829cc2ed6089b068587a2c1a561f1b3ac6838d48ac20c1305ca9dff418ba7843853185e4c15466043129f822249779604386ab9520cfff97f8391e282dc41ae21f41051882224fffa4483129f9520c9eba7c832d41827c42e3a429d071a828ac1c560d2b059587acc1b660873053982fcc2e56089b0685822ac2e36098b058485ad4eb1a45610609836242f120b7504ee9dff2b50709f105ca9b20c3d660bf33141c2c24850709892b105f20e3d4e0d450b535b20e19163ecf05dc83262a9071f4f06a285d3a8907171d070991754deaa68ed0f598202c14560d1b0539838d45e1a169b05ca85e4c8ac20a63062e5ec0ea5ea34d93afe5ac0e160e17070fcd8316c158e168729de5f40e13da24cf068e5b40e2e3a0e130fff9fff414460e230b4985b9c153a099d0bcb9a754fc06097d2d865f80e3fc60d1b058d85c6c3e361eb306d9821cc14e616b305f987f2c1a161e8b0695837cc1ae274033601d0bf444221f00ba01d600ced0a1f01050685e54deb95803840087d04deaa433d0517822646bb60c98bffec322497795ffda7ae9f772dffb47fd30fe53ff6d90a4dfcbbfec5c741c265e5d062e51ff62e3a0d5507188f784a11a488d05ca8365418ba0a8d04b18cd8419994dfda90e9aef2ebfb171d047294bd417e61eb30645828ac19320e3504f48bae2c3fb171d3fbe87c042f2a3de104aa9f3f43d660bf30bb58226c18ba758d217e837cc14e61f1b207e50bf6a00209f0be7ec27c42e3a16f3068d9000441fe0b090ff98202c2f660a73047585a6c18ba758d207ecdc8c6a417f7d8b598fafc475e37d0a7bedadf413e60df30439829cc1a561f1b31ce5adf65e7a0b710620955f411aa3c4f0595829cc1316291705f482262aafb171d3f3e8f13c1a560b2b0439829cc2e36098b22b082af411317e7d8b8e832f42d7a4561044c8853c2e35667d8b8e85bcc19160a2b068d838d4ff7a29172a3e85fcc10160db30539820ac2d365560aa3ec5c74a5ea2f3d05b883104113216bd046a82fa418560a7304455fef62e3a09b31524836cc197a082b046a59ef615d64f9d053985e5454816bbda5fa90132977b0d6121de5cef613da091ca9dec244c1a5a3d28a1dede474d6ba453d04be96af48b7975bd8b8e85df419fa0c5ca2dec27c4c94a176b047582bac3d6617b3053985bcc3fe60c730f8090004b4d176bd870985c941a2609530bb185f8ab57b09f10fff8790415fa64a50bb587dac11d6508d347687acc1b6617b30be887f4411820d410b7985aac3fe60b09297a82dc417124f6d064b828341a5a7d3d05438261c3f36095b05c382b1c3e8e1fc31592933b2867b683d1fcf5f4f6163a0d1d05b6833b47882))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa992dc58322c2d1617a50f5985ecc11360bcb3ac685b92ef57176b047587acc2f660c8b0fc58372c153617190bac9d6342c7216e4bed5c5944e0960b81222982f442fa209c11e2885fe2f3571fff35959d474dca60b7d044b85dac15d60aad0f59829cc2de61f8b063996aac14420bc93d1556aae17921fff3d1598aac45720be6b155c7ffc16e216513cc58385c62b20a870b438261c3f360c5b04ad85e6c18f6173b04bd8591c3e8e08230f818d5fc6e4a1f0123d987d8415b2445304129e7cad6571fff28958f7fc122e5d01070b835141a5a692b0f6a82f24d41a7a2b1e4282f9c1492618ab495c7ffc112e0bc92e28544ae3ffe0a213b1582ab42d5a0897045082f9aec571fff05e49e8acb8a20896bd15d98ccd8555a2b854387a1c130e1f9b0b2d8256c170e0a070fa39174ad85731590f438596c140e38c8b215c20a41ac208893d25560ae16e20d5127c5520ae2e3a0ae5047294bd4b3a60bf30ff987acc2f660c8b068d823ac15320c99040985f74e2014bcb8b8e8322c1516168b0f4587acc1b6617b3043985acc1b16172b0bb582fac113608f3042585f2c11560a1b04cd82f2c3d56171b0f809d634e1960925047085b94de9616a927a5831743f2a78cb04b682a0cf61a770d046c87b8c3eaa1f990f1c87af2f1970e130bc982e8c17a60be2b865c27c4161216d10fe8859c2fe970b6d0fd183532de97674b0b7253d2e2e3a16b30bb590922ce970e13180c89d5415b15b4b854185e4ad697171d070985bcc1be61eb3053985dac11361f1b3ac68bc348ac20c1322a5c5e4c14c625a0aca5c5ec4f315694b8bff87cac2fd616830bba5852e12260b1d1ba083472bc970a8704c387e6c12b61f4738455992e2f3643933e255e92ea4961f4704ad8261c7f3d724b84c18d712a49708230fe18effcc8957c4b852d8356c2cb60b5b0f638211cafe5644bbbd996834d8d9784b864587acc1b16164b189e5c12e2ed608eb0f5985ecc2de61ff3297a859c29f1709f1297a82c2416e223c522545ee2eb6a66352adc5c27c419520c25148a8cde419160a8b19a78b3fc3d660db305848362c109608e1155e5e62ed1da71d2acc5c322c3f161719056c85ba4c319618b84f89192481520aa92000891a41531768b8bff87ffc16fe177f0fbf823fc3cce0967069b82cdc171e0c9f046f826fc3d2e0dc934455d22e140a1ff9045485de42e321f6904c25a22e2e12608aa445db1b4da65708b85c382b1cafe5608bb7f985f3cafea0af704a297fcc3daa0e2d2d05828844e4a09210b9085acc13660bb3063987acc1b6617b3053987dcc2de6090b0fc5828ac3e560d1b0b558246c3fe6178b054d82bacc94a299b0ff782d14809a628d045f822bc141a7554ad05d554cda660aa116e295dcc2f360a5b06ad87e6c2cb60b5b057d8351c3d8e08472bf992794119208013df197db4c0da4f6d041282c52bfe771b30b1f5bfce1a327bf30b609b4caafe7082328e987f0a8fe727bf12685efce9be65d32adf9c7c7414fa16d4a5f9c226c15361eb30bd98322c176608eb3ade8a45a9be717831f298208cc1e649f329d95e7ce180a4fb305025a7cedea63280a4f9d8bcc15ee30c1042d8296c1ab66f53062d8596c16b6088704a387b1c108e08b115928b4cc1992172d0be658bce1b62577304888332416920b8110d28216c3f360c5b0bad8221c128e0c61169982cb42f9960f38f8e821f4a7660a210f229c1cccee65773b7a982e02cee71f1d0489826d4f0e61735059a89f142f36085b052d8356c3f360c5b0b2d82d6c10760b0706438291c11760b7b04a387b1c108e2b2528e982b74175e0e1916998230c6afe1e8306dc828cc11da0de105a485d3417a26fb30ff789dc42c961e4b0f59836cc19161f6b37298c932f0e716d50bfd87e6c2eb60c60b839c5e846182085b37a98316c3ff616d4b7d9c351413094fb386a285de2ef670c1129d955ece19520c2504fc51ece2e3a16a9055489702d767173b04bd9114c140953b384da82e042f360a5b06ad87e6c2cb60b5b066d8276c3d8e084706c89474c2e1209e0b8d9c7c743ffe08033b5987d74116e0d972759c9e4c558176b38fff93cccd66616d7068782a7c3e120b17041487e84136a1f2d331982e0419aa0cb506038281c1c0e0c5b0b2d82d6c15b60bdb0ba387aec1b22082304f085f0413b20998a799c7ffc1b1e0dbf0b4b820a43f4241d318915acce3ffe5233059b85e3c3d2e1fa10596958caba673e530fe15b4ce2e120c1104da82e042f360a5b06ad87e6c2cb60b5b066d8276c1a8e1ec704238364410461fc328e982782ac6737613319c5e6c1ab61f9b05ad8201c1a8e084722e9548ce3e3a1fff2c19834a416521fe7041487e8413320abb0b2d87a1cc65158338fff93f4c1bce08290fd09074c3e5a53bd05639b74c3d8d4fd385e49cf4c85a6179b052d87e6c2cb60a870f6394f4ae7a741d32ee954f4e12260aad058e8a3041a395dd38f968c562dba71f9b0b2d8201c1a8e1f8722e9c208c7a4a1fc2ace9c2b94a5ea33cf06095c74e16a21f00a8e9c7c7441e20912a0e9c2a1c3d0e09870fcd8596c12b60b87050387d1c10467c490fe15ab4e3e3a0d9905cc9c2a41a7a0adca169c368417017cd38fff8225c977a7d93325282d143e8a176b04758245c1c2e1eb30bd985bcc3fe646f4a069c2ab4163a3e71068e5bd4e2f360a5b06ad87e6c2cb60b5b06a39f7d2b6a70a8704c387e6c12b61f473c4e58d4efaa6455339de5f54ee77a0b6d069683474aca66152aaa9dc94cc94a6ffca2a9d38741a8e1f470fcd8256c158e098730a9c244c16da08530bf68944adca7171d05be823f418b95653856387e6cb4a54653856e859f43d315a5385238351c3fea2bfeb929c5dac11d60aeb2c2987acc2f660a7304e485bcc3fe60c7336015114e3e3a0d3d06b45614e13e208eb284685ecc18622730b029db40cd3aa1fe3068d87c6c3d660a730b5982fcc1be66393057787d141a8a0a2f179e8307ac7277ad522ea50e4e3f360d46bec9c29242e125620b6c9c5ffc3ffe) (ReplayFast.packedGroup 6 0xc630592825b410260c710fc45dd1e2f0631590543837843f360d7b0f238344412220b4904648b4cc101e0d8506dc89dc4141d75478f818d5fc514a0c0506075e51e1a5a6146aca3dc51c2c8d6947aee089b02928f1fbb38a3c316c2d0e3158b0a3c244c62b20a870b4387a1c130e0d870fcd8316c2cb6095b05ad821ec1af61e47056387eec12f616470fbd87d1c13f64e0704be90a1c18b256870407836e48b0e17c306c18214c870e1e65058a8c7b418c60a1304718283c2d8a324d0fbc8322c3d660b4b0565825e4b97543878f728c7b411c60de105078269411d2337119265161e12261783066185f6417ca1ee506528214c10660a8505078269411d2784b192655a1e12264a87066185d0c2fb20ca5042952a1e122617c30b5c8360c4d1942878ffb82ee4c60e2bff0be18913c18a61f031abf97704151e7f0704078cde42d720c0f04f285fe2fe0f0e1319a78b3fca5ea4b0705078b0f4e20e0c8b062187accc5394b07b2358303c1a8a17f8b183c5e0c8c0e0a392ee08244c11862d330b69828cce20e0a0f054283514744a0c0eb883cb0f4134a08e9064587acc2c960de10b9c5381e10461fc30bc19a81c8c0f080f0fa185d0c4d816a078489826d414727c0705c187e4caff57c0784898360c10a60a3304199dfec141e600737298c93419161eb306c58592ccff560078fb5823ac1b6617b30f2585e2ccff577fb84d883612aff75dc1046159fee12260c5906c185e6410a61743273d8203aa7f7082330a587f0a87f717ff0fff9adec172208510b2b82b5c1bae1e370f9b822dc156e09b706db8379c15660c8d0f3c90a6c1a5a66fb045097e6c3fad66fb8f8e9ac0cf1f626810feb9d96c186e09ed068e82a1c130e1f9b04ad82b1cc3361f47052e828f49f8178fb85c387e1c3f36165b054387b1ca77960fbbfb59ad2cc4b60d7122ea9f16c3d661f4106458326411320ce53bcd5adee2ffe1fff2aad8279c2fce0d170b8b82a5c132e0d9705cb85e5c3f2e0ab330bd82884114208970b8687cb452b1617b8fff9ccec12fa5b3b333d92cea9cf70db904d2823a41a71667b8fff85c34ec362605392d87ae41bca17e5040a87ee418f20a17060b87c7412261fff3729823f42ed61f6b0475833ac15d61eb306d985ecc10e60a730b798322c1b960c1b068d85b2c3fe60a9b0ba5831cca5ea758d2e6d8c564d8560a870b4387a1c3f360c5b0b2d831ec1af60ac705e3830ec2e76097b06e38281c8e760e1704bc932ec13c65cbb048b9776c10a61fa32a9d87a0c88a60add05028338c1ba27daaae5dc269411d21f04a65dc7c7412260d7105b885f442ca25f3b0bf18318ce9161fa304318214c6ee27d5aaf9dc7c8c174679f3054183494115277aaa39dc384c184a735aad9dc7ffc3e5a4b3bba8e8225ae6771fff366d8385c1a5a1fff329d85c3453de765b044b554ee16da0ad2b29dc7ffc4c0a725b249d90d6c112d493b8f8e8244c3ffe1ed513409496c3d720de50bf2820543f720c79050b8305c5efe334f167f94bd4b9b63159361582a1c2d0e1e870fcd8316c2cb60c7b06bd87c1c158e0bc7061d85cec12f60dc705039676c122e5ddb042982db43f460ad30f8187a0c88a60add05028338c2ca20dd13ed5939ac16e15ddb8f8e837b411c609330f2182b7410aa28c90f9a5676e134a08e919268a5fc19160a8b0b4592f2c3d660db30bd982aa43ec20b4b05658226c10960bcb04bc9d6342e0a6f4b04188249470815cdb8516960aad9b71fff31ad8225c2e1a0e130fff87cb4e4b6525b0f5c87ee418f20a17060b83094522a334f064585a2c59fe1eb30bd994bd411360bcb3ac69cd6ec8d627550b7258d6e3daa435bbb2d9356afab70913056382f1c78054d5b94f7838b4fb25555b8bff9996c5c462cef14f78323411420dff065b8313c1b3e09df057f9d96adcb708590fec5396e11520804bb2dc2bf41c5a5ffcb32dce10c5b1d465b859185c8cdd355a5b8b8e8384c5e1a454ab92dce814170d525b934090a6ac4b70b5135a582dc2f8b71f010b59826cc18e61eb306d9829cc1a361f0b057585c7453362a492dcd82af417d20db92b8e57e6e853626810f968f98aef376b4b22ea82dc43d660cf91d5856e6e2e3a1f010b59826ccfefa2a493eae87acc1b66089d06458346c12361763044c85f746509599b98ac82a1c3f36179b13e29b0aac3371f1d107c89f72fd370bed149457a6e3fda3038b74dc2fb41a3a0a870fcd87c1c16920dccbd4dc7d1cb537095b04c38c56295370a0d18065ca6e3d6657dca94dc2e542f2a3418a14dc7ffcb136761b06938595c2fce08292d06891144162488aac4dc5c743ffe1f15044a83254174e1fa70f6b8375c1c3e0d5f0b8b820a4b41a0a5f0f2282bf4488a1fcd318d822b41aed631b84f882284f7160e350f2f828ac1c560d2b050687acc1b66087305f982aac115609f3297a9fb4416e20b0906c485e243ce9761b8fff9a86c2cc21fc704149686e1a5a2444b50dc5c741c261fff27f58288c1c460d23054985a4c3d2616e70b5b826dc2f2e08292d06834fc488a1fcd32c687914bfd608ad04fb57fae1b6208a1302953fae3ffe642b04f38379c1a2e0a9704cb8209c3c8a1fff36f58305cbc960bc91fcf577ae115a0be6b6f5c7ffc18b20bb925b585b24d1d61fcd172290bac17ce1fff20758225cea3a315904c38256c3e8e08230f8189efc740e0a212575822c415e14aeb8fff827441c2e0a492dc550baea5ea0a710fd8821c417e6704b0f599b94c19160a9905549dca2d1d7476b0fff9edacfed60be72075c8ae4f4557f6ba97a87fcc2f660bb3047598034dca6482aa3b5c7cb4f6d71fff044b9d474d2554b6bbcd587f3417922e453eb550dae4f7e3a06beb5c7ffc8ad67a2b044b838b417ce27bf16c6515ae62b2796b98d282a1ab2d70d470fa3925ae3f36095b04c39034ac2d7598b056c87acc11c20bf31c20539aedca6334f23248a45c59fe0a8b25e5836cc15521f61042582e0415b21ec106e082094179a1f3505269aecac8d70ca906129deacdca6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17ff0fff9ffdc142a0ab3055b82e5c58fe24d0bffbdbfdc115a72c0b7fbc7ffc77fe0de70b5691fdacfef09b52c5451fde62b20a870fcd87914434a436ab9fbc5d6c147608610f6082bc2fbef17ff0fff82edc3dee0cf704bb82ddc1bee0d7704fb879dc10ae16f707138315c17ce0a27055998bdc191a1ed5214d825f4d8da6af73f4d56bdeb53617dab57bc7f3490014af78fff87f2410520be6b17bc5ffca9ee1ef706fb85ddc1566170d2fcd553de2ffe1fff3dbb82e5c3f2e0897055985c343d5a22b9292d82e1c3f361e45051d82a1c1a3a27bf0fa485bc2f6ef17ff171190ddc127e17a11f9a975dc49a1437785598fcc448895d7785c289efadaef0b491388535de2ffe1fff05bf87dfc11fe0cff0f338259c1a6e0b3705c78327c153e08df066f826fc1b7e1e97057b85f24d8ee0a15148082b1c3d8e1f9b0b2d828ec14b630c10b968b612d8ef5117060682234161a163f045f82bf42e5a52d705c282f942e8a08c50ff785dbcfe2e082d0b489cedaef6f0c8b0f5985acc2ed6089b339b9d634172a6a56b9dbc27c42e3a0a49045896adc7e7a0d210b59826cc17660c730f59836cc2f660a73068d87a6c15e61ff3054d82bac1a620b093ac69d0dc144a096d235bc2a8cee2e0b52ad5bc244cc96e1f93265b8b0f4b7160c83064582a0c3d666736a65bc22bc42ba098314ee592de12264d370bcd8296c3f36165b051d87b1c19e208530b288314c866e1e55359b9d4dcce6f0e130bb58226cc66e1792b59bc5c74113a0b9517a2828d2c66f5c370b8e50cde8bae1f011534823a46dc94d37a29b9d4de3d660c8b19268db928a6f09f107098244c2d660bf305849f0dc1a260c5304b68214c158e1f9b051d833c42ca20b810f2087c042f2a176115348a9743dd2088317625f0de6e4a6c36ae1bcadc47ef16c378f8087d44bfad7437870985acc13660bb3063987acc1b6617b305398346c2d960a9b057596b5abfaf09f107099175c3e02179532eb87acc19e60acb0bb58226cf1ae17933ac6837c42ec20ba506988d1344b8a35a10f395975e1916340ca2ebc27c41c2616b304d982ecc18e660570f59836cc2f660a7306f88346c15e616cb054d82bac1a625ad78bc99d634174a25c4b96bcbc247e7952d78b488c4dac5af1f9b0b2d828ec14b63c4cb66bc5e6c3f360afb2a6bc3194162964d785f1834142df178d78b8e8384c17e60e0b0bb58226c173635013ac683694d4ae71570f5482264153251570f748239416ca0b1b062e8bd141b661ea3051a8232c3dd616f90fee824141a0a08830bc985bb43fa60af506a45c55e4bba1f00a8abc5c7411320a990f7482d9418ba1ea3174c82f8c1bd60d0504398332c2df16a578b8e8384c15161e8b04c5836cc10e60a730f7585c6c16560a350f2a859543e020c5d0f5487a8c3fba3d0505f15815e2e3a16b304d982ecc18e61eb306d985ecc14e60c8b051585bac1a3616cb0ff982a6c15d635013ac683694d32e0b95294d8317411320d6305f1823e43e0969978b8e828d45d323df4a8cbc5c741c261fff1f9e87c842faa16b305d987acc2f660b730fb987d2c2cd60d1b054d8338415a2758d3c4b85e4c5d860d6d34a58798c13ba09a9116c5e25e15460e2505f187be413f20d63068282c6474717f17985e97c5e7e7a16b31ac78d9aaee2f0883162682f8ace2f3f3d0f9085acc3f661eb3043987dcc19161f4b0ba582b44ea2d5d179cc2830b42cda2e6aba8bc2ee4184a0ca92bd982be43e321ea31a0c835e2e22f1fa331735445eed16097d0f229b85c144247f2b70bd585c2c7e17a123f95585e3daa0d110b9689efc49a230c10bcd8216c3f360c5b051d8291c1a8e1ffb04438251c11620af1380b827442ede3e3d1eb68d6b2e02f0cc904888adb4fece3ffebff3c274415e15fe78fff836c42c8a6be705e499f9e1b921e96a3f3c7ffc104e082904b35af9e1ac217ff0fff9d79c3f8e0c27049385e9c3cce238f0fb35d79e2ffe1fff37d382dfc2efe1f7f047f833fc1a6e0b3705c785e3c193e0a9f046f8337c137e0dbf0f4b9b64c85ce088d0586858fc117e08a13b2d58b9e3eda0ad2a173d359cd9ce08a126735b39ebece4ce78b1f9939c520260e6b273c2b1c3d8e1f9b0b2d8201c14b61f8713e28b112c1cf768b147689a02fecf2d33122757d9e3daa0afd071685c74fed6765b2aa99f99ccf7a7c5b0bca999f43d6616b305f985c2c3f96089b27be5359e3f9a7fa70596858fc3d1a7f6b057e9d96caaa660fb045f9b99c16220baebf33c790410027be2b733c36e497e62f7f117f88a3c1ae20b71293390174b13a179538335499e13e2571d148b8322c15161eb306d9833cc2e161fcb04799419c1be2400105989c19e3c827be2a833cd4042da223c535be5fe9e11420b2d0b1f5be9e122617ff0fff9829c135a1fad0436831b42c6e09370f478363c3e3e0b5f0faf87efc10fe0a7f04bf835fc2d2e0ab30646879e462460a870b4387e6c18b6179b0f8382e1c2e0e46a70450828fc3e5a70a6a353c34b4e14e0a3f0f8e838b4fed60afd3b2d983ec3e7e0b6f0588836bc5efe0b7106b8859442fa20d4d04e68218c6bb970a793e289a04b45560a78f8e85ffc3ffe6a270b8a82a542d2a1e9504eb82c3c123e175f0b6f8377c3fbe1f17055983234dc4e7527349387cb42cbd752798ac82a1c3f361f0705f69649e169209ccb493dd96ce4254927848982db42ea61e4cb093c244c1bda08330f665789e8c4e1f34b713c28841142165f0f96822d48c4f0a070b2d87a1c62b16a27864487c742ffe1fff04da90fec18520d29059485ca43e520a57048785c3c131e1f8f04278293c3c9e094f04ae82d743fce5093055983234f28e0a21045098034111e16b304d982ecc3d660db30bd98302c3f160d1b0f2587fcc153652f50f969651c62b2596b054385a1c130e0d870fcd8316c12b60b5b056382b6c12f617db04fd8364416c277470fe185f0c12fa758d3a6387fdc13c2244f05dc82124ea8d74c787098244c1b066c8d042982794149216d318f68b9042f26) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab304b382cdc2f1e1e97215f98afebfce17cea15fcb7147e8623e0ae5fc5ffc3ffe0dff047382adc149e0b9f053f85bfc172e750f068c8b71465020e2d06c882afc16c23f0105069db3c10b26b3f3577825f447c16b3f8f8e85ffc4e4a1721049085acc13660bb306399da7c3d660db30bd9829cc103e1f730b798242c3f160a2b0f958346c2d56091b0ff985e2c15360aeb177b9929469865c550b1e820f42fb20aaea91fc5ffc3ffe443f05ff8377c2dfe1f7f05cb9d43c14f2656ea21fd337cbfce0bcf06678355c3e4e082f0b678a5842f9e0e2f0bfb828bc1c5a16e331ef92ef4f7bf0a211392831cc14e60aeb325292002c7bf41df139285acc17660c733b4f87acc2f660a7339b18346c15360aeb3ac69929410265a5b06095077e1a5a31593d4d82a1c3d0e1f9b0b2d87decf9be0e0539b19f64c12fa64a52da99c22cd1da62e4be6fc5b143ef251ad3ec95337e2cf20e2d254f87d14168a50df0fef827bc2cde46af39095437e2e3a0e130fff83224b2be0c2305118388c1a4616e704db8793c12fe09ff047f85e5c15de0c1f3d6a94754aade16bf05069e57c1242768504be99632f2bf4df530295657e1ac21fff3f2f824dc1b1e0dbf16c785a5afcbf579f04278253c141e0c0f23579da7c4e4a5553322f992942ed608eb3476942343d6617b30f80820c42de61ff320008b902c8bf6b4b3f3391bd43e0267bd05f98202cc4b60b510f59829ccb3a65819068d85a6cb4b5579f8fff94e7c1b6e0cff0fcb8287c2dde46af3bf154e7e3ffe559f06f387a5c1b2e09173b4f89c94f9a5559fa8cf85dfc166e688b0ff785dbca43a46af045f5467e5b1e08b7046b87d5c1a5a46af3e81830daed3f16b3063987acc14e60d1b05759929453354a9f84899627c3d1217c50fe28369c2dae0d0f068f82a7c133e0c5f2db18288448e1589f8fff95c7c1bce1fe70f8b85a5c3d2e0d970bcb87e5c104e44cf1fcf55c7e3e3a09b5280f85a543d2a1f5f066f87b7c3fbe083f064087974843e097d325285dac11d60aeb0f5985ecc14e616f30ff9831cca5ea272505b885944f3160d2d0b378c564d60659473d4d9fd2c1b0e082305c182d6c3e4a09fb12215087edade721306968c564150e1f9b0f839207c4e4a2a49063182fb43d99481fbeee82004cb25501f8f8e9fbbc12fa49ef2ef7834a416520d8f0bc78213c3c9e094f36b7834b462b21e870b2d82aec2d320a212e47577be9bde0d7f1789537be8bde0b37045b836dceadd45ef8f8e8244ce1de75951921527be2d02168904b385d9c3dce756ebf77c3584f5de093706c7836fc10fe0d7f341e8c48af5df68ef044492bbad5df7e673eee52bbea9de178f04279dfe419760abb0fcd8596c158e1e8729de553be3e3a09133b459ea141606433cb477c7c74122670ef859185c8c19fe0d2d374d5fdbe1b2a6a6f32529b5bce6de2725210987c04fb3a17510b369ca6cb1b9736f8b5982ecc3d6617b3068d82a6ca5416d6faaa99fdf44e49756fbc7d89a82aadf521d34f9595be2ffe1fff06ff87d9c11ce0cb7055b8313c149e0d9f05cf8277c18fe0a7f057f82e5cfa1e57f50f7b834b4a8dd6a6f8bb5823ac15d61eb30bd9829cc2de61ff3063994bd44e4a582aaa37c5ffc9d5e093f04a285ffc1c5a47af068e82a1c3f36179b16e28ca04157e67af2f5795ebe12fa4800b3d7c5ffc975d47af8bff8a0e4157e43af25d7c7d14168a0cef23578207a875f0a0d1302837b45b8a5eaf04be8d30c2dba69af040082484cfc569af84899f7742e4233f30629906be10a63a05056357abe62b220d30f4353abe3daa3e632ccd99abe3ffa2722a357c38b47f5e64a50bb5823ac15d61eb30bd9829cc2de61ff3063989c948de974af8f8e8911418520d290b948249c14ae090f0b878263c3f1e1e4f04a78220412ba0b5d0bfb97f9c2f6e1745046282b14141e0c0f209782d241a220bed18ac82a1c3d0e09870fcd8596c12b617fb0f838791c188e1f472dc78300c3f85612faf8b8a812825f09b50f6a85e8416920d1130e7836441bc20cc9048883474101e0a870b4387a1c130e09a506dc823a43f360c5b0b2d8256c3e0e1e47056d87eec3c760a070fa38278419e20c590bec8c3241b061e8d0fa68f5c43d660a6b049698f3c3f860ab51699829341b9963cf84be8330cdb9e0c633ead5b73e62fe297f0f8c87aa43e02294904a0824e4190a17990b65836cc171561cf84ed925ac2fb57ecf8f8e8244c8cb666cea767d8d3c1c5d76cf84a29933caaa566cf8bff87ffc2dc6434f04f385f9c3fce0d170b8b87c5c132e0b970bcb87f1ce69e54cfa2678c562c99f698d13e75133e3ffe0a870f438261c3f36165b04ad85e6c170e0abb0fa389a8410466ad305108defc85a60be7044b825141c5a4bbcb9a7c7ffc102e634faff39343a869f0bed068e82a1c2d0e1e8704c387e6c18b6165b04ad85e6c2ff61f0705c38791c15b60abb062385f6c3e8e758f29c79213c1b62750f2ff3825142fee1727051787f3c12ae08cf05fb82b3cbd3670a704e787b3c1c5a6d03051089c94e09a370ea427c7c742ffe738f05278220412ba0b5d0bdb9b5dc2f420c030fe1822c41a225b8f94448a40c12222d32b9c7ce914a61d538f8f8e85a543d2a16cf2ff382ddc116209ccbac7c7c74ca1e598f0b4a87a54b24d598f8f8e85ffce91e0c29069482ca4124e0a57048785c3c131e1f8f05278793c2f6e77f90b4c8200c128a097d05108223c1c5a55532e47df99cfbba0d1105475d23e3e3a17ff2f4d8b714d07a0d9106ff87d9c196e0c4f06cf8277c15fe0abf0f7b991b47506169905cc85ef412fa0add0ffe824fc1c5a370ea987df7dc3f6d630f841682bf468ad7d0f8bff830bcea1e4d0fa2079f7daea1f17ff2ff3830baca1f0ba136bb5143e105a3456bc87c384c11360b9b3eb05243e150e16870f438261c3f360c5b0b2d8256c3e0e0ac70b838281c188e1f4739078597c2f4208b4b907c7b5418061fc304118244c924e612704295303e13e20bf307058fb0ac81f1ed104a65103e1ac2) (ReplayFast.packedGroup 6 0x8e7055b8377c172e656f2bfa8a4043dee0ac70f63838b43f36165b04038296c3f0ee700fc50c7c741566c0a1054a85a5410ce0bd7068f87d7d2142fa410b2f6428741420e2d05bb68286198aaec0e050c35843ffebb2104f38379c2fce0d17058b85c5c2d2e09970bcb87e5c3f8e71b3044b838b417ce0cc52a676ec863e3a0913232dbac875842dc20d590c5ffc3ffe1f7f067f8799c12ce0d37059b82e3c2f1e0c9f046f8337c137e1e972bfa82bddaa4229013273ab5042c7dd5218716bb4032a438621429098afd8a434d770be7614863ffee1210559bc48410ce0bd7068f87d7d82421f16f890c7ffcc69e08170f93b9883c24317ff06ef9f43b82431f1d731082a542d2a1e95041f879741aba16cf2ff382ddd6c433159576082b14921de621b1a7838bd58428220c310c5ffc3ffe0d8105938795c1a1e0d8f0bc78293c3fce0ab36910ebb04170a09e505f285c24e95d8221b1a787b3c1aae5a0cee10dc6cc3fae088f16c76b08613e20e130f6abbf043d8a09c506e282f1415ae090f0f8fb6084c69e08ceec10c34b44c0a5af7392d9ea6c5b8a26a1041187f0c1b22dd010f8185e0c16c20de10697932347e021eaef7e0e3f041bae170f16c763f07af820b91052b8ee4baf831f1d2d0d830a41a520b290b9487ca4124e1e5706878263c1b1e1f8f0f278257416ba81c10fe6aa7055d82091304da82e1583820cc505629651cf5363159054387a1c3f36165b06238300c10461fc305c187e4cd28db9c184898360c1bb2314104296a7075d820b8504f282f9583820cc524a382f6415c274aee0e0dc7fc2f6d81c1c9a085fdcbfce17b76860828851d81aec1852485c24fd9d8ec18b718791415faacc1054796604141a4a9b3200822b414560d2b0f59821cc2ed6089b0b8d8c564eb1a0c1304098ea1c2d0e5a5b05078316c181e174504bd82744db85acc18489a230463020a870f4387e6c2cb60ac706238300c10461fc305a187d0c10a6080f06c1836e5168188c18fa38256c130e3180e860f03043e8e095b04c3b7503818316e30f2282bf5a6820c03041187f0dce820a8f1d0385d14118a0a0f30978303bce83091305a187d0c101e0db918c082a1c3f360ac704298360d16836be10ffb7cd06ed3e3f3d14bf74d07fa820c46c9a0e7504198a0ba10b4c82aedfa83165b0f43b7506115a3f80cea0c5eddda830945221f6b506128a6fbee6a0c7c742ffe1fff4ca085d742ece16ff0bbf8365c15660c8d38d9917fc3c7d99418bff87ffc1ac2814104c082cdc156e0de7055983234e366e5010feb605063e9abe40ff20c5c34112dbe418f8e85ffc3ffeba41054a85a5419be0ddf0f8b8323410520ab34320b00042cbd86418f96be90610065e26dd20c5ffc3ffee2410bc78293c3fce0c8d041482acce3666fbf0447789062ffe1fff504087b55ca020b7f0fbf87a5cfedecc817a2083724a47df441860682c34117ed2810ff782d15cf02176f06e4a61049c8a9380cc20c28845b8a447f325287df41afa176b0fb5823aca11a1eb306d985ecc3ee616f3048587e2c145616ab0ff985e2c153652f505b8959fcd9ade781e3c097db488fdc781939285c84124216b305d9831cc3d6617b305398346c15360aeb30ff91c53270309f10bb78c7dd3d0227250b90824842d6609b305d9831cc3d660db30bd9829cc3ee616f3048587e2c14561f2b068d82bcc2d56091b0ff985e2c15360aeb297abfa043ce216d106c49a55418ca267d2f007fa0613e20b3106f89f0533d03447f325287df41afa176b0fb5823aca11a1eb306d985ecc3ee616f3048587e2c145616ab0ff985e2c153652f505b8959fcb0fdd2819fd79da7cc94a27250bb5823aca11a1eb30bd9820c42de61ff31e7e73206142a0d1514809befc158e1ec705868370c3f36165b045fb540419760a5b0ff78b7148d5e3faf3b4f82e642ede64a51392a280341031fff55808285452020ac70f6387e6c2cb60cbb04038296c3f0ee7010559a5c06857e1e96f380c5ffc3ffe1f7f05cb824fc5c461fa10f9699abc7191ab018bff87ffdda02e30105cb820a45c46656ef180c7ffdfa0208970b869c6cbfa03082917118b63bba036d3333258b713da0317ff0fff87dfc3d2e163f044697fcbaa031ec7355c8bbdbca0317ff0fffb000417fe0ab7052782e7c1bbe0a7f057f82e5cea1e0829053c83464df7e0c0d14f783434cf5ede00ff00c38743cca2528ef00c5ffcfeded20151008a404158e1ec70fcd8596c19760a5b16e282e645dee081f1a4f9da7c8d5e64a51392833bd1403508d0b34828c4b829d20184be911fc14424800d100def7c2ffe447f25d4992943efa0d7d0bb587dac11d6508d0f59836cc2f661f730b798242c3f160a2b0b5587fcc2f160a9b383f94bd4103e0b713cc5833bcacfea0012c3f8c7db40036cd716e2700063ffe0ab338ff8379c3fce0b170f8b85a5c132e1f9729ff90ffc182a507f14f79befaa7ff1fff2ff38205a87ff0d190b3c82f24df7e0c0d14f782434fdfd65ffaff38abba8bff17ff0fff85bfc2efe0d9738ffc20a4191a6fbeb0ffc2dfcc94941ff855289612fdff7f6f3b679ef7c13e20e130bff87ffc9752447f325287df41afa176b0fb5823aca11a1eb306d985ecc3ee616f3048587e2c1a9609cb06e5828ac3e560d1b057987c2c3c9616ab048d87fcc2f160a9b297a9c1fceb1a0b71048b9652c1c2e567f273f87c04c5ca0de9059885e5480021f81062c859243c920c350bcc9daf42dca17b90f9c823d4188609750f3a8354c2f254e7f8f209b35c1701567f8709820943e4a5c152f00820043caa0d413a2685b44186a08e1155e82a0c176a179304fa85f4c3de9447fbeee82004cfc5587f855d8596c3df654d6b83fd653413e1507f8fff87d14168a0e1723578245adf7f17ff0fff94efc16ce1f370fc785b7c15fe0b7f04cb82acc5b1d53bf8bff948fc3fca0a15048a8a404158e1ec704e387e6c2cb6095b04ed832ec2f760a5b0fc382eec9d7e66bf066f82acc1bbd4ebf8bff82ffc15660cfeb35fc7ffcb97e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8477ee885db43da20e1d0578837b4122609b50429afc442d9a0c550bd183533fba3091304da85b859ba21e650564885db9ba30913058ab2745cba2085305f68b75bcba309130fc98a3f42d4a086304e8825a415e208050f9885de393a31f1d04898329410a6081d7f68824cc178609830f6c9194bfda31f1d0f218e35d01219ed1848987ffd5da308170f22aab4586a21f937d68bd5442f361f9b0543820741a39fad1851d878ec3f36165b1e208d85b55a31fff06068a7bc121a170d044b9d47546a21eb906f285f943f720c790f618285c182e0bed0f8e8244c3ffedb510b6987e4da6a20a490458bac441476163b0f1d87e6c18b6165b0b6d831ec3e0e0b8705e38ea4c12f61e8706318238c3ec60e1d04488245c2ef20add053687f05e68208e90b6ea7c44139ad611064c82135bfc21ff9070b76d461226d351042982db41c3a1e870b2d878edaaa1d351856387e6c1476d550d1a8fe545d7c1c3518489af54416da41aedea8c2c74150e1e870fcd8596c2f361e3b7aa8c84f4790ad5518458bac432aa31e790646ac7834aa365133ffcac7830aa37ff904b37e5461226751d0f22afa441312176d0f68b994502a21ef1051d878ec3f36165b0563bd94302a3091339fba69443f361ec1056382bc43c76165b7b28c7bec3d0e0b1520ff83873cca31ea50f72ab6441442ea51057882ac534a32cd139fb7a9463e3a09130fff826d41476163b0f1d824ec3f360c5b0b2d8256c18f60d7b05c382b1c15b60d3b05fd85c1c1b8e1efb0f438236c189267f7070e8218573820ced07198790410a60c53388b82b4c1c2e0b790f9185e8c15ba0c55059e9903c159a3d7f048b9dedd0f221eb30fa58346d2f220a9905b2b9e432f2324a50b8e79e461532089906729935b0f230e130bb58226cce6e758d0bc99acdc172a09a90f319455c153208993c8782c6c11ca0b65057a836cc981e08cb048285be35b23091304da87bc41476163b0f1d87e6c18b6165b04dd82b1c15b60d3b0b9d87eec1b8e1e870624838741c6608530f708360ce22e0ad30bd182da4600617d8df48f8245312226cd051085d243ffe0af10b28827441c2e0ac90f328244c3ffe8c91054385a1c3f360c5b0bcd87c1c158e0dc705c08214c3c820dc105248319414ca0b6d04e68245c142e164d174e8b944c31a5e00c648c244c1c3a0b6d042982b1c2d8e1f9b062d85d6c110e086106e0a7c4331230913051d878ec3f36165b056387a1c17dafe00c848c2a8c5cf1e091d3f082c54104aaf10c048c2b0c2e866e5adf88c28742d9a094ccf88c3874189a09ccd788c7ffc149208b105f6b2845d6220a3b0f1d87e6c2cb60ac70f43838747d0eab11048b7ac47afc216f0d588c244c1476163b0f1d87e6c18b6165b0b6d831ec3e0e0b87056382f1c12f60cfb0f4385d1c5bae17790429838742da60a6d648885a95322208330ba185f343f820890cc88c7c741786724b1d49724461c261f2504e8978041772d611161e8322c15161eb306d98226c1096099b3ac685e4c15067b0d30b587c8c9cb5d61187098fcf41a4217d50b5982eccc31a1eb30bd987cac15365b4b0bba728463e3a09130fff85b0dafc216f1051d858ec3c761f9b062d8596c2f360c7b05c382b1c178e097b0f438b75c10a60e1d1d49837843ec63e87063182b74122e17790b6e830f42c7ad011070b827441009d0118fffb7f847ae60a1706dc82694649a08e9396b77f8619161e8b0f59821cc113667370b8d9d6347d31d7e190d287e6c2eb627fed3f0c2bec3df61f9b0b2d878ec116221a50b787af863ffe08ad3a8e87914783e08b1240082884601a64010515834ac16561eb30439829cc2ed6089b0b8d8262c522e758d1d438204c142e0c13048b8318c14ca5a5b1f159ff9c1c2de9e18bff87ffc2dfe177f06468365b63c31f1d0bff87ffd5dc2175d0fae85d9c116e16ff0bbf8365c15664eb2d770c7ffd85c20d1523f399f9c2ffe1fff041487f2495ee09e70bf38345c2e2e1f17054b82e5c2f2e1f970fe394ffce36608970716825158001c2e1fd50a8d850ec2d36155b0b6d841566a8e16a708343c1a3e634f0667753863ffe84e16c7082f5de1c21f16c270c7ffc3caef0e10ff376386c69e734f06abbc38351c30d8f0faf98d3c179df0e1dbb0b03841b02ac2179b087ab5a441c0e18f8eb3d84152a16950f4a879741aba08ad5b1073d87584224450f56bcd836ec3fb61298797f9c2d9eac212d06bcd830ec362bf65b07ed862fee5fe70bdb76d862d021e8131a787c9b56c317ff45b072d862f1ec520c5b0c293dc241f361844798d3c3d9dd3618f8e8237419ba4eced1b0c5ffc3ffe0d1964b085c542f4e086704eb82f5c161e091f0baf8337c1bbe1fdf041f87c5c156699616cb082e84740dd961c35082ddb32c30b850662b350416edc96186b085ffc3ffed9a176d0afe8413ce0de70bf387f9c1a2e0b170b8b82a5c2d2e099705cb85e5c3f2e1fc738d98225d40c2906142308defcaf5ea2611efe8208dc4c21f9b065d82a1cd5a61f870b2d87b1da0c1e2618563af18344c3d4610fcd82b1db8c2bc61a267ad183b8c317470b2d878ec15760d9905c0820844521b4618b5694feba8c31f1d065d8351c17320d3d0411611862f360a5b06ad87e6c2cb60b5b05438351c3d8e08471350b4186115a53fac830c7ffd57420be6d030c7ffc170a0cc5221f82f9b7f431f1d048985ffd97420b230b9182b9c3d6e164f0fcf85f7c3cfe1eff05ff9ba6db7421f2d059f76e863daaaba10456837db57430db176a072e86cade71b35610830fc18ce1f0f058f85f5c1a7e0a5f0feb8223cafea86a10bbb7b6863ffe08ff067f8799c1a6e0b3705c785e3c193e08df04df87a5cafea86a1057b766863ffe0a15148093afc158e1ec70fcd8596c19760a5b0fc3bfa84166e178f4b807fa862ffe1fff0559837fc3ece0cb7055b8313c149e0d9f04ef831fc172e57f50f7ba1a86128a8140fd50c5ffc3ffe1fcd4a90aac85c5420d8105938293c129e1fe70559bac83c54317ff0fffbe28417fe) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1e8d46788207c2e8ac5314e78ca40458fe0ac7316b87b1b19e398f1050a8245452022c7f58f082b1c3d8e29ef0fcd8596c7986612ecc78c5ffd4662081558f08303453de0d0d7718984bd0ee2df710f20b09c4649a0a110bd777dc611620bed4bb885dc41702179b0fcd82a1d85620e1ccbb8cd3443f360a3b0b48833c30ee309f11f9e87c841a4216b304d982ecc18e61eb306d985ecc14e61f730fa58346c3d360af3054d82baceb1af5713a1b834c41be2671728cb7d5c62e3a0aa30712ba9c4f12de5718bff87ffc13ce17e70ff38345c162e17170f8b82a5c2d2e099706cb82e5c2f2e1f970fe382acd8a620b85040a8279417ca0cc50ba28231563c22aef048b8385c181a29ef048685c34c5ee0afd30979143cba2e08b179387a9c617c60ad106b1825b45909f271c3d8826242eda1ed14638b5f8419e1c27186459dedc3d660b330b5985dac11361f010bca9a95b18e31f1d0489826d41476163b0f1d87e6c18b6165b0bcd82e1c158e0adb069d8371c3d0e0c49070e833b41bda0853062982e043dc21e41062c8360ca32e0ad33bdb87c8c2f460add059ea5e441532096505b2a1e443d669330c3d8c27c42e3ad4b152d88fcf41a4216b304d982ecc18e61eb306d985ecc14e60d1b0f4d82bcc3fe60a9b05759d63417da0a4954d8834c416120e1d3a1b8289414da46b6d2d8c292417daa9b1070eb26c585620b8760d885e1b53631fff182c726c61c3a0a6d4598978058562eeb1056385b1d83631f9b062d828ec110e0cf11caca7c43dd631fff04da82e043c828ab10678828ec2c761f9b062d826ec15b61fbb0b7085c44142e085919268e63410718ab18fff859442e220a1704748c93454d22a9ce158c5e6c10b61f9b062d828ec3ff608870678a7c44189a1fc12df983733a9630a213cb58ef142f36085b052d8356c3f360c5b0b2d82d6c19b617bb06a385f1c1b761ec7042382fb43e3a09130fff826d41c3a0a6d05b68214d16625e015d988285c2e8609330fb182b7413060bc30b70858f41871bb3184da828e4649a08591cc685b8410718b31961e83094ef6e0b33484864cc63e960d1b73c868cc62ffe9551053fb14c3fa631f1d56988d30c2c7a3cbd0b4c6b4c6797a0d98e698c5e6c3f360a3b05a485bc3aa6317ff0fff82add2aa20de6e298c5ffd6c6295515c98c37fc3ece0cb706278367c13be0c7f5f1887bdcea1e0945068c829e59a82b1e107168b88b7c633e3747188c3047899ee3186068a7bcc61e2e22c718c98142d222d8cdb18c244c2ffe1fff04f385f9c1a2e1717054b8265c172e17970fe3b70c41b6294315768859e44d42b1e1042385b0c13860b5b19798356d6061dc318fff82f9ca7fe0945068c859e59a82b1e10716bf90328630db14f68859e563c2170d7818828ec12761f9b04ad85e6c2d7637bf11f07c0c7a062b0319bdf884f3a063179b042d8296c3cb60d5b0fcd8316c2cb6095b05ad8336c197617bb0f3d823ec15f60dfb058382a1c1a8e17c706dd87b1c2cf6) (ReplayFast.packedGroup 4 0x9df063f87dfc5c4693090456a04235613750f6584c5ab4a61d8b098bff87ffc149e95510ff364c262ffe1fff7304b3024142a0915148082acd63c20ac70f63837fc3ece0cb706278293c1b3e0b9f04ef831fc14fe0aff0b7f82e5c3f36165b1711828ec19760a5b4084836c4618216f16d78bf4c4185d81098bff87bdccbfe09450716834659a81ae098fffb98241a2a0e150414ac7841b2ea608f304f07c419bda6098bff87ffde41296f1041487f2459de09e70bf38345c2e2e86f0f904c7ffc11fe0cff0f33834dc171e0c9f046f826fc3d2e8761768085f241a32eff0e604c5ffc3ffec7f105bf85dfc3efe08ff067f8799c12ce0d37059b82e3c2f1e0c9f046f8337c137e1e9736c9a1d85da02b1e1068c82c34117e8ff177f882e859a623760f7f8c2bdc128a0e2d66a063fc6170a0cc505a287d1415ee1fef235785dbb8fe317ff52a8b54c52de2c1f16f7882e14102ab1e174f08b3bc53dea3f14aa8829fd4be1a3f18bff87ffc13ce17e7068b85c5c132e0b970bcb87f1c2e1a089772f882f9ca0fe65fef2f8c36c5cae1a5f18bffa55445c460dff0fb3832dc189e0a4f06cf82e7c13be0aff50f887bdc198acaf10617687c6cf5e750ee0f8c5ffc3ffe0ddf4aa887c5bbde31fff7b7887f9c162e169706cbb14c3ede317ff4aa88293d726196f18bff87ffc17fe95510fcb61bc6172e17970fe3b70c3b5e317ff657885e144c8a081ee578c7b5415fa17ff5178833bc118a9cf1519868bc62ffe))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xcc54cc4823fc3cce0d3705c78327c11be09bf66a082bdb331317ff14f78b3bd7d122e234aa8837fc3ece0cb706278367c13be0aff50f887bdb7d131fff52448279c2fce0d170b8b85e5c3f8ecd4105f375a262ffe1fff5244a5225c51209e70bf38345c2e2e0a970f4b82e5c2f2e1fc75704a4c24115adc30c944d97fd9611e289d244b92252912ec8943b0ab8252aa2ab0949847b227cc12a4897244a52241a32c489068aa98232913d531059b792271612178ed244e5bc419fdc489db84a5544111a08ff0f33834dc171e0c9f046f826fc2c7eeff105d0b9825de124e454f8485aec12b6093b04588cd433e13e60911f07bc2614b6165b0f638a4042e5acc08db84c5ffc1bfe1f67065b8313c1b3e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xcc09068c97f9cbbd617ff49c483854122a296136c9b30241a325fe74aa88b3db2713e48958f0ba7850aa2d68905c283054142acc090fe6a362525128760c6c4e92241a32) (ReplayFast.packedGroup 0 0x7ffd27120e15048a8a584db26))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 1 ||| neg 32 ||| neg 38 ||| pos 48 ||| neg 60 ||| neg 65 ||| pos 66 ||| neg 71 ||| neg 77 ||| neg 79 ||| neg 96 ||| neg 106 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| neg 32 ||| neg 38 ||| pos 48 ||| neg 60 ||| neg 65 ||| pos 66 ||| neg 71 ||| neg 77 ||| neg 79 ||| neg 96 ||| neg 106 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 0 0 [1, 2] (by decide)), (m.upC 0 0 [1, 4] (by decide))⟩, ⟨(m.upC 0 0 [1, 32] (by decide)), (m.upC 0 0 [2, 4] (by decide))⟩⟩, ⟨⟨(m.upC 0 0 [2, 16] (by decide)), (m.upC 0 0 [2, 32] (by decide))⟩, ⟨(m.upC 0 0 [8, 16] (by decide)), ⟨(m.upC 0 0 [8, 32] (by decide)), (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 1 [2, 16] (by decide)), (m.upC 0 1 [2, 32] (by decide))⟩, ⟨(m.upC 0 1 [4, 8] (by decide)), ⟨(m.upC 0 1 [4, 16] (by decide)), (m.upC 0 1 [4, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [8, 32] (by decide)), (m.upC 0 1 [16, 32] (by decide))⟩, ⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), ⟨(m.upC 1 0 [0, 3, 17] (by decide)), (m.upC 1 0 [0, 5, 9] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)), (m.upC 1 0 [0, 9, 17] (by decide))⟩, ⟨(m.upC 1 0 [0, 9, 33] (by decide)), ⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)), (m.sepC 2 (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [3, 0, 10] (by decide)), (m.upC 2 0 [0, 6, 10] (by decide))⟩, ⟨(m.upC 2 0 [0, 6, 18] (by decide)), ⟨(m.upC 2 0 [0, 6, 34] (by decide)), (m.upC 2 0 [0, 10, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)), (m.upC 2 0 [0, 18, 34] (by decide))⟩, ⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), ⟨(m.upC 2 1 [3, 0, 6] (by decide)), (m.upC 2 1 [3, 0, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 1 [3, 0, 18] (by decide)), (m.upC 2 1 [3, 0, 34] (by decide))⟩, ⟨(m.upC 2 1 [0, 6, 10] (by decide)), ⟨(m.upC 2 1 [0, 6, 18] (by decide)), (m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 10, 18] (by decide)), (m.upC 2 1 [0, 18, 34] (by decide))⟩, ⟨(m.sepC 3 (by decide)), (m.upC 3 0 [2, 11, 19] (by decide))⟩⟩, ⟨⟨(m.upC 3 0 [2, 11, 35] (by decide)), (m.upC 3 0 [2, 19, 35] (by decide))⟩, ⟨(m.upC 3 0 [1, 11, 19] (by decide)), ⟨(m.upC 3 0 [1, 11, 35] (by decide)), (m.upC 3 0 [1, 19, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)), (m.upC 3 1 [2, 7, 11] (by decide))⟩, ⟨(m.upC 3 1 [2, 7, 19] (by decide)), ⟨(m.upC 3 1 [2, 7, 35] (by decide)), (m.upC 3 1 [2, 11, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [2, 11, 35] (by decide)), (m.upC 3 1 [2, 19, 35] (by decide))⟩, ⟨(m.upC 3 1 [7, 11, 19] (by decide)), ⟨(m.upC 3 1 [7, 11, 35] (by decide)), (m.upC 3 1 [7, 19, 35] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)), (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩, ⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)), ⟨(m.sepC 4 (by decide)), (m.upC 4 0 [5, 0, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 4 0 [0, 12, 20] (by decide)), (m.upC 4 1 [6, 0, 12] (by decide))⟩, ⟨(m.sepC 5 (by decide)), ⟨(m.upC 5 0 [1, 13, 37] (by decide)), (m.upC 5 0 [1, 21, 37] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)), (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))⟩, ⟨(m.upC 5 1 [7, 13, 21] (by decide)), ⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)), (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), (m.sepC 6 (by decide))⟩, ⟨(m.upC 6 0 [2, 14, 38] (by decide)), ⟨(m.upC 6 0 [2, 22, 38] (by decide)), (m.upC 6 0 [14, 22, 38] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), (m.upC 6 1 [7, 2, 14] (by decide))⟩, ⟨(m.upC 6 1 [7, 2, 22] (by decide)), (m.upC 6 1 [7, 2, 38] (by decide))⟩⟩, ⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)), (m.upC 6 1 [7, 14, 38] (by decide))⟩, ⟨(m.upC 6 1 [7, 22, 38] (by decide)), ⟨(m.upC 6 1 [2, 14, 22] (by decide)), (m.upC 6 1 [2, 14, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)), (m.upC 7 1 [6, 5, 3] (by decide))⟩, ⟨(m.upC 7 1 [6, 5, 39] (by decide)), ⟨(m.upC 7 1 [6, 3, 39] (by decide)), (m.upC 7 1 [6, 23, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 7 1 [5, 3, 39] (by decide)), (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩, ⟨(m.sepC 8 (by decide)), ⟨(m.upC 8 0 [9, 12, 0] (by decide)), (m.upC 8 0 [10, 12, 0] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [12, 0, 24] (by decide))⟩, ⟨(m.upC 8 1 [12, 0, 40] (by decide)), ⟨(m.sepC 9 (by decide)), (m.upC 9 0 [11, 13, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)), (m.upC 9 0 [11, 13, 41] (by decide))⟩, ⟨(m.upC 9 0 [11, 1, 25] (by decide)), ⟨(m.upC 9 0 [11, 1, 41] (by decide)), (m.upC 9 0 [13, 1, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 0 [13, 25, 41] (by decide)), (m.upC 9 0 [1, 25, 41] (by decide))⟩, ⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)), ⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), (m.upC 9 1 [11, 13, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)), (m.upC 9 1 [13, 25, 41] (by decide))⟩, ⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)), ⟨(m.sepC 10 (by decide)), (m.upC 10 0 [11, 14, 2] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 10 0 [11, 14, 26] (by decide)), (m.upC 10 0 [11, 14, 42] (by decide))⟩, ⟨(m.upC 10 0 [11, 2, 26] (by decide)), (m.upC 10 0 [11, 2, 42] (by decide))⟩⟩, ⟨⟨(m.upC 10 0 [14, 2, 26] (by decide)), (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩, ⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)), ⟨(m.upC 10 1 [11, 14, 2] (by decide)), (m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)), (m.upC 10 1 [11, 2, 26] (by decide))⟩, ⟨(m.upC 10 1 [11, 2, 42] (by decide)), ⟨(m.upC 10 1 [11, 26, 42] (by decide)), (m.upC 10 1 [14, 2, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)), (m.sepC 11 (by decide))⟩, ⟨(m.upC 11 0 [10, 9, 3] (by decide)), ⟨(m.upC 11 0 [10, 9, 43] (by decide)), (m.upC 11 0 [10, 15, 43] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 11 0 [9, 15, 43] (by decide)), (m.upC 11 0 [9, 3, 43] (by decide))⟩, ⟨(m.upC 11 0 [15, 3, 43] (by decide)), ⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), ⟨(m.upC 11 1 [9, 3, 27] (by decide)), (m.upC 11 1 [3, 27, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩, ⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.pinC 12 0 (by decide)), (m.upC 12 0 [13, 14] (by decide))⟩, ⟨(m.upC 12 0 [13, 4] (by decide)), ⟨(m.upC 12 0 [13, 28] (by decide)), (m.upC 12 0 [13, 44] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 12 0 [14, 4] (by decide)), (m.upC 12 0 [14, 28] (by decide))⟩, ⟨(m.upC 12 0 [14, 44] (by decide)), (m.upC 12 0 [8, 28] (by decide))⟩⟩, ⟨⟨(m.upC 12 0 [8, 44] (by decide)), (m.upC 12 0 [4, 44] (by decide))⟩, ⟨(m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)), ⟨(m.upC 12 1 [13, 14] (by decide)), (m.upC 12 1 [13, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [14, 8] (by decide)), (m.upC 12 1 [14, 28] (by decide))⟩, ⟨(m.upC 12 1 [14, 44] (by decide)), ⟨(m.upC 12 1 [4, 44] (by decide)), (m.upC 12 1 [28, 44] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 13 (by decide)), (m.upC 13 0 [12, 9, 5] (by decide))⟩, ⟨(m.upC 13 0 [12, 9, 29] (by decide)), ⟨(m.upC 13 0 [12, 9, 45] (by decide)), (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 13 1 [12, 9, 5] (by decide)), (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩, ⟨(m.sepC 14 (by decide)), ⟨(m.upC 14 0 [12, 10, 6] (by decide)), (m.upC 14 0 [12, 10, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)), (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩, ⟨(m.upC 14 1 [12, 10, 6] (by decide)), ⟨(m.upC 14 1 [12, 10, 30] (by decide)), (m.upC 14 1 [12, 10, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 14 1 [12, 6, 30] (by decide)), (m.upC 14 1 [12, 6, 46] (by decide))⟩, ⟨(m.upC 14 1 [12, 30, 46] (by decide)), ⟨(m.sepC 15 (by decide)), (m.upC 15 0 [14, 11, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)), (m.upC 15 1 [14, 7, 31] (by decide))⟩, ⟨(m.upC 15 1 [14, 31, 47] (by decide)), ⟨(m.upC 15 1 [11, 7, 31] (by decide)), (m.upC 15 1 [11, 31, 47] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 15 1 [7, 31, 47] (by decide)), (m.sepC 16 (by decide))⟩, ⟨(m.upC 16 0 [17, 0, 48] (by decide)), (m.upC 16 0 [18, 0, 48] (by decide))⟩⟩, ⟨⟨(m.upC 16 0 [20, 0, 48] (by decide)), (m.upC 16 1 [17, 0, 48] (by decide))⟩, ⟨(m.upC 16 1 [18, 0, 48] (by decide)), ⟨(m.upC 16 1 [20, 0, 48] (by decide)), (m.upC 16 1 [24, 0, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 17 (by decide)), (m.upC 17 0 [19, 21, 25] (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 1] (by decide)), ⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.upC 17 0 [19, 25, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [19, 25, 49] (by decide)), (m.upC 17 0 [19, 1, 49] (by decide))⟩, ⟨(m.upC 17 0 [21, 25, 1] (by decide)), ⟨(m.upC 17 0 [21, 25, 49] (by decide)), (m.upC 17 0 [21, 1, 49] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)), (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩, ⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)), ⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.upC 17 1 [19, 21, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)), (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩, ⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), ⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), (m.sepC 18 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 0 [19, 22, 26] (by decide)), (m.upC 18 0 [19, 22, 2] (by decide))⟩, ⟨(m.upC 18 0 [19, 22, 50] (by decide)), ⟨(m.upC 18 0 [19, 26, 2] (by decide)), (m.upC 18 0 [19, 26, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [19, 2, 50] (by decide)), (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩, ⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), ⟨(m.upC 18 1 [19, 22, 26] (by decide)), (m.upC 18 1 [19, 22, 2] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 18 1 [19, 26, 2] (by decide)), (m.upC 18 1 [19, 26, 50] (by decide))⟩, ⟨(m.upC 18 1 [19, 2, 50] (by decide)), (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩, ⟨⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)), (m.sepC 19 (by decide))⟩, ⟨(m.upC 19 0 [17, 23, 3] (by decide)), ⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), (m.sepC 21 (by decide))⟩, ⟨(m.upC 21 0 [20, 17, 29] (by decide)), ⟨(m.upC 21 0 [20, 17, 5] (by decide)), (m.upC 21 0 [20, 17, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 0 [17, 29, 5] (by decide)), (m.upC 21 0 [17, 29, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), ⟨(m.upC 21 1 [17, 29, 5] (by decide)), (m.upC 21 1 [17, 29, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [17, 5, 53] (by decide)), (m.upC 21 1 [29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩, ⟨(m.sepC 22 (by decide)), ⟨(m.upC 22 0 [20, 18, 30] (by decide)), (m.upC 22 0 [20, 30, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩, ⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), ⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 22 1 [20, 30, 6] (by decide)), (m.upC 22 1 [20, 30, 54] (by decide))⟩, ⟨(m.upC 22 1 [18, 6, 54] (by decide)), ⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), (m.sepC 23 (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 0 [22, 21, 31] (by decide)), (m.upC 23 0 [22, 19, 31] (by decide))⟩, ⟨(m.upC 23 0 [21, 19, 31] (by decide)), ⟨(m.lowC 23 0 [22, 21, 19, 7, 55] (by decide)), (m.upC 23 1 [22, 31, 55] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 23 1 [21, 31, 7] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩, ⟨(m.upC 23 1 [19, 31, 7] (by decide)), ⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.upC 23 1 [31, 7, 55] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))⟩, ⟨(m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)), ⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), (m.sepC 25 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 25 0 [24, 17, 57] (by decide)), (m.upC 25 0 [17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), (m.upC 25 1 [29, 17, 9] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)), (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), (m.sepC 26 (by decide))⟩⟩, ⟨⟨(m.upC 26 0 [24, 18, 10] (by decide)), (m.upC 26 0 [24, 18, 58] (by decide))⟩, ⟨(m.upC 26 0 [18, 10, 58] (by decide)), ⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩, ⟨(m.sepC 27 (by decide)), ⟨(m.upC 27 0 [26, 31, 19] (by decide)), (m.upC 27 0 [26, 31, 11] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 27 0 [26, 31, 59] (by decide)), (m.upC 27 0 [25, 31, 19] (by decide))⟩, ⟨(m.upC 27 0 [25, 31, 59] (by decide)), ⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 0 [31, 19, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [31, 11, 59] (by decide)), (m.upC 27 1 [26, 25, 31] (by decide))⟩, ⟨(m.upC 27 1 [26, 31, 19] (by decide)), ⟨(m.upC 27 1 [26, 31, 11] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [25, 31, 11] (by decide)), (m.upC 27 1 [31, 19, 11] (by decide))⟩, ⟨(m.upC 27 1 [31, 11, 59] (by decide)), ⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)), (m.sepC 28 (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 0 [29, 12, 60] (by decide)), (m.upC 28 0 [30, 12, 60] (by decide))⟩, ⟨(m.upC 28 0 [20, 12, 60] (by decide)), ⟨(m.upC 28 1 [29, 12, 60] (by decide)), (m.upC 28 1 [30, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.sepC 29 (by decide)), (m.upC 29 0 [31, 25, 21] (by decide))⟩, ⟨(m.upC 29 0 [31, 25, 13] (by decide)), (m.upC 29 0 [31, 25, 61] (by decide))⟩⟩, ⟨⟨(m.upC 29 0 [31, 21, 13] (by decide)), (m.upC 29 0 [31, 21, 61] (by decide))⟩, ⟨(m.upC 29 0 [31, 13, 61] (by decide)), ⟨(m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 1 [31, 25, 61] (by decide)), (m.upC 29 1 [31, 21, 61] (by decide))⟩, ⟨(m.upC 29 1 [31, 13, 61] (by decide)), ⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), (m.sepC 30 (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 0 [31, 26, 22] (by decide)), (m.upC 30 0 [31, 26, 14] (by decide))⟩, ⟨(m.upC 30 0 [31, 26, 62] (by decide)), ⟨(m.upC 30 0 [31, 22, 14] (by decide)), (m.upC 30 0 [31, 22, 62] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)), (m.upC 30 1 [31, 26, 14] (by decide))⟩, ⟨(m.upC 30 1 [31, 22, 14] (by decide)), ⟨(m.upC 30 1 [31, 22, 62] (by decide)), (m.upC 30 1 [31, 14, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [30, 23] (by decide)), (m.upC 31 0 [30, 63] (by decide))⟩, ⟨(m.upC 31 0 [29, 23] (by decide)), ⟨(m.upC 31 0 [29, 15] (by decide)), (m.upC 31 0 [29, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [23, 15] (by decide)), (m.upC 31 0 [23, 63] (by decide))⟩, ⟨(m.upC 31 0 [15, 63] (by decide)), ⟨(m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)), (m.upC 31 1 [30, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [30, 27] (by decide)), (m.upC 31 1 [30, 23] (by decide))⟩, ⟨(m.upC 31 1 [29, 27] (by decide)), ⟨(m.upC 31 1 [29, 23] (by decide)), (m.upC 31 1 [29, 63] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 31 1 [27, 23] (by decide)), (m.upC 31 1 [27, 15] (by decide))⟩, ⟨(m.upC 31 1 [27, 63] (by decide)), (m.upC 31 1 [23, 15] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [23, 63] (by decide)), (m.upC 31 1 [15, 63] (by decide))⟩, ⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), ⟨(m.sepC 32 (by decide)), (m.upC 32 0 [33, 48, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 32 0 [34, 48, 0] (by decide)), (m.upC 32 0 [36, 48, 0] (by decide))⟩, ⟨(m.upC 32 1 [33, 48, 0] (by decide)), ⟨(m.upC 32 1 [34, 48, 0] (by decide)), (m.upC 32 1 [40, 48, 0] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 33 (by decide)), (m.upC 33 0 [35, 37, 41] (by decide))⟩, ⟨(m.upC 33 0 [35, 37, 49] (by decide)), ⟨(m.upC 33 0 [35, 37, 1] (by decide)), (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)), (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩, ⟨(m.upC 34 0 [35, 38, 42] (by decide)), ⟨(m.upC 34 0 [35, 38, 50] (by decide)), (m.upC 34 0 [35, 38, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [35, 42, 50] (by decide)), (m.upC 34 0 [35, 42, 2] (by decide))⟩, ⟨(m.upC 34 0 [35, 50, 2] (by decide)), ⟨(m.upC 34 0 [38, 42, 50] (by decide)), (m.upC 34 0 [38, 50, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)), (m.upC 34 1 [35, 42, 2] (by decide))⟩, ⟨(m.upC 34 1 [38, 42, 50] (by decide)), ⟨(m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)), (m.sepC 35 (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 0 [34, 33, 3] (by decide)), (m.upC 35 0 [34, 51, 3] (by decide))⟩, ⟨(m.upC 35 0 [33, 39, 51] (by decide)), ⟨(m.upC 35 0 [33, 43, 3] (by decide)), (m.upC 35 0 [33, 51, 3] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))⟩⟩, ⟨⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩, ⟨(m.upC 35 1 [34, 33, 3] (by decide)), ⟨(m.upC 35 1 [34, 43, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 37 (by decide)), (m.upC 37 0 [36, 39, 33] (by decide))⟩, ⟨(m.upC 37 0 [36, 33, 53] (by decide)), ⟨(m.upC 37 0 [39, 33, 45] (by decide)), (m.upC 37 0 [39, 33, 53] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 37 0 [39, 33, 5] (by decide)), (m.upC 37 0 [39, 45, 5] (by decide))⟩, ⟨(m.upC 37 0 [33, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)), (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), ⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), (m.sepC 38 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)), (m.upC 38 0 [36, 34, 6] (by decide))⟩, ⟨(m.upC 38 0 [34, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))⟩, ⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), ⟨(m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)), (m.upC 38 1 [46, 54, 6] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), (m.sepC 39 (by decide))⟩, ⟨(m.upC 39 0 [38, 37, 35] (by decide)), (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [38, 47, 55] (by decide)), (m.upC 39 1 [38, 47, 7] (by decide))⟩, ⟨(m.upC 39 1 [38, 55, 7] (by decide)), ⟨(m.upC 39 1 [35, 47, 55] (by decide)), (m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)), (m.upC 39 1 [47, 55, 7] (by decide))⟩, ⟨(m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)), ⟨(m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)), (m.sepC 41 (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 0 [45, 57, 9] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩, ⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)), ⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 41 1 [40, 45, 57] (by decide)), (m.upC 41 1 [40, 45, 9] (by decide))⟩, ⟨(m.upC 41 1 [40, 33, 9] (by decide)), ⟨(m.upC 41 1 [40, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)), ⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), (m.sepC 42 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))⟩, ⟨(m.upC 42 1 [40, 46, 58] (by decide)), ⟨(m.upC 42 1 [40, 46, 10] (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)), (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩, ⟨(m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)), ⟨(m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 43 0 [42, 35, 59] (by decide)), (m.upC 43 0 [41, 35, 59] (by decide))⟩, ⟨(m.upC 43 0 [41, 59, 11] (by decide)), (m.upC 43 0 [35, 59, 11] (by decide))⟩⟩, ⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)), (m.upC 43 1 [42, 41, 47] (by decide))⟩, ⟨(m.upC 43 1 [42, 41, 35] (by decide)), ⟨(m.upC 43 1 [42, 41, 11] (by decide)), (m.upC 43 1 [42, 47, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)), (m.upC 43 1 [42, 35, 11] (by decide))⟩, ⟨(m.upC 43 1 [41, 47, 35] (by decide)), ⟨(m.upC 43 1 [41, 47, 11] (by decide)), (m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 44 (by decide)), (m.upC 44 0 [45, 60, 12] (by decide))⟩, ⟨(m.upC 44 0 [46, 60, 12] (by decide)), ⟨(m.upC 44 0 [36, 60, 12] (by decide)), (m.upC 44 1 [45, 60, 12] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 44 1 [46, 60, 12] (by decide)), (m.upC 44 1 [40, 60, 12] (by decide))⟩, ⟨(m.sepC 45 (by decide)), ⟨(m.upC 45 0 [41, 37, 61] (by decide)), (m.upC 45 0 [41, 37, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)), (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))⟩, ⟨(m.upC 45 1 [47, 41, 61] (by decide)), ⟨(m.upC 45 1 [47, 41, 13] (by decide)), (m.upC 45 1 [41, 61, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)), (m.sepC 46 (by decide))⟩, ⟨(m.upC 46 0 [42, 38, 62] (by decide)), ⟨(m.upC 46 0 [38, 62, 14] (by decide)), (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 1 [47, 42, 38] (by decide)), (m.upC 46 1 [47, 42, 62] (by decide))⟩, ⟨(m.upC 46 1 [47, 42, 14] (by decide)), ⟨(m.upC 46 1 [47, 38, 62] (by decide)), (m.upC 46 1 [47, 38, 14] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)), (m.upC 46 1 [42, 62, 14] (by decide))⟩, ⟨(m.upC 47 1 [46, 45, 39] (by decide)), (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), ⟨(m.pinC 48 0 (by decide)), (m.pinC 48 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 0 [49, 50] (by decide)), (m.upC 48 0 [49, 52] (by decide))⟩, ⟨(m.upC 48 0 [49, 56] (by decide)), ⟨(m.upC 48 0 [49, 32] (by decide)), (m.upC 48 0 [50, 52] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [50, 56] (by decide)), (m.upC 48 0 [50, 32] (by decide))⟩, ⟨(m.upC 48 0 [50, 16] (by decide)), ⟨(m.upC 48 0 [56, 32] (by decide)), (m.upC 48 0 [56, 16] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 48 0 [32, 16] (by decide)), (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩, ⟨(m.upC 48 1 [49, 50] (by decide)), ⟨(m.upC 48 1 [49, 52] (by decide)), (m.upC 48 1 [49, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [49, 16] (by decide)), (m.upC 48 1 [50, 32] (by decide))⟩, ⟨(m.upC 48 1 [50, 16] (by decide)), ⟨(m.upC 48 1 [52, 32] (by decide)), (m.upC 48 1 [52, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [56, 32] (by decide)), (m.upC 48 1 [56, 16] (by decide))⟩, ⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 51, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 0 [48, 53, 57] (by decide)), (m.upC 49 0 [48, 53, 17] (by decide))⟩, ⟨(m.upC 49 0 [48, 57, 33] (by decide)), ⟨(m.upC 49 0 [48, 57, 17] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 49 1 [48, 51, 53] (by decide)), (m.upC 49 1 [48, 51, 57] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 33] (by decide)), ⟨(m.upC 49 1 [48, 51, 17] (by decide)), (m.upC 49 1 [48, 53, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 53, 33] (by decide)), (m.upC 49 1 [48, 53, 17] (by decide))⟩, ⟨(m.sepC 50 (by decide)), ⟨(m.upC 50 0 [48, 54, 58] (by decide)), (m.upC 50 0 [48, 54, 34] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 0 [48, 54, 18] (by decide)), (m.upC 50 0 [48, 58, 34] (by decide))⟩, ⟨(m.upC 50 0 [48, 58, 18] (by decide)), ⟨(m.upC 50 0 [48, 34, 18] (by decide)), (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [51, 48, 54] (by decide)), (m.upC 50 1 [51, 48, 58] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 34] (by decide)), ⟨(m.upC 50 1 [51, 48, 18] (by decide)), (m.upC 50 1 [48, 54, 58] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)), (m.upC 50 1 [48, 54, 18] (by decide))⟩, ⟨(m.upC 50 1 [48, 58, 34] (by decide)), ⟨(m.upC 50 1 [48, 58, 18] (by decide)), (m.upC 50 1 [48, 34, 18] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 51 (by decide)), (m.upC 51 0 [50, 59, 35] (by decide))⟩, ⟨(m.upC 51 0 [50, 59, 19] (by decide)), ⟨(m.upC 51 0 [50, 35, 19] (by decide)), (m.upC 51 0 [49, 59, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)), (m.upC 51 0 [49, 35, 19] (by decide))⟩, ⟨(m.upC 51 0 [59, 35, 19] (by decide)), ⟨(m.upC 51 1 [50, 55, 35] (by decide)), (m.upC 51 1 [50, 55, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [50, 35, 19] (by decide)), (m.upC 51 1 [49, 55, 35] (by decide))⟩, ⟨(m.upC 51 1 [49, 55, 19] (by decide)), ⟨(m.upC 51 1 [49, 59, 19] (by decide)), (m.upC 51 1 [49, 35, 19] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)), (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩, ⟨(m.upC 52 0 [53, 48, 60] (by decide)), (m.upC 52 0 [54, 48, 60] (by decide))⟩⟩, ⟨⟨(m.upC 52 0 [48, 60, 36] (by decide)), (m.upC 52 0 [48, 60, 20] (by decide))⟩, ⟨(m.upC 52 1 [53, 48, 60] (by decide)), ⟨(m.upC 52 1 [54, 48, 60] (by decide)), (m.sepC 53 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)), (m.upC 53 0 [49, 37, 21] (by decide))⟩, ⟨(m.upC 53 0 [61, 37, 21] (by decide)), ⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)), (m.upC 53 1 [55, 61, 21] (by decide))⟩, ⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), ⟨(m.sepC 54 (by decide)), (m.upC 54 0 [50, 62, 38] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 54 0 [50, 38, 22] (by decide)), (m.upC 54 0 [62, 38, 22] (by decide))⟩, ⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)), ⟨(m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)), (m.upC 54 1 [55, 50, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [55, 50, 38] (by decide)), (m.upC 54 1 [55, 50, 22] (by decide))⟩, ⟨(m.upC 54 1 [55, 62, 38] (by decide)), ⟨(m.upC 54 1 [55, 62, 22] (by decide)), (m.upC 54 1 [55, 38, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), (m.upC 55 1 [54, 53, 51] (by decide))⟩, ⟨(m.upC 55 1 [54, 53, 39] (by decide)), ⟨(m.upC 55 1 [54, 51, 39] (by decide)), (m.upC 55 1 [54, 39, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [53, 51, 39] (by decide)), (m.upC 55 1 [51, 63, 39] (by decide))⟩, ⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), ⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.sepC 56 (by decide))⟩, ⟨(m.upC 56 0 [57, 60, 48] (by decide)), (m.upC 56 0 [58, 60, 48] (by decide))⟩⟩, ⟨⟨(m.upC 56 0 [60, 48, 40] (by decide)), (m.upC 56 0 [60, 48, 24] (by decide))⟩, ⟨(m.upC 56 1 [58, 60, 48] (by decide)), ⟨(m.upC 56 1 [60, 48, 40] (by decide)), (m.sepC 57 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 0 [59, 61, 49] (by decide)), (m.upC 57 0 [59, 61, 41] (by decide))⟩, ⟨(m.upC 57 0 [59, 61, 25] (by decide)), ⟨(m.upC 57 0 [59, 49, 41] (by decide)), (m.upC 57 0 [59, 49, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 0 [59, 41, 25] (by decide)), (m.upC 57 0 [61, 49, 25] (by decide))⟩, ⟨(m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)), ⟨(m.upC 57 1 [61, 49, 41] (by decide)), (m.upC 57 1 [61, 41, 25] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 57 1 [49, 41, 25] (by decide)), (m.sepC 58 (by decide))⟩, ⟨(m.upC 58 0 [59, 62, 50] (by decide)), ⟨(m.upC 58 0 [59, 62, 42] (by decide)), (m.upC 58 0 [59, 62, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 0 [59, 50, 42] (by decide)), (m.upC 58 0 [59, 50, 26] (by decide))⟩, ⟨(m.upC 58 0 [59, 42, 26] (by decide)), ⟨(m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)), (m.upC 58 1 [62, 50, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 58 1 [62, 42, 26] (by decide)), (m.upC 58 1 [50, 42, 26] (by decide))⟩, ⟨(m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)), ⟨(m.sepC 59 (by decide)), (m.upC 59 0 [58, 57, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 59 0 [58, 51, 43] (by decide)), (m.upC 59 0 [57, 51, 43] (by decide))⟩, ⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)), ⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩, ⟨(m.upC 59 1 [58, 51, 27] (by decide)), (m.pinC 60 0 (by decide))⟩⟩, ⟨⟨(m.pinC 60 1 (by decide)), (m.upC 60 0 [61, 62] (by decide))⟩, ⟨(m.upC 60 0 [61, 56] (by decide)), ⟨(m.upC 60 0 [61, 52] (by decide)), (m.upC 60 0 [61, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [62, 56] (by decide)), (m.upC 60 0 [62, 44] (by decide))⟩, ⟨(m.upC 60 0 [56, 52] (by decide)), ⟨(m.upC 60 0 [56, 44] (by decide)), (m.upC 60 0 [56, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [52, 44] (by decide)), (m.upC 60 0 [52, 28] (by decide))⟩, ⟨(m.upC 60 0 [44, 28] (by decide)), ⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), (m.upC 60 1 [61, 62] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), (m.sepC 61 (by decide))⟩, ⟨(m.upC 61 0 [60, 63, 45] (by decide)), ⟨(m.upC 61 0 [60, 57, 53] (by decide)), (m.upC 61 0 [60, 57, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 0 [60, 57, 29] (by decide)), (m.upC 61 0 [60, 53, 45] (by decide))⟩, ⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), ⟨(m.upC 61 1 [60, 57, 53] (by decide)), (m.upC 61 1 [60, 53, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 61 1 [60, 53, 29] (by decide)), (m.upC 61 1 [60, 45, 29] (by decide))⟩, ⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), ⟨(m.sepC 62 (by decide)), (m.upC 62 0 [63, 60, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 0 [63, 60, 54] (by decide)), (m.upC 62 0 [60, 58, 46] (by decide))⟩, ⟨(m.upC 62 0 [60, 58, 30] (by decide)), ⟨(m.upC 62 0 [60, 54, 46] (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 62 1 [60, 58, 54] (by decide)), (m.upC 62 1 [60, 54, 46] (by decide))⟩, ⟨(m.upC 62 1 [60, 54, 30] (by decide)), (m.upC 62 1 [60, 46, 30] (by decide))⟩⟩, ⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), (m.upC 63 0 [62, 59, 31] (by decide))⟩, ⟨(m.upC 63 0 [61, 59, 31] (by decide)), ⟨(m.upC 63 1 [62, 55, 31] (by decide)), (m.upC 63 1 [62, 47, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 63 1 [61, 55, 31] (by decide)), (m.upC 63 1 [61, 47, 31] (by decide))⟩, ⟨(m.upC 63 1 [55, 47, 31] (by decide)), ⟨(m.bitC 0 0 0 (by decide)), (m.conC 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 0 1 (by decide)), (m.conC 1 (by decide))⟩, ⟨(m.bitC 0 0 2 (by decide)), ⟨(m.conC 2 (by decide)), (m.bitC 0 0 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.conC 3 (by decide)), (m.bitC 0 0 4 (by decide))⟩, ⟨(m.conC 4 (by decide)), ⟨(m.bitC 1 0 0 (by decide)), (m.bitC 1 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 1 0 3 (by decide)), (m.bitC 2 0 0 (by decide))⟩, ⟨(m.bitC 5 0 0 (by decide)), ⟨(m.bitC 6 0 0 (by decide)), (m.bitC 9 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 9 0 1 (by decide)), (m.bitC 10 0 0 (by decide))⟩, ⟨(m.bitC 10 0 1 (by decide)), ⟨(m.bitC 11 0 0 (by decide)), (m.bitC 11 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 0 3 (by decide)), (m.bitC 11 0 4 (by decide))⟩, ⟨(m.bitC 12 0 0 (by decide)), ⟨(m.bitC 12 0 1 (by decide)), (m.bitC 12 0 2 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 12 0 4 (by decide)), (m.bitC 13 0 0 (by decide))⟩, ⟨(m.bitC 13 0 1 (by decide)), (m.bitC 14 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 17 0 0 (by decide)), (m.bitC 17 0 1 (by decide))⟩, ⟨(m.bitC 17 0 4 (by decide)), ⟨(m.bitC 18 0 0 (by decide)), (m.bitC 18 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 18 0 4 (by decide)), (m.bitC 19 0 0 (by decide))⟩, ⟨(m.bitC 19 0 1 (by decide)), ⟨(m.bitC 19 0 2 (by decide)), (m.bitC 19 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 0 4 (by decide)), (m.bitC 20 0 0 (by decide))⟩, ⟨(m.bitC 20 0 1 (by decide)), ⟨(m.bitC 20 0 2 (by decide)), (m.bitC 21 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 21 0 1 (by decide)), (m.bitC 21 0 3 (by decide))⟩, ⟨(m.bitC 21 0 4 (by decide)), ⟨(m.bitC 22 0 0 (by decide)), (m.bitC 22 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 22 0 2 (by decide)), (m.bitC 23 0 0 (by decide))⟩, ⟨(m.bitC 24 0 0 (by decide)), ⟨(m.bitC 24 0 3 (by decide)), (m.bitC 25 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 25 0 1 (by decide)), (m.bitC 25 0 3 (by decide))⟩, ⟨(m.bitC 26 0 0 (by decide)), ⟨(m.bitC 26 0 1 (by decide)), (m.bitC 26 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 29 0 0 (by decide)), (m.bitC 31 0 0 (by decide))⟩, ⟨(m.bitC 31 0 2 (by decide)), ⟨(m.bitC 33 0 1 (by decide)), (m.bitC 34 0 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 34 0 1 (by decide)), (m.bitC 34 0 4 (by decide))⟩, ⟨(m.bitC 35 0 0 (by decide)), (m.bitC 35 0 1 (by decide))⟩⟩, ⟨⟨(m.bitC 35 0 2 (by decide)), (m.bitC 35 0 3 (by decide))⟩, ⟨(m.bitC 35 0 4 (by decide)), ⟨(m.bitC 36 0 0 (by decide)), (m.bitC 37 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 37 0 1 (by decide)), (m.bitC 37 0 4 (by decide))⟩, ⟨(m.bitC 38 0 0 (by decide)), ⟨(m.bitC 38 0 1 (by decide)), (m.bitC 39 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 0 0 (by decide)), (m.bitC 40 0 2 (by decide))⟩, ⟨(m.bitC 40 0 3 (by decide)), ⟨(m.bitC 41 0 0 (by decide)), (m.bitC 41 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 42 0 0 (by decide)), (m.bitC 42 0 1 (by decide))⟩, ⟨(m.bitC 43 0 0 (by decide)), ⟨(m.bitC 45 0 0 (by decide)), (m.bitC 45 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 45 0 3 (by decide)), (m.bitC 46 0 0 (by decide))⟩, ⟨(m.bitC 46 0 1 (by decide)), ⟨(m.bitC 48 0 0 (by decide)), (m.bitC 48 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 48 0 2 (by decide)), (m.bitC 48 0 3 (by decide))⟩, ⟨(m.bitC 48 0 4 (by decide)), ⟨(m.bitC 49 0 0 (by decide)), (m.bitC 49 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 49 0 2 (by decide)), (m.bitC 49 0 3 (by decide))⟩, ⟨(m.bitC 50 0 0 (by decide)), ⟨(m.bitC 53 0 0 (by decide)), (m.bitC 53 0 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 54 0 0 (by decide)), (m.bitC 57 0 0 (by decide))⟩, ⟨(m.bitC 57 0 1 (by decide)), (m.bitC 58 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 58 0 1 (by decide)), (m.bitC 59 0 0 (by decide))⟩, ⟨(m.bitC 59 0 1 (by decide)), ⟨(m.bitC 59 0 3 (by decide)), (m.bitC 59 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 60 0 0 (by decide)), (m.bitC 60 0 1 (by decide))⟩, ⟨(m.bitC 60 0 2 (by decide)), ⟨(m.bitC 60 0 4 (by decide)), (m.bitC 61 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 61 0 1 (by decide)), (m.bitC 61 0 2 (by decide))⟩, ⟨(m.bitC 62 0 0 (by decide)), ⟨(m.bitC 0 1 0 (by decide)), (m.conC 6 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 0 1 1 (by decide)), (m.conC 7 (by decide))⟩, ⟨(m.bitC 0 1 2 (by decide)), ⟨(m.conC 8 (by decide)), (m.bitC 0 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.conC 9 (by decide)), (m.bitC 0 1 4 (by decide))⟩, ⟨(m.conC 10 (by decide)), ⟨(m.bitC 3 1 0 (by decide)), (m.bitC 3 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 3 1 3 (by decide)), (m.bitC 5 1 0 (by decide))⟩, ⟨(m.bitC 5 1 1 (by decide)), ⟨(m.bitC 6 1 0 (by decide)), (m.bitC 6 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 7 1 0 (by decide)), (m.bitC 7 1 1 (by decide))⟩, ⟨(m.bitC 7 1 2 (by decide)), ⟨(m.bitC 7 1 3 (by decide)), (m.bitC 7 1 4 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 9 1 0 (by decide)), (m.bitC 9 1 1 (by decide))⟩, ⟨(m.bitC 11 1 0 (by decide)), ⟨(m.bitC 11 1 1 (by decide)), (m.bitC 11 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 1 3 (by decide)), (m.bitC 13 1 1 (by decide))⟩, ⟨(m.bitC 17 1 0 (by decide)), ⟨(m.bitC 17 1 1 (by decide)), (m.bitC 18 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 18 1 1 (by decide)), (m.bitC 19 1 0 (by decide))⟩, ⟨(m.bitC 19 1 2 (by decide)), ⟨(m.bitC 19 1 3 (by decide)), (m.bitC 19 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 1 0 (by decide)), (m.bitC 20 1 2 (by decide))⟩, ⟨(m.bitC 20 1 3 (by decide)), ⟨(m.bitC 21 1 0 (by decide)), (m.bitC 21 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 22 1 0 (by decide)), (m.bitC 24 1 0 (by decide))⟩, ⟨(m.bitC 24 1 2 (by decide)), ⟨(m.bitC 24 1 3 (by decide)), (m.bitC 25 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 25 1 1 (by decide)), (m.bitC 26 1 0 (by decide))⟩, ⟨(m.bitC 26 1 1 (by decide)), ⟨(m.bitC 26 1 2 (by decide)), (m.bitC 27 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 29 1 0 (by decide)), (m.bitC 29 1 1 (by decide))⟩, ⟨(m.bitC 31 1 0 (by decide)), ⟨(m.bitC 31 1 1 (by decide)), (m.bitC 31 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 31 1 4 (by decide)), (m.bitC 33 1 0 (by decide))⟩, ⟨(m.bitC 33 1 1 (by decide)), ⟨(m.bitC 34 1 0 (by decide)), (m.bitC 34 1 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 35 1 0 (by decide)), (m.bitC 35 1 1 (by decide))⟩, ⟨(m.bitC 35 1 2 (by decide)), (m.bitC 35 1 4 (by decide))⟩⟩, ⟨⟨(m.bitC 36 1 0 (by decide)), (m.bitC 38 1 0 (by decide))⟩, ⟨(m.bitC 41 1 0 (by decide)), ⟨(m.bitC 41 1 1 (by decide)), (m.bitC 42 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 42 1 1 (by decide)), (m.bitC 45 1 0 (by decide))⟩, ⟨(m.bitC 47 1 0 (by decide)), ⟨(m.bitC 47 1 1 (by decide)), (m.bitC 47 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 47 1 3 (by decide)), (m.bitC 47 1 4 (by decide))⟩, ⟨(m.bitC 48 1 0 (by decide)), ⟨(m.bitC 48 1 1 (by decide)), (m.bitC 48 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 48 1 4 (by decide)), (m.bitC 51 1 2 (by decide))⟩, ⟨(m.bitC 53 1 0 (by decide)), ⟨(m.bitC 53 1 1 (by decide)), (m.bitC 54 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 54 1 1 (by decide)), (m.bitC 55 1 0 (by decide))⟩, ⟨(m.bitC 55 1 1 (by decide)), ⟨(m.bitC 55 1 2 (by decide)), (m.bitC 55 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 55 1 4 (by decide)), (m.bitC 58 1 1 (by decide))⟩, ⟨(m.bitC 60 1 0 (by decide)), ⟨(m.bitC 60 1 1 (by decide)), (m.bitC 60 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 1 3 (by decide)), (m.bitC 61 1 1 (by decide))⟩, ⟨(m.bitC 62 1 0 (by decide)), ⟨(m.bitC 62 1 1 (by decide)), (m.pairC 4 0 7 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 1 7 0 (by decide)), (m.pairC 4 0 8 1 (by decide))⟩, ⟨(m.pairC 4 0 11 0 (by decide)), (m.pairC 4 1 11 0 (by decide))⟩⟩, ⟨⟨(m.pairC 4 0 16 1 (by decide)), (m.pairC 4 1 16 0 (by decide))⟩, ⟨(m.pairC 4 1 16 1 (by decide)), ⟨(m.pairC 4 0 19 0 (by decide)), (m.pairC 4 1 19 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 21 0 (by decide)), (m.pairC 4 1 21 0 (by decide))⟩, ⟨(m.pairC 4 0 25 0 (by decide)), ⟨(m.pairC 4 1 25 0 (by decide)), (m.pairC 4 1 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 28 0 (by decide)), (m.pairC 4 1 28 1 (by decide))⟩, ⟨(m.pairC 4 0 32 0 (by decide)), ⟨(m.pairC 4 0 32 1 (by decide)), (m.pairC 4 1 32 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 1 32 1 (by decide)), (m.pairC 4 0 35 0 (by decide))⟩, ⟨(m.pairC 4 1 38 0 (by decide)), ⟨(m.pairC 4 1 44 0 (by decide)), (m.pairC 4 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 47 0 (by decide)), (m.pairC 4 0 52 0 (by decide))⟩, ⟨(m.pairC 4 1 52 0 (by decide)), ⟨(m.pairC 4 1 52 1 (by decide)), (m.pairC 4 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 55 0 (by decide)), (m.pairC 4 0 56 0 (by decide))⟩, ⟨(m.pairC 4 0 56 1 (by decide)), ⟨(m.pairC 4 1 56 0 (by decide)), (m.pairC 4 1 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 8 0 (by decide)), (m.pairC 7 0 8 1 (by decide))⟩, ⟨(m.pairC 7 0 11 0 (by decide)), ⟨(m.pairC 7 0 16 0 (by decide)), (m.pairC 7 0 16 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 7 0 19 0 (by decide)), (m.pairC 7 0 21 0 (by decide))⟩, ⟨(m.pairC 7 0 22 0 (by decide)), (m.pairC 7 0 25 0 (by decide))⟩⟩, ⟨⟨(m.pairC 7 0 26 0 (by decide)), (m.pairC 7 0 28 0 (by decide))⟩, ⟨(m.pairC 7 0 28 1 (by decide)), ⟨(m.pairC 7 0 32 0 (by decide)), (m.pairC 7 0 32 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 35 0 (by decide)), (m.pairC 7 0 38 0 (by decide))⟩, ⟨(m.pairC 7 0 44 0 (by decide)), ⟨(m.pairC 7 0 44 1 (by decide)), (m.pairC 7 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 52 0 (by decide)), (m.pairC 7 0 52 1 (by decide))⟩, ⟨(m.pairC 7 0 55 0 (by decide)), ⟨(m.pairC 7 0 56 0 (by decide)), (m.pairC 7 0 56 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 0 11 0 (by decide)), (m.pairC 8 1 11 0 (by decide))⟩, ⟨(m.pairC 8 0 16 1 (by decide)), ⟨(m.pairC 8 1 16 0 (by decide)), (m.pairC 8 1 16 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 19 0 (by decide)), (m.pairC 8 1 19 0 (by decide))⟩, ⟨(m.pairC 8 0 21 0 (by decide)), ⟨(m.pairC 8 0 25 0 (by decide)), (m.pairC 8 1 25 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 26 0 (by decide)), (m.pairC 8 0 28 0 (by decide))⟩, ⟨(m.pairC 8 1 28 0 (by decide)), ⟨(m.pairC 8 1 28 1 (by decide)), (m.pairC 8 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 32 1 (by decide)), (m.pairC 8 1 32 0 (by decide))⟩, ⟨(m.pairC 8 1 32 1 (by decide)), ⟨(m.pairC 8 0 35 0 (by decide)), (m.pairC 8 1 35 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 8 0 38 0 (by decide)), (m.pairC 8 1 38 0 (by decide))⟩, ⟨(m.pairC 8 0 44 0 (by decide)), ⟨(m.pairC 8 0 44 1 (by decide)), (m.pairC 8 1 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 44 1 (by decide)), (m.pairC 8 0 47 0 (by decide))⟩, ⟨(m.pairC 8 1 47 0 (by decide)), ⟨(m.pairC 8 0 52 0 (by decide)), (m.pairC 8 1 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 52 1 (by decide)), (m.pairC 8 0 55 0 (by decide))⟩, ⟨(m.pairC 8 1 55 0 (by decide)), ⟨(m.pairC 8 0 56 0 (by decide)), (m.pairC 8 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 56 0 (by decide)), (m.pairC 8 1 56 1 (by decide))⟩, ⟨(m.pairC 11 0 16 0 (by decide)), ⟨(m.pairC 11 0 16 1 (by decide)), (m.pairC 11 0 19 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 11 0 21 0 (by decide)), (m.pairC 11 0 22 0 (by decide))⟩, ⟨(m.pairC 11 0 25 0 (by decide)), ⟨(m.pairC 11 0 26 0 (by decide)), (m.pairC 11 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 28 1 (by decide)), (m.pairC 11 0 32 0 (by decide))⟩, ⟨(m.pairC 11 0 32 1 (by decide)), ⟨(m.pairC 11 0 35 0 (by decide)), (m.pairC 11 0 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 44 0 (by decide)), (m.pairC 11 0 44 1 (by decide))⟩, ⟨(m.pairC 11 0 47 0 (by decide)), ⟨(m.pairC 11 0 52 0 (by decide)), (m.pairC 11 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 56 0 (by decide)), (m.pairC 11 0 56 1 (by decide))⟩, ⟨(m.pairC 16 0 19 0 (by decide)), ⟨(m.pairC 16 1 19 0 (by decide)), (m.pairC 16 1 21 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 16 1 22 0 (by decide)), (m.pairC 16 1 25 0 (by decide))⟩, ⟨(m.pairC 16 1 26 0 (by decide)), (m.pairC 16 0 28 0 (by decide))⟩⟩, ⟨⟨(m.pairC 16 1 28 0 (by decide)), (m.pairC 16 1 28 1 (by decide))⟩, ⟨(m.pairC 16 0 32 1 (by decide)), ⟨(m.pairC 16 1 32 0 (by decide)), (m.pairC 16 0 35 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 35 0 (by decide)), (m.pairC 16 0 38 0 (by decide))⟩, ⟨(m.pairC 16 1 38 0 (by decide)), ⟨(m.pairC 16 0 44 0 (by decide)), (m.pairC 16 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 44 0 (by decide)), (m.pairC 16 1 44 1 (by decide))⟩, ⟨(m.pairC 16 0 47 0 (by decide)), ⟨(m.pairC 16 1 47 0 (by decide)), (m.pairC 16 1 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 1 52 1 (by decide)), (m.pairC 16 0 55 0 (by decide))⟩, ⟨(m.pairC 16 1 55 0 (by decide)), ⟨(m.pairC 16 0 56 1 (by decide)), (m.pairC 16 1 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 56 1 (by decide)), (m.pairC 19 0 21 0 (by decide))⟩, ⟨(m.pairC 19 0 22 0 (by decide)), ⟨(m.pairC 19 0 25 0 (by decide)), (m.pairC 19 0 26 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 28 0 (by decide)), (m.pairC 19 0 28 1 (by decide))⟩, ⟨(m.pairC 19 0 32 0 (by decide)), ⟨(m.pairC 19 0 32 1 (by decide)), (m.pairC 19 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 38 0 (by decide)), (m.pairC 19 0 44 0 (by decide))⟩, ⟨(m.pairC 19 0 44 1 (by decide)), ⟨(m.pairC 19 0 47 0 (by decide)), (m.pairC 19 0 52 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 19 0 52 1 (by decide)), (m.pairC 19 0 55 0 (by decide))⟩, ⟨(m.pairC 19 0 56 0 (by decide)), (m.pairC 19 0 56 1 (by decide))⟩⟩, ⟨⟨(m.pairC 21 0 26 0 (by decide)), (m.pairC 21 0 28 0 (by decide))⟩, ⟨(m.pairC 21 0 32 1 (by decide)), ⟨(m.pairC 21 0 38 0 (by decide)), (m.pairC 21 0 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 21 0 47 0 (by decide)), (m.pairC 21 0 52 0 (by decide))⟩, ⟨(m.pairC 21 0 55 0 (by decide)), ⟨(m.pairC 21 0 56 0 (by decide)), (m.pairC 22 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 32 1 (by decide)), (m.pairC 22 0 44 1 (by decide))⟩, ⟨(m.pairC 22 0 47 0 (by decide)), ⟨(m.pairC 22 0 55 0 (by decide)), (m.pairC 22 0 56 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 25 0 26 0 (by decide)), (m.pairC 25 0 28 0 (by decide))⟩, ⟨(m.pairC 25 0 28 1 (by decide)), ⟨(m.pairC 25 0 32 1 (by decide)), (m.pairC 25 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 38 0 (by decide)), (m.pairC 25 0 44 0 (by decide))⟩, ⟨(m.pairC 25 0 44 1 (by decide)), ⟨(m.pairC 25 0 47 0 (by decide)), (m.pairC 25 0 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 52 1 (by decide)), (m.pairC 25 0 55 0 (by decide))⟩, ⟨(m.pairC 25 0 56 0 (by decide)), ⟨(m.pairC 25 0 56 1 (by decide)), (m.pairC 26 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 32 1 (by decide)), (m.pairC 26 0 35 0 (by decide))⟩, ⟨(m.pairC 26 0 38 0 (by decide)), ⟨(m.pairC 26 0 44 1 (by decide)), (m.pairC 26 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 26 0 55 0 (by decide)), (m.pairC 26 0 56 0 (by decide))⟩, ⟨(m.pairC 26 0 56 1 (by decide)), (m.pairC 28 0 32 0 (by decide))⟩⟩, ⟨⟨(m.pairC 28 0 32 1 (by decide)), (m.pairC 28 1 32 1 (by decide))⟩, ⟨(m.pairC 28 0 35 0 (by decide)), ⟨(m.pairC 28 0 38 0 (by decide)), (m.pairC 28 0 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 1 44 0 (by decide)), (m.pairC 28 0 47 0 (by decide))⟩, ⟨(m.pairC 28 1 47 0 (by decide)), ⟨(m.pairC 28 0 52 0 (by decide)), (m.pairC 28 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 52 1 (by decide)), (m.pairC 28 0 55 0 (by decide))⟩, ⟨(m.pairC 28 1 55 0 (by decide)), ⟨(m.pairC 28 0 56 0 (by decide)), (m.pairC 28 0 56 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 28 1 56 0 (by decide)), (m.pairC 28 1 56 1 (by decide))⟩, ⟨(m.pairC 32 0 35 0 (by decide)), ⟨(m.pairC 32 1 35 0 (by decide)), (m.pairC 32 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 38 0 (by decide)), (m.pairC 32 0 44 0 (by decide))⟩, ⟨(m.pairC 32 0 44 1 (by decide)), ⟨(m.pairC 32 1 44 0 (by decide)), (m.pairC 32 1 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 0 47 0 (by decide)), (m.pairC 32 1 47 0 (by decide))⟩, ⟨(m.pairC 32 0 52 0 (by decide)), ⟨(m.pairC 32 1 52 0 (by decide)), (m.pairC 32 1 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 55 0 (by decide)), (m.pairC 32 1 55 0 (by decide))⟩, ⟨(m.pairC 32 0 56 0 (by decide)), ⟨(m.pairC 32 0 56 1 (by decide)), (m.pairC 32 1 56 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 32 1 56 1 (by decide)), (m.pairC 35 0 44 0 (by decide))⟩, ⟨(m.pairC 35 0 44 1 (by decide)), ⟨(m.pairC 35 0 47 0 (by decide)), (m.pairC 35 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 55 0 (by decide)), (m.pairC 35 0 56 0 (by decide))⟩, ⟨(m.pairC 35 0 56 1 (by decide)), ⟨(m.pairC 38 0 44 0 (by decide)), (m.pairC 38 0 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 38 0 47 0 (by decide)), (m.pairC 38 0 52 0 (by decide))⟩, ⟨(m.pairC 38 0 55 0 (by decide)), ⟨(m.pairC 38 0 56 0 (by decide)), (m.pairC 38 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 0 47 0 (by decide)), (m.pairC 44 1 47 0 (by decide))⟩, ⟨(m.pairC 44 0 52 0 (by decide)), ⟨(m.pairC 44 0 52 1 (by decide)), (m.pairC 44 1 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 1 52 1 (by decide)), (m.pairC 44 0 55 0 (by decide))⟩, ⟨(m.pairC 44 1 55 0 (by decide)), ⟨(m.pairC 44 0 56 0 (by decide)), (m.pairC 44 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 1 56 0 (by decide)), (m.pairC 44 1 56 1 (by decide))⟩, ⟨(m.pairC 47 0 52 0 (by decide)), ⟨(m.pairC 47 0 52 1 (by decide)), (m.pairC 47 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 56 0 (by decide)), (m.pairC 47 0 56 1 (by decide))⟩, ⟨(m.pairC 52 0 55 0 (by decide)), ⟨(m.pairC 52 1 55 0 (by decide)), (m.pairC 52 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 1 56 0 (by decide)), (m.pairC 55 0 56 0 (by decide))⟩, ⟨(m.pairC 55 0 56 1 (by decide)), ⟨extraU0, extraU3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| neg 32 ||| neg 38 ||| pos 48 ||| neg 60 ||| neg 65 ||| pos 66 ||| neg 71 ||| neg 77 ||| neg 79 ||| neg 96 ||| neg 106 ||| neg 107)) (b1 : f 1 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b48 : f 48 = false) (b60 : f 60 = true) (b65 : f 65 = true) (b66 : f 66 = false) (b71 : f 71 = true) (b77 : f 77 = true) (b79 : f 79 = true) (b96 : f 96 = true) (b106 : f 106 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 65, 77, 96, 121, 131, 132, 143, 155, 159, 193, 213, 215] := by
    by_contra hno
    have : (neg 1 ||| neg 32 ||| neg 38 ||| pos 48 ||| neg 60 ||| neg 65 ||| pos 66 ||| neg 71 ||| neg 77 ||| neg 79 ||| neg 96 ||| neg 106 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 3 : Nat) ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 96 ||| 2 ^ 121 ||| 2 ^ 131 ||| 2 ^ 132 ||| 2 ^ 143 ||| 2 ^ 155 ||| 2 ^ 159 ||| 2 ^ 193 ||| 2 ^ 213 ||| 2 ^ 215).testBit k = false
      have h3 : (2 ^ 3 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h96 : (2 ^ 96 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h131 : (2 ^ 131 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h132 : (2 ^ 132 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h143 : (2 ^ 143 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h159 : (2 ^ 159 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h3, h65, h77, h96, h121, h131, h132, h143, h155, h159, h193, h213, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 96/2=48 by decide, show 96%2=0 by decide] at ek; simp [b48] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 131/2=65 by decide, show 131%2=1 by decide] at ek; simp [b65] at ek
  · rw [show 132/2=66 by decide, show 132%2=0 by decide] at ek; simp [b66] at ek
  · rw [show 143/2=71 by decide, show 143%2=1 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 159/2=79 by decide, show 159%2=1 by decide] at ek; simp [b79] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have b79 : assign p 79 = true := by
    rw [show (79 : Nat) = CertH5.slot 14 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (14, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 14 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  exact C5Leaf.block (assign p) result b1 b32 b38 b48 b60 b65 b66 b71 b77 b79 b96 b106 b107
