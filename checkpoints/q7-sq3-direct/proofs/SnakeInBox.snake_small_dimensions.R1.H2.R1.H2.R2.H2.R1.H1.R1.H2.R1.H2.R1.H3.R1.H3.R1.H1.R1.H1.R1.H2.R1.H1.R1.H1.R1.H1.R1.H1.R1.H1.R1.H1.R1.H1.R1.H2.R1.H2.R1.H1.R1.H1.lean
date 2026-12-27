import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003))) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9866092675))) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 78582687194285503361908741) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547)))) (.fork (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 39034206347267) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 13745036271623))) (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159)))))) (.fork (.fork (.fork (.fork (leaf 40134925950983) (leaf 13745036271621)) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157)))) (.fork (.fork (leaf 40134925950981) (.fork (leaf 40133852274697) (leaf 40134926016521))) (.fork (leaf 40134926082057) (.fork (leaf 79790579942186610048679940) (leaf 79791760605864921497911300))))) (.fork (.fork (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (leaf 1155085) (.fork (leaf 24740152582149) (leaf 42332338626565)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24740957921293) (leaf 42333143965709)) (.fork (leaf 42334217707533) (.fork (leaf 42334217674757) (leaf 42334217805837)))) (.fork (.fork (leaf 80999653353768227677749252) (.fork (leaf 86321394720901) (leaf 95117487743109))) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669))))) (.fork (.fork (.fork (leaf 112711552868493) (.fork (leaf 95118293049477) (leaf 119691183188135269071143044))) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25840603766799)))) (.fork (.fork (leaf 25840603750407) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950))) (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063)))))) (.fork (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999)))) (.fork (.fork (leaf 113811198697607) (.fork (leaf 1187857) (leaf 82208726765350394861289480))) (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))))) (.fork (.fork (.fork (leaf 82209907429036952849055752) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680))) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)))) (.fork (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 29138736029701))) (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))))) (.fork (.fork (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117108525670533)))) (.fork (.fork (leaf 117110136348821) (.fork (leaf 122108149311589196837830788) (leaf 1237015))) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863)))))) (.fork (.fork (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 47832447049751) (leaf 84022336846697872777953286)))) (.fork (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407))) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))))) (.fork (.fork (.fork (leaf 118209782161559) (.fork (leaf 100615985488007) (leaf 118208171532423))) (.fork (leaf 118209782210711) (.fork (leaf 118209782145159) (leaf 122712686017380005652349062)))) (.fork (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717090412722577554) (leaf 122713866717087114120544390))) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 18143619768341))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13745439023113) (leaf 48929945346069)) (.fork (leaf 18143619768329) (.fork (leaf 48929945346057) (leaf 18143619751945)))) (.fork (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 119307280507029) (.fork (leaf 119309428007063) (leaf 119309428007061))) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)))) (.fork (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259)))))) (.fork (.fork (.fork (.fork (leaf 1946378251) (leaf 6107144219)) (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959644179)))) (.fork (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819))) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))) (.fork (.fork (.fork (leaf 10537361555) (.fork (leaf 12550643867) (leaf 14698127515))) (.fork (leaf 12550660251) (.fork (leaf 10403078283) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 51129505521691))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 33537051025429)) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837)))) (.fork (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 121506840682651))) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805))))) (.fork (.fork (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843))) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 18144022454295)))) (.fork (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))) (.fork (leaf 52228882915343) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)))))) (.fork (.fork (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209))) (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817))))) (.fork (.fork (.fork (leaf 35736342700049) (.fork (leaf 106113677910169) (leaf 106113677910161))) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 106113677893777)))) (.fork (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617))) (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 54428308889603)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))) (.fork (leaf 88255274414894044227608610) (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860))))) (.fork (.fork (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (.fork (leaf 125905692565637) (leaf 125906229436549))) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359)))))) (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943)))) (.fork (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 56628540137479))) (.fork (leaf 88858040197222780681601030) (.fork (leaf 88859811120685952419553314) (leaf 88859811084653856798556166))))) (.fork (.fork (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319))) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127005338427527))) (.fork (leaf 127005875298439) (.fork (leaf 127550160291368085226799238) (leaf 1384489))))))) (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128104447402149) (leaf 128105521160359)))) (.fork (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896))) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))))) (.fork (.fork (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341)))) (.fork (.fork (leaf 59926403964965) (.fork (leaf 59927477723179) (leaf 90671650296583557193433100))) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460059301) (leaf 95119232770189))) (.fork (leaf 130303739125925) (.fork (leaf 103915460059277) (leaf 103915460010125)))) (.fork (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220))))) (.fork (.fork (.fork (leaf 1433647) (.fork (leaf 61026049810447) (leaf 91276186993368266130636814))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 105015105904807) (.fork (leaf 96218744414351) (leaf 131403384971431))) (.fork (leaf 105015105904783) (.fork (leaf 105015105872015) (leaf 129966536164050399005032590)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670)))) (.fork (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957))) (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085))))) (.fork (.fork (.fork (leaf 106114751783081) (.fork (leaf 106114751783057) (leaf 106114751766697))) (.fork (leaf 106114751766673) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))) (.fork (leaf 1482805) (.fork (leaf 33538661834773) (leaf 64325524299827)))))) (.fork (.fork (.fork (.fork (leaf 29140480991253) (leaf 64324987412501)) (.fork (leaf 64325524299813) (.fork (leaf 64325524299797) (leaf 64324987297813)))) (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 103915996995749))))) (.fork (.fork (.fork (leaf 99517816152213) (.fork (leaf 134702859460773) (leaf 131779851142528144019587220))) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 65425170161715))) (.fork (leaf 30239992635415) (.fork (leaf 65424633258007) (leaf 34638307581975))))))) (.fork (.fork (.fork (.fork (.fork (leaf 65425170161703) (leaf 65424633159703)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126))) (.fork (leaf 135802505322675) (.fork (leaf 100617327796375) (leaf 135801968418983))))) (.fork (.fork (.fork (leaf 135802505322663) (.fork (leaf 135802505322647) (leaf 135801968320663))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577))) (.fork (leaf 35737953558581) (.fork (leaf 35737953558553) (leaf 66524816023607)))))) (.fork (.fork (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288719513))) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 106115288604825))))) (.fork (.fork (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))))) (.fork (.fork (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))))) (.fork (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 4362575929))) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 4362543153))))) (.fork (.fork (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601))) (.fork (leaf 8657575985) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585))) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559201))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))) (.fork (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))))) (.fork (.fork (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 1613893) (.fork (leaf 55530505183301) (leaf 42336097181701))) (.fork (leaf 55530236715013) (.fork (leaf 97926681115941660810297348) (leaf 117111747322053)))))) (.fork (.fork (.fork (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173))) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125907840311429)))) (.fork (.fork (leaf 136617030250594996665729156) (.fork (leaf 1630279) (leaf 47834058006599))) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719))))) (.fork (.fork (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 98531217785703672605851654))) (.fork (leaf 98531217821732469624815622) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)))) (.fork (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679))) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127007486173319))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137221566992414602499211398) (leaf 1646665)) (.fork (leaf 40136939708425) (.fork (leaf 44535120437257) (leaf 99135754527527676485877828)))) (.fork (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 128106595147973) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))))) (.fork (.fork (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498))) (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 59928551710789)))) (.fork (.fork (leaf 59929625469003) (.fork (leaf 59929625468997) (leaf 51132458639373))) (.fork (leaf 59928551661581) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)))))) (.fork (.fork (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939107644646129676) (.fork (leaf 100344827939109294114897932) (leaf 121509793800333)))) (.fork (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177109791426989293708) (leaf 1695823))) (.fork (leaf 52232238784583) (.fork (leaf 52232238784527) (leaf 52232104534087))))) (.fork (.fork (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 52232104534031))) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)))) (.fork (.fork (leaf 122609439694991) (.fork (leaf 122609439662223) (leaf 139639713815582235803861190))) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158)) (.fork (leaf 62127843434573) (.fork (leaf 62127843434569) (leaf 62127843434513)))) (.fork (.fork (leaf 62127843418185) (.fork (leaf 62127843418129) (leaf 62127843385361))) (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191138354948751506) (leaf 134705007239381))))) (.fork (.fork (.fork (leaf 134704738771141) (.fork (leaf 119311307415701) (leaf 134704738771093))) (.fork (leaf 121510330671253) (.fork (leaf 134705007206549) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))) (.fork (leaf 141453323896928613806145684) (.fork (leaf 141453323896930263274913940) (leaf 103367511432038939215151174)))))) (.fork (.fork (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 135804250415303)))) (.fork (.fork (leaf 122609976533143) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950))) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))))) (.fork (.fork (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 66526426882121))) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426767385)))) (.fork (.fork (leaf 123709622509781) (.fork (leaf 119311441764553) (leaf 136903762043093))) (.fork (leaf 119311441764505) (.fork (leaf 123709622509769) (leaf 136904298930391)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709622509721) (leaf 136903762043033)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337)))) (.fork (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329))))) (.fork (.fork (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 67626206978075))) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 105181121531399715726983196)))))) (.fork (.fork (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261)))) (.fork (.fork (leaf 139103322218653) (.fork (leaf 139103053652125) (leaf 1826911))) (.fork (leaf 69825364418591) (.fork (leaf 105784551419033653416149022) (leaf 123710025162959))))) (.fork (.fork (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863))) (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 122609976598687)))) (.fork (.fork (leaf 140202699514015) (.fork (leaf 144476007398866557538582686) (leaf 123710025212121))) (.fork (leaf 141302345490653) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512))))))) (.fork (.fork (.fork (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 226)))) (.fork (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323))))) (.fork (.fork (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035))) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435)))) (.fork (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15772459235))) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603)))))) (.fork (.fork (.fork (.fork (leaf 15772475619) (.fork (leaf 15504007363) (leaf 15504007331))) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 57731139264549))))) (.fork (.fork (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101))) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130307497681061) (leaf 134705544192197)) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 1892455)))) (.fork (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639))) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))))) (.fork (.fork (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239)))) (.fork (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567))) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))))) (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 66528037642343)) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341)))) (.fork (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313))) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 136904835915977))))) (.fork (.fork (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593))) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185)))) (.fork (.fork (leaf 147498100659037338362216648) (.fork (leaf 1925227) (leaf 67627280851043))) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613)))) (.fork (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637))) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 139104127590605))))) (.fork (.fork (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 148706731317236538923385004)))) (.fork (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103))) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767)))))) (.fork (.fork (.fork (.fork (leaf 62129856700463) (leaf 140203773452495)) (.fork (leaf 140203773452463) (.fork (leaf 131407143362735) (leaf 140203773255855)))) (.fork (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 62129856946225))) (.fork (leaf 62129856716849) (.fork (leaf 70926084186193) (leaf 62129722499121))))) (.fork (.fork (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136))) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306044981) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))))) (.fork (.fork (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461493))) (.fork (leaf 139104664330421) (.fork (leaf 151125025727869210456785076) (leaf 2023543)))) (.fork (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023)))))) (.fork (.fork (.fork (.fork (leaf 69826975162455) (leaf 69826975162423)) (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 151729562424653919393988822))))) (.fork (.fork (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414))) (.fork (leaf 2039929) (.fork (leaf 66528440393817) (leaf 66528440393785)))) (.fork (.fork (leaf 66528440295513) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905775554777) (leaf 136905775456473)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)))) (.fork (.fork (leaf 152334099125939478508273848) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 8389615723) (.fork (leaf 8389615707) (leaf 8523833459))))) (.fork (.fork (.fork (leaf 8523833451) (.fork (leaf 8523833435) (leaf 8523833403))) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255266907)))) (.fork (.fork (leaf 8255266875) (.fork (leaf 17114833147) (leaf 16980599019))) (.fork (leaf 16980598971) (.fork (leaf 17114816747) (leaf 17114816699)))))) (.fork (.fork (.fork (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707))) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 68727732084797) (.fork (leaf 68727732019261) (leaf 141304224768237))))) (.fork (.fork (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757))) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578824383) (leaf 140204578693311)))) (.fork (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041))) (.fork (leaf 70926621089857) (.fork (leaf 141304358969537) (leaf 141304358772929))))) (.fork (.fork (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745))) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))))) (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 4227333)) (.fork (leaf 4243717) (.fork (leaf 4227337) (leaf 4260105)))) (.fork (.fork (leaf 4276489) (.fork (leaf 4309257) (leaf 4227341))) (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111))))) (.fork (.fork (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227349)))) (.fork (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4227353))) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4276521))) (.fork (leaf 4309289) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911)))))) (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227389))) (.fork (leaf 4243773) (.fork (leaf 4227393) (leaf 4260161))))) (.fork (.fork (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397))) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167)))) (.fork (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))) (.fork (leaf 4309321) (.fork (leaf 4211019) (leaf 4292939)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4211023) (.fork (leaf 4211027) (leaf 4325715)))) (.fork (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227421))) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191))))) (.fork (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813)))) (.fork (.fork (leaf 4211047) (.fork (leaf 4227441) (leaf 4260209))) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513)))))) (.fork (.fork (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211071))) (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453))) (.fork (leaf 4473221) (.fork (leaf 4407687) (leaf 4473223))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4489613) (.fork (leaf 4424081) (leaf 4456849)))) (.fork (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4473237))) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239))))) (.fork (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))))) (.fork (.fork (.fork (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863))) (.fork (leaf 4489631) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4473255) (.fork (leaf 4424105) (leaf 4456873))))) (.fork (.fork (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))) (.fork (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))) (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4407743))))) (.fork (.fork (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))) (.fork (.fork (leaf 4424133) (.fork (leaf 4473285) (leaf 4407751))) (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905)))))) (.fork (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4489675)))) (.fork (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525))) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4489679))))) (.fork (.fork (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149))) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767)))) (.fork (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4489695))) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4424169) (leaf 4473321))) (.fork (leaf 4506089) (.fork (leaf 4424173) (leaf 4440557))))) (.fork (.fork (.fork (leaf 4489709) (.fork (leaf 4407791) (leaf 4489711))) (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953))) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))))) (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))) (.fork (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725))) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 1204235))))) (.fork (.fork (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560))))) (.fork (.fork (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 745483))) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187)))) (.fork (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555))) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259)))))) (.fork (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))))) (.fork (.fork (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11543928876))) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523)))) (.fork (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526))) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))))))) (.fork (.fork (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643)))) (.fork (.fork (leaf 13422977096) (.fork (leaf 14362001427) (leaf 14362501206))) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315))))) (.fork (.fork (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))) (.fork (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))))) (.fork (.fork (.fork (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176)))) (.fork (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776))) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))))) (.fork (.fork (.fork (leaf 117657945423896) (.fork (leaf 10201292824) (leaf 14698086424))) (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248)))) (.fork (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616))) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))))) (.fork (.fork (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 14362001443))) (.fork (leaf 14362632278) (.fork (leaf 745507) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003))) (.fork (leaf 15033720928) (.fork (leaf 1925155) (leaf 1335403)))))) (.fork (.fork (.fork (.fork (leaf 1925283) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 95669054717996))) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548))))) (.fork (.fork (.fork (leaf 109962706092076) (.fork (leaf 117659287601196) (leaf 14698250284))) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108)))) (.fork (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916))) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109962840309806) (leaf 117659421818926)) (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 11677818926)))) (.fork (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406))) (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12550832180))))) (.fork (.fork (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996))) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116)))) (.fork (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564))) (.fork (leaf 136351522422836) (.fork (leaf 12550848566) (leaf 12214362166)))))) (.fork (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 117659958689846) (.fork (leaf 14698332214) (leaf 123157516910646)))) (.fork (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 12214755382))) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))))) (.fork (.fork (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 14362828886)))) (.fork (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027))) (.fork (leaf 15033917536) (.fork (leaf 1925179) (leaf 1532011)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925307) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 14362001475) (leaf 14362894422))))) (.fork (.fork (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072)))) (.fork (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723)))))) (.fork (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 117661166649416)))) (.fork (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216))) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952))))) (.fork (.fork (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 14362042454))) (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362173526)))) (.fork (.fork (leaf 15772336214) (.fork (leaf 14362239062) (leaf 16309207126))) (.fork (leaf 136353804124246) (.fork (leaf 15033172059) (leaf 15034179680))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925211) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 942171) (leaf 1990747)))) (.fork (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16643981403))) (.fork (leaf 16644792440) (.fork (leaf 15033262176) (leaf 15772418144))))) (.fork (.fork (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 136354475212896))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419)))) (.fork (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))) (.fork (leaf 37716295688) (.fork (leaf 37850546188) (leaf 39193231434)))))) (.fork (.fork (.fork (.fork (leaf 39327498320) (.fork (leaf 40133034092) (leaf 40267268206))) (.fork (leaf 4964915) (.fork (leaf 41478251061) (leaf 5145195)))) (.fork (.fork (leaf 5227125) (.fork (leaf 5309055) (leaf 5390985))) (.fork (leaf 5472915) (.fork (leaf 5554845) (leaf 5636775))))) (.fork (.fork (.fork (leaf 5718705) (.fork (leaf 5800635) (leaf 48324190793))) (.fork (leaf 49129595467) (.fork (leaf 6079197) (leaf 6161127)))) (.fork (.fork (leaf 6243057) (.fork (leaf 6324987) (leaf 6406917))) (.fork (leaf 53290852951) (.fork (leaf 6513241) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x10011ffe60b4440b825f81e1c0f17078da3c789e6b63aa0800891b47ff98279102c08ba049381ce01d5c075e03b083b381da48ed6076d96f8d0a080a0a028301d69bf10564e1d8f0fff3046a29cc1d0c0ebe078583dbc0f7007bc07bda3df80f8207c22dd781ee99e5c50900f890fff2f9422dc8c1088f0f03c7217081e24cf2e7d890fff304023a2cacc63a6a1ffe607843b103b4d0b840764679702e183b843ffcc0ae874a07c901f281f7e87e103f101f901f945c1342820282814160a0e055982abc0f448f33425f181740f5485362fba03ea99e5c0b860fcd605b02e10faaa79b13cb89d9056cf0fcd0fff3025a3dcc1f2e87ce03e896f8d0a0804be302602e1a7a6416051edc3ffcbe5e602e45eb818f018f40c7b031f03e18179605e803f436f8d0a080a0a0505814180ab4055402ab02abc1e94879c6fc4012f81f5ec38b02e3019787ed43ffcbf780fce07e901d300f7c0f9607ff826fcbfda0fab70108285affdc3ffc9e6c0a5b0537814e014d4053603bd23f4d1ece8f5643431642114140ab302aa1174d193e04723003a902d1b24b9d2434601aa01ad543a60800cf361f5087e6089fe982b4485a1b4911960d16020621ad228043ffc0b880fd3434317fc114140a0b2ff783d190f34d7d12b970fffb4110fff050557fe87ff81604a00e8538050b13d901e8c8a0a2d75218402c5e86c846c9a36591a2c0d1b0348034ec1a8c0d1f2fe8a25e8817e877a46ed3434c0db43f171ecf0cca47ff93cd81716077a48c69434c22f80f6767370fc5d976a0f56436d03248974207321cd601989b6940caa2ff704006fc8a3dc81f3e080a02f316f8d0a080a0a0505814180ab40aaf079f23cb9097c584a5cbcb7ea06c4c1f4a0cb40c2b2fcd1165487c207a842d2016f094988f8e435f234780da80c9a42f34f360563029a84196898e4353234580d8805bcb08b5f8543a101d44b7c685040505014180e7caeb0679b016049e5d3c32091c8cca6fb1229dc0a780f7f07c396f8d0a080a0e055982abc097c5f670775b7dc80b843ddaafa2535e307b4f3602c093cb87e48cec807c5218401e9e8d13029c16c6c565c2e3c171c0f8a47bb230aeb6bc2e1cbebc858105c35f32afac16f8d0fb08efa42e316ba07edc141014140a0b028302acc0aa80aaf02e103bbd0fac07d803d021e61adae84be030817d18170c3eca481686c846c92364d1b2c8d1603460346c0d200d3b0354035a81a8c0d1f2c3833d3514d407b16c37a327e874d3cb81fb650beb7c70fff07cd03f3dbe52cf2e05c307ec82e10fae85e3a33291ffe5e622f8522f9817ce0672067303a7c0ed80f9a07eb03f3dbd780ef744bd97c301f5c8a6f050b12b08afe08a0a050581e911e6eb4bc307b4f2e220fc88587ff97be51d2e0768078d03e480f940fbf43f203f28b826debc028203bcd097c52130537dd7baf7b23c3c1e4d72b20802848e47ff97b9508280936049b81d881da6876e076f17af0b89acf2e03b83107c1a276f9a1ffe5ebb03f403f481d3407be07cb03e5cbd78077a44bd157c10b025007453902858a03e5ecb42af01580a04a4b8f448d212310db42b31a6ab040142472afc5580a2bdc036d02469091886e426f717af512be08ea2703b0d4a9a8848e847f5e278200a1239097c5ea74413021dc08780e8b03a903a98bd5088fe2f54b3cb80ea88a16220f8344d86a55934747d793c739c1005178e89bf050b17a690acc0ad302b503dcc0fa007d12987b3cba98741001bc505e8747b903e781f3e080a02f303e2db7c68a0b02ad02abcbd12459527a82196a852429bcbc661dda091c8cca6f3f229dc0a780f8707bb323889e5d6ba6bcdc8a5b05630157014de05382f3816f8d14140a0b2f38a3ebd9e5c3f6abc2f33060c785e171df55e6a431e11870bc9e3beab7c68a0a2f32974cd8b2b3fc29e5c50be4689cff0820023ffc102604380737839d80e840e8a03a501d310e9c07512df1a14101414073e6f1403a399eb33d6e08008fff2f13a15981d160762078783dc81f240f9647cd03e7c101405e62dd02141014140a0b028301568155e04be2f1403e2dbc66459527a82196a85353cd80a7007d2461582ddc954c898e46a721a301af405a494990581aa87040142473774914b6056102b102b180ab85cac2f0ba10500938076c029c01dc19e5d71360802848e47ff9782d104c0877021e024e812760e9a474f83a9ab2fc22a81ffe05380535177fd0f940fbf43f103f28a42607e667970faa8200a2f1d1ffe5df34569815a81ee60f9743e701f449e988581a61f5dde6ef4a3dfc0f800f8707c536e399e5c0a0a28f30f76aeee230e80fd88f6a434313cb8bbbe07a4450514c6ecfc413e2888d57c10b03401ebbb4cf2ea9d7554303eb01f60b6b68a0a050581e8169cc1e6208028bc747ff974950a080a0a050581418141c0ab3055797709130e078e43c803c9e824c2f1d19948fff2ec222f980c4006210623019c819cc0e9f03b603f3d0f488f37586d212f80db40db3037c1257d4864183d46e32371d1b5e0db206eb81bf81bf45d9f42af015800a0089c613d55d9a121c214090a8c10572221048e455b82a7c80745d8b46d7837180df8536204f521279138c06ec52b6236c86ff412391bae06fe024f295b1111c09c69e5b0fff2ebd23a5c0ed007ca07dfa3f28097c52132b080faa87ff93cd8ba605d6e07e903a681da607be07cb83d19abe085819e650401424737565082804600231024dc1dbc0eb3425f171359e5c0770468996b819e6c05ba21e933b200c205c0d0eb90401424737545104c0877021e024e81d4d598208028bc76ea2a2b4c0ad40f7303e894c3d0b024f2e27a62344e842412391994dd39679716ba51a265d3b453b814f01f0f4c72097c310ca14d554303ec03dd8ba6684be0689cfa483ec012f88b2b3d421ffe4f36074f03b5c1efe0f9b03f503f391e8ec9ea279907d687ff972b0ba385d1e461d03a781daf72aeb5d48610ba3707e2b8270401424723ffcba1c841402300118408c40936049b83b4d0ed80edeb89d0bc7466523ffcb9ce8be6067303a7c1f9e8d0b2e7401fb19e5c0a671205a3eb9a39e0d9247b521a301abc5cf52e3682858b9e4924620c7055e02b202b2ae7541005a05486e4436d01be00e2009ce638c1021a888b590eaa3c344ee56c33291ffe4f362e5f372b51a140564068981a201a1c0fd2074d01ef81f2e0ce7439821cc91ccc8daf036d036dc1bdc0db30723957c12c5e8c2e0364236491b268d1603460346c9ec80d6e06af035181aae0f4648c692e224a7c3ffcb96e0e9a07e9a1a189e5c0a67b1dd5cb503aa5ae98200a1a189e5c0a67030b163351d1e8826aa87065ab94f0f1fa1470f7f07cd81fa8b72a3f3a178e8cca47ff93cd8b8d48be6061d019c819cc0e9f03b603f3d1a165aea430817249231a8d46468d8364c2c5f66eeaeca0fae4b17a1b211b248d9346cb234580d180d1b0348034ec1adc0d5e036b035181aae0d1f08be012f8142c310b03322331d192e5c6f27d281f71195c0f6a464901eb18a028aa628ac59358298032483d641005158e50aca3cf0cca47ff9704cb8b88ce3075303b781fa4be87472d236bc1bae10ad050b310c8200a12391ffe5c4c420a0118008c20462049b024dc1da68ed72d7521840b81255430ec90fff279b170581f9c0e9a03df03e5cb5d486102e0ba58bd185c06c846c92364d1b2c8d1603460346c0d200d3b06b7035781a8c0d57068f846341a16117c07ff828589ec80f466e0e93e941f6cae89651421b681cb48e5e4399036bc1b6e49de0391037ca4a7c3ffc0a600a5e07ab23d9d974313121fff703a091cdbe3449d550987ff83a5c0ed00fbf47e55be3aaa18fab953e232481c0cbc940cc94f362797058bd0ee086c846c9a36591a260538068b0346c0d200d3b06a30347cb7cc917c08c682e18097c0a162df4a14c014bc075c475db6f2c7dca86da038501cc8a07d41229f4a0ecb5cba54bc8755a25ec171f40e6091c8cca6de1a17301734074a076703c5c1f2407ca2c84b3cb80fcc8d13029c02e18b798871e471fa36bc0db40722037c4f60825f05e085e3a1c791c7e8daf036d01c880e5c4ac388ed04006ddba205c0eac0f0e03c893cd40f10d64d077135ef4b5d01e52b75c8bd707c301f40b75e0faf6797137bc7ed41606b2741001b7408408040981d081d145ba2074735ec41d4e86862c8959dea79714240753d6e390bd4076a07bf83e6cb72a0ef66dcb33cb8b6b03f5eac9a1f5ab72007d66dc8a171a98d56ba07ebd3cb8a1203f5e091c8cca679b16d6d14ee053c03af03dc81ee65aea430816d91b6d4cf2e0b17a3e290d908d9346cb214e01a260d16068d81a401a760d46068f8463422f804be24712285816e40acb686392ed47af43dd9af7ed7ab03430185814cf62fe1dd6897b2daf83dd9171d57869e5c0f8a468982e3df4356d110b025b49b6ad0d1305c7d0a4ada8a1598b5fe8c2b26f787d2a79716d39a1203e9aa12054eb425f02dca872d6c4c66541d849eac0edf468982e1a818c10011236db2a440b022ec08bc07610403810181d8edaea6d9b9593475556cd514cf5e16137e5b30468b01b2048176b321a4c0d3b2bd98b3ad121684b810df5b2442b301f19af560fa64343591ead8083e2ca6808b7222ea226fcb6388686ace15b03ace10e124385238591b5e06da06db81c880df12e6e153c0ce7464702f1d974206624294019580a4c0a5204e7237b91b5e0704039105661f61c196814cf6322ae52d84aaa870f8b684881f490d0c5ae76d428297c0a620a5b03bb23d7d0f50897b2d76a159020108732436d4a4ba79b028580b493046b5cb6b9a1f1546920d0d644a0d0d66ea11556b860802848e4208824eeb724342ed6ec3b2d619486daa979040047ff96b19081408ba03af01d841d9c0ed2476b03b6cb5960ec76b26967e11d548a672bd90edfa79710f491dbe8b720689d0318200a12391ffe5a84420a0118008c204620463024dc09380e6f075783b4d0ed80ede025f16a250b024f2e1f9221dc116e40d132d4983aada0868a720374237491ba68dd646d7836c80db40dba038201c881cac071a071f8397cb52c0bc642f12f0881994c4d14a8f0bc75604922902fb416e81d968bc76a5e21b681c6c0e3a072381cb80a7128720ec8d64d0755b5dc514cf66ea178e8cca47ff969990be40be60339033981e3c0fcf425f169bc1f5cd9f8452d95d9514ce0531077ba1eb1142d5f820b024f2e1f9221fb11a265a68452dd9f8a442a285ab0a4123919948fff2d23217301734074a078b81f281f7e8fca025f169290b024f2e1f9221f9916e40d1302f021c791c7e8daf036d01c880df0072e029c4a1887d536451ac985912ae9b0fff2cfc2296cb4708f0a078703c6d0f244f3503c4359341dc48a672d160794ad08a12f8b4528742074501d44b4540e8e6b26839c914ce0ea746898171a82353cd9f3956868ae76cf2e2bd0a2dc8acac048e46653687514ee053c07c3d243a8d22344c8fdf40ba0b025a132bc7168551f0f5efeaf5e0fdb9745065a2c8957cf87ff83f480e9807be07cb940350b025a06432d16448afac1dea1ffe0fd36aa1a17200ef485320298029781eac8f67450b15ed4b04e535caed70fff2cf5167750eac0f0a078703c6d1e3c4f3503c436695ac9a065a2c890ee2820023ffc08100742074501d310e9c59a5432d13cb8b2244f596b268e72acec21d841ee607ce2cdd59a587ff9674516e457aa6cb7b66e90b843b4ab3988ed62cc033cb8aa8765be19948fff2cdd166e519cc0fcf43f6212f81a2659bb450b014e0a15005a427910bfa474335906aeca3eba0cb565b6b30059b544bf039dabde4123919948fff2cd2a29dc0a780f0a07b903dcc0f7c8f8707c535ea9097c0d1305b93e8687ff966841fa4074cb2eb04be2ccda15981e1c07d12cbc0fa6accb21e481f3e57aa45b947ef820036645102408132cbc0ea7acc4217b00fa48d13285222dc8171e05c61f058776acc2937e8ad9d4c3a0b0259826bde8794ab9e22dcabd5410011ffe040a040b01d781da48edb076fb5ea91a260b72a1490f1b07cb03e5ca01ad7aa42c0d7b3832d13d581ffe595942b301d881ee40f9207cb23e681f3e04be2cae21604b2ba8b7205bb931e03bb4169163bc3e2d142c3978a6e10bc7466523ffc9e5c591e2c96a18840c440672067301db01f9e8fae6ca483bdd142d5fe2115404be050b164e80fb88b7e10e382bdc175e0b3b655e21c597afa0daf06e34af785bb0170878b259312c97144450f48855e1db815cb83672346c1b4e60aeadb460ae1ffe592803b203ead1f5564621ffe5923076983efcb225645e091cd920424e564eac8916452c8bc3ffc1d8c0f9743e701f19b2255f0eb225309e1ffe55436be7d7b987e515f547d543ffc11fc0a672c8421d281e2e07ca07dfa3f28b0343eaa1ffe58ee45eb03a6c1f3607ea05e502f3c1f9c87d66c7e2185ac77c54a1593e45b606cd21b391a2c0d1b0345034f8b1deb96445bb163387dbc170a98cc3ffcb1d28f0e078db59383c443ffc9e6c58cf07e901d300f7c0f9707d5a26fcb1a2a40b46c9a346c1a8c118d2aa1a2dc8142c58d2429b029a81eacd1da1ecf5827b0d757b045b955f084dfd8cd85bf5543ac6421d081d14075124f40e8e85e3a3329b17e85f4067181f619e7404be2c14c7ef825f161b8aca04f3629a022dc8af60d846430801844a63606c846c92364d0d948d96468b01a301a360d1e0348034ec1acc0d6e036901aa01abc0d4606ab81ac81a3e118d2c4e02858b0f5626a14d405c20f634f362c3581ec51ea6d87065da961ecb0f807a06092226cc153606da04e721cc81bdc900806d782b2d0e000704029f028687934a3f958692325c11b6065e4513890ba4a84f65a51a8400829b161ac0f62d87525d707a0a092226cc9d4a43e1054dd642a7a9816f07d3c3dcc1eec85c2abc30fff279b16120b09457b06c23218440d908d9246c9a34580d180d1b06b701aa01abc0d4606ab846340b840f5668ed03d9d93c886da03720572c1e8cc95002740317c2fac854c86db0fff120b8f96828714d72c204902ebd841001159e0ad207c7327a47afc3ffcb07acba21f2d57b043080902d1b24868c06af160c00b840fff07b3b5c7c1e8cd0f58ba749e4436d01b90974415cb07ff959107a343ffc0b843f4a19948fff04b51608519c4564e1fa50fff2c0ca1d281d9c07bc07c903efd0b854d421ffe554345b9160510b841efa1ffe5811425f0ed287ff960390b843dee1ffe05c203a603e580ef4d7f92bfd03d9d14bc57fb07ab35ff01fa6d7b06885a2a4c817ed1fc1e8d065aae87535c817f4b1c93c90686ae8708fe07ff95fc10e88076007b783e591f355f3e19948fff2bf395f590ce40ce607e7a25ec171cedba19948fff033801d441db607c22be78fd2866523ffcafac8672067303f3d171c4ac2256bb1a5c6e9d5f490e940ece03de57b885c5554386e3347b522cd5f25171c57c32be31550d1f255f021de60eee22ea55438247224ecac9a39ce0e8c0ec603e8d7bb87e557b887b9159307c541606b22c3c3e851d4c5d171c3bba17141dea1ffe07682b258fbf82b212a95cd642dcaaa1c171aa84c1712a87c299eb9a42f1d0b8c57ab42fa5543aba7564c87ff95e5d0b0257992bd22fc90769c3ffcaf42bf241da50fff28518fc901f9e0fd203df03e5c1f7f40361ffe3f240e990fff2bc6a39d81d14074a03a621d381d1cd6451d4f07d1ae9f0fff2bc223ab80ec20ece076923b581d8ed6451dbf0bc7466523ffca146573b6bbca17d00ce00ce207e9359147edc10051ffe575b2b7195dc108280ed343b6159143b843ffcaed88f9743e7574fabb2d743a4f221b680dc84b2246d725811e54c33291ffe0ce607e7a1fb11a2605c6029c012f8142d42be178e8cca47ff93cd8ae948be6033901db01f9e87ec42e312c92b24c3e990b8d4c5e1ffe0fbf6b2607e68200a12391ffe5743420a01270ac9c3b4e1ffe573d07cb83efc1fa685c4aa8705c2298bd35087ff83ead0f8c0fae07d501d900fb15b420d0c4f2e223d0f884ae50d72d03ec56d785e3b5ca90be9593aac9e05c2a6810fff07e901ef81f2e500d445502858abe0d71bae3d4a30a3f54f3622e9b2b46b87c3ffc9e6c0562205fa3769a6b806da07ab2391c44c043f820920f46820023ffc9e6c182b4369234580d4206ae035a14025adfc8a6a07b3a11c8193e44d05636a55b87ff95bc10db406f807239279087f00f6744e73049008e40c9f04cf116bc7a343ffc0dc80dda0ae583d1996448dae436e236bc1b74072421fc1602874fd66e87ff81da00f940fbf43f103f280fccd6d761e9564c862f831c90c48889a7e480fae07bb03ea81d1c04be2b674590ab67534085c78ef385b915b250f74cf2e05c307c4ab462141014140a0b0283028381566055a02aa02abcad7256ba21e903dd80fad5ae287a41f1a87a43b1ead628d13025f10f4878ac07a05b128798820033cd8097c43d2078903a380f40879847d9335c98b2a05bc120935a6587d68536053512a991ea687b16200a60ad08e40424885b182b43692fcdc86de0d162aa62229c1a9e06b4036d0f2707e1c4ac40f635671076381f181eec0f1203eb03a38acea88fe2b3e812f8170c50e7453391655ef053cd8097005bc120922e18a1ce86860533cab9a79b05838a1ce86869ae508aa87a50b8607c550e78200a12391ffe04120413024e81d0c0e9a43a903a98acb4d66167973ebc82e10e8f825f0f1ccacb8cf2eacb30754429c3eceab2c15408747d3cb8aa121d520e8c0ec607b981f280fa2530d9e9907c642e1531782e1554385c7554382e353508779a2e3a9a855784aa868ef744bdd54882e35543a59124104b0141b6a5f443329ac02d613433903398ac340fae43f835521ac3651a46b16213e04864563142af5111ab0e83da9437a07dc45bb174f83d2242591b348d9b4367234580d180d1b0357035f81b0c06c4034e01b041a7d57de09f00a9ba2230d13a15f058127970db35a9d68d131280a16eaaa2558351f945350679701f991a26c39a9e6c55f342c093cb86d9aca242afd23e291a263e7f0775a16e983dc3ffc1f9e0fd203df03efca01a8581abe154eb63f78344e7fec19689e5c55e12af8d5f0a9a83550c3ec422aaaf5c3ffc1f9e0fd207df9543c7d5d57a10fc40fcaa6a14f3623f794315aa9088fe059582c4eaeec3ffc0f7c87c007c3d36e84df83ffcabaa55d3453383bdc0ef48efaa18b07e207e545d0aae79550c0fb045c5a00f0bc7466523ffc9e6c05f20310018840c440c4607e7a3eb91dee8fdf48c68871c0b4c5561079ba31388b380fe243d6355c48d30557846e3236bcab020c5f02002246d9e6c0fe347ff01ff81ff60ffa03fe03fdc1fec07fa07f983fc80ff00fef07f701fd81fd60fea03fa03f9cab228886044381031584e08ce0497211b809088a97021209f782002af190b208fde45cf015b01fcc0bbf655981fc8175607dc43f722dd893cc08322cf7043e15e321641173c056c05dfa2c3d0bb40afa2b2b045c445bb2bdd087c0b3a15e322e7a55e436b91b6cbd7d0a9ba4a8d1b5e0db705dfa11b0087c0e33071902ebc0b208b4e02b605ac8247355752dda892f2a6f0401523a237191b8e8daf06d90375c0e2c0dfa1d33a15780ac0174a027b220ad111c39fd248b0401424721b901bb492068c383bde0802a1c2234c464a936607dc85e3a33291ffe550f431e031f818fe0640067181d441d4c0edb076f01e480f840f9f03f503f49aa208a0e068593cd8aa34896a056501588158e097b1d10a3be90db40db3037c01c401c74072e1f43b193014ce4ab91cfc8fbba79b1544d0a704962077d212e0169527161fb6cf3a230e0efa825f47ef87ff9542114e60e86075f153f07bdc14e2a4d43ffcaa04875203b703e18a9f81fa21ffe54fa474f03b5c1efe0fce5ce2927c29b8c3ffca9be8d0a034301568a9e08742074383afca6dc1efaa9d08a162a75153ad0a71411a0ea946920ee084bea7fd0fff074d03b4c1fa6853829b8a1b681bb40a16a9130fff050b152bd14140a0b2a6703a681da607be03cd23d19a6e286da037203768817e3f37573b0401424722c58a9848877021e024e81cfc8e7b422d316a8097d528ea97004be22d3a3ad91d66c5aa78c90cca471f81cc887ec43da091c8cca453b814f014f60ebf03cf21e59097ccb7e0802848e47ff9526510ee043c049d03a69a93a85620563011691b8c8dca46d7836dc0e6007207e43045a437221b6a9c2c196a903c3ffca6d65410076903b4c1e3607be07cb14dc50db406e406ed01cc8a87454885cd6102fe59dc3ffc1fa68fff2a4101de992a7406e14ce40bf2a3d140990c200fff2a3a151547b3d3cd8231a8d46468d8364c4817409a1ffe543b07db22dd8a04ccf3603088309c481686c846c92364d0d948d96468b01a301a360d1e0348034ec1ae606c0036801b481aee0d8a06a30361c1a3e500942d3544a85e3b40a9a5188dae436e22b8c1b5e0dba06f7038780e4949ea08008472064f94768121685b2432f216c5a1da882f042502bcd165e0ade02cb38c6a8f0cb2287ff93cd814b60562029c014d814d40a6f07e9a3d591ece877a6a0a21840481686c846c92364d1a2c068c068d835b81abc06d606a30355c231a51da454b02dd80cb80ab647db3456014fc51e107a33478c3cd43ffc9e6c4b1425828fb68200a1239a6ea88ba02300118408c408c6049b83abc0ec4081b024c02c58097c53ea03b82344c0a700bc75cdca5ad80db40e3f0399043d90bc48c370ad92162116249698072d22739139e8daf060f83019e32c1968a7bc8ac6080421cc10e648daf036d01b801b8c045c65568893845514f4114b60531053381d711d56ca204aa3a37491b6406e107030a9f0449d4f04a736d390679b026fc14de05360755a1d7178168b760765a2bdc437a90df61d70400448db3cd80c2c06111205a1b211b248d93468b01a301a360d3b06b701aa01abc0d6a036b035181aae53904537814d814d40eab43ae23aed231a0a962885a2ad90cb80a7f28ac024b9a3b088de050f2e79a79b0b8207432537c0755a463416563c64075b24259a71e502ca70b4f36029b029a80eb88ebb5e0aa2a5873408b76065b2e1c85e3a1be00e200e4721fc01621162489ce4571c3f9848b21ba11ba68daf036d01cc01c7efc86a6dc49ee24ac22b1a862436ce9b244179955d42de0ebc0f0a07b9535087ff839bc0e84074c458b127b8738b16ba0e200e47a68d040142a30223866c8c36e0db8cadc92bd0dda46eda1b681b6e0e470c22b0fe1642436cc0dec06f80723c938a70d049ea9a023ea9a3d6871e471fa36bc0db40dae039101c4087f050b9458921584897c8ae659f5048e46653431514ee0a7b049903dd9137e533003cf21420a6320eeb44bd829bc9460e5da09f0530c0775a25ec162c04014775a29bc142c3976436d01b880dc80dfb022e222dda02a091a441d14a14449c12f9f43418428e7c26fca40c84f8a619040145e3a3ffc15a6056a07b981f281f2e84be884351a44689d0a4824723329a41408aa290994be8a5fa8a77029e012f891c40f8a458b148bc0d0d4be61a164aba2917d2f987bfc9e7a92a14bd8a419169e0802848e4665229dc0a780a7a053d824c80cdc04be050b1238872ec8f8a436d0299c0dc406e406fd81ca0116e845c4225010f8a54c85a2022894a140f2c8893462701058083c083b041d14acc1ebc8a93296303d3d2b1e8a3346d901c091bde0e1f06d781c8a1ffd3cd814fc521a455b22dd81adc8d6f47bba34580d184ab346bf01b200d7406c105cf02c4c48163e852cfb4f36293a14a311e9e861021fc289810e448b7606d783ddd1c3c0af72a270401448db3cd873d40451294281e591126841e2944a2a9815260a9707af224b9a4e80f4f446514a310c20109651302b1fd16ec0b9e25598f778589340a92082387aa4d6527707af349d07a7c2f1d48e88dae436e236bc1b740dee070f01c909a8643f802fb22739183e162214fc0ab667a0c9398200acbd07dc008936815220ec107443f865d18a338200a28e8a4c00f4f597a0563d11268db2041d837ac1bde5bc6a434d05e45bb0184048168f7768f081b2148e80d1603cb235ba4a8412391994cf3604b502aa8155c055808c6a25b80d42ae81068b03668a4845208453b814f091c43e2a9e6c240b25689169d1eee8a161cbb22bdc175e06da03720389c1c5e08b742c5011281676862c09e8cf49a79b0296c0ac40ac6029c014d814d445a747bf83e291e9e8f5e434302a4ca4368aae04b70ba0448164ad1a42f5218279b1442e1f642dd88b4c8f77436d038fd0dec1239199485cc05cd012f8a3acd1ee177f0ac71cbbd1e787c301f924f3d46911a27411aa3fa8f7303e5111609e8690ad46eba36bc1c3d1176a3cd47de1bb486da06d98391c87f1048e091c8cca64f3a1730173451ec1d0591739a3ac871e54ccc3f8828407a28247233290b980b9a95790aca7443079e4284012fa8ecc60f521f742e6178e8dae436e236bc1b740e1e03923993854b510ba51845a68523ab8d8523428589578871e471fa36bc0db40daea173091b679b144f916e451a4430b0902d0c22065c0364236491b2686ca468b01a301a360d1e069d835b80d500d6a06a301ac8231a51a628d7211c011bc168e049731405154c0a7f2da104006280a2a98148e8a4a572f826bd0848121215260a16a3430fdb07d301fb2862c100112368bc7466523ffc9e6c240b461382dd80cb806c846c92364d0d948d96468b01a301a360d1e034801a440d4c0d6e0360035781ad40d8f036b035181aae06b2068f82ad90a7c5158050b8291921c489a7046d8241811bc04810206224b90a82094602520f2b1098c0c5f020e21a010ad80bae459702ccc9e7405914623812f8a2b68c46079ba3eb90f5889920589227a92184387ea248514f67a1c5a7848db3cd814fe0a7e062f824b909d00680425709f6848db3cd811b608de0497224f879588a7f062f811281ea68680429b02eac9ea0855e28021008825f0246d9e6c50fa5205a309c0d908d9346cb234581a360690069d835b80da006d206a30347c231a5119446f024b9152c0ab6688582a1a876c2f1d1994cf3602fa031f818fe0640032083eed0fb085bc8d97040044872242d105e040c421214431154d1406178e8cca43108311874341e922cae891b679b0902d0d908d9246c9a34580d180d1b069d835b80da40d6a06a302ad914fe2411125d0fdb07d301fb01f6485c28b4f240b46c921b290d180d1e06b501ac8142f43ae19140c9b0cbd0472064f90e2a28005a3920d43ec9097c504721b8218402c5e8a160364236491b268d96468b01a301a360690069d835781a8c0d1f28684f5ca79b0463422f9431e4d58cf3608c6845f09cdc07ae429b1431c975c3dba9e6c0a5e9e4304be8b8b36b51cb2a1b680e200e4721fc4457a79b0141014140506278607a68200b42c85e3c1005178e905e436d036cc0df007100723c40c8200a30dc20c686da06d981be00e21192a0ba03e84178d04be0b334ffc829c50848200a2f1d1ffe082a04c30261c0e78075803c303c680f1c879007938207c17c650834308142350cb40d13029c02e1a84243ca99e5c0f1242e1141250ac20562082f2438c4e5c12fa81954140a0a80f2a679703c49a0ac88fe058b012f8142c105e6824b16410db40ac6053502dd81b9e0e3a0396090880f14cc8b045ba33297e4288a605d782bdc0e3c88f702dc236bc0cb08e26038b01a054cac42591b348d9e468b034781aac0d7224a833c18771a29be824c344c0a7004be050b4fa485b91412c1e54cf2e02e10f1282e30fc90789412f8876c599c87b53cda6bec12f8142c3ece9ff9040142472118008c23eba1d573ef2072dafc051b640e06792d04014247340b9142c046002308fc08755c285a7fe422e80e7004be029c0285a7aec1b68765643da08b888b750cd2ed0a2fe53cda597c1ba11ba68daf036d01cc00e1503320ddcadea46dd0399dcd641171116ed015048d212318c2a5f8e0dd086ea46d7836dc1b5c0722038890fe22fe43ffc9e6c0fab65c5d007a79b046367a9c3ffc1f56cf2e1fa7048e4398a399d1b640dba06f181bba277cba0a7a8537e89f488566078793fcd14140a0b079f2d8987974ba981f1685a473170b1627f68f159e3bc16049fa24fe903c033f78200a2f1d9ec8898604c3813101314040e040f82f7c17c64fd2447f13f39899a86da06e58381c1c34070e071b015d09ee016029e683b8e9e6c0e762799873e8200a2f1d899a86da06e581be01c0e0e1a038c038d81c8e072e250c22618130e04c404c50103817be078042ba13edd9ee02d3a899a86da037c038d81c740e47039701005178e8cca650c22618130e09ca4308116410b744f180f1505ba9ec5040145e3b3d7c9ee88ad302b502b5c1d14076107cd93e408b20cf7967c92e5950db40e36071d4f1b83e32e762266c1840899a86da0388038d81c74072e0587019910f8c962f43642364d1b2c8d16068d81a401a760d46068f832481ea4cf7819bc0eeea79b13c6c22f8118d9cdd040145e3af1dd130e43b61994bf202224a229c156e055026462339d0c8c30cc428d4f0e827417d6a79b013e274c53cd87836f1520e5d28621e1607b81b2eba6783d333cd8137f3c320800881327970e8e8200220589e5c3b1e9e6c0b761e0d890fa28e93cfc9e98ec4e48b2572e0acc07c667970fa683512351d0d180d1e06af01ab087e410059e782f1e481691451add040145e3b256115a6056a2bb14f36050702d28097126aa1e2d27fe9e5d37ea9e62cde2137f3a5a9e5d3bd2178e85f405f5461c82c0cdeb95cb3285d0db40dfa437c036c809c88dc70709822c913fc2b2e1a16b8220800891b6511a243911bc047061850cca42dd03e3d618e4f1205e322d5d0e3c86462bf90cca42e881748942c339e091c84a611b50fff277a2296c0ac40ac6029c014d8883e8edf075383f681fae0fd343d7222a89df64ef59d91118d46a32346c1b26162f21e922dca2dfc3ffc9d300edf075383f681fae0fd366be812f89d888a0b055982abc1e76c59521f081eb99d960efb65d2a18408248a459036d037680de4070a276b215407e6efdf2091c8acb42a30127908a44e0644592222c13ce45d84b0209cfa76422dc8995716ee87a4962f46cb2b9cdce953afc8b2a4ba54308128c209253a8c87a486100b17a1b211b268d96468b0346c0d200d3b06a30347c231a117c273701eb99d4a4bc207b7229789446890e586281f790b793a822010c1250e650b7222ddb165487b24c8b045ba8f2008a405e245e32176266e53a59963924ce1ffe08aa2499a1b680dc80dda0379037d81bfe070a03990e6b09bf60fce03f401d301da44e3603bd23ffc9ca08ab72736a2dc887a4962f43642364d1b2c8d16068d81a401a760d46068f8463422f817ff454503d590a60c35a091c8fff160293948093c84520459339790c2043d265c8a16e814160fb665b1079a8665313a00cc88cc746798339d19540654034081a085c94cb9a13a7048e42542c2a824723ffc15968a9b054f83d9d093c8a5e049f1391116e42c052fd943d24b17a1b211b268d96468b0346c0d200d3b06a30347c216e918d08be2e61824723ffc9c240acb454902a6c153e0f67424f224f89c348b7202e090f491f6c962f46c92364d0d180d1b06978352c0d500d6a06c501b581a8c4e05216f040142472af70925a091a42462a949094caf760802848e45c58af701234848c44a70127908a408ea0459220e960741768c034342c11cc065202eb01a0116cc85780b470b9990ab0292a170ce5961ffe097e073b83abc1e140f0e078b83c6d1e3c079203ca2344db5cc10055bac88ee300b0fff032d01a1818564dd344bf039dc1d5e0784078503c381e2c0f17078da3c780f220792025f129c01dc48a6705bb828588b2ae4721ffe49ff26dc218f018f40c7b066b01d400ea40eda03b703c981f0c07d003f203f580fd0cdbc03be225ec9b528a0e05a5cc19853382ddc7bdc04be8b210fff26d3a30e81d3c0ed7078f83dfc1f3607e103f503f399b564d731ded097b045510f4916e5237a091c8fff26b9935d89af24d7c66cf212709ae43b4e091c8cca47ff936490b980b9a074b83c680f940fbf44bd82859d9d43ffc9ae4074c074d01e380f7c0f9726be90f4912f40b7205b983ed9142c0a6f14fe8d2f08f6886e846d78375e5914283a507c3ffc0ef48ef39ae50fff03de135c87bdc3ffc1d9c4d721da508aa939b4c27425f012391994cd3a4539829dc0a780a7b03a103a1c1d7e078607b981f001f0e049a0775a2e1c9ab8850402d249289f9222dcc1eee8bc7669e22b180b48490e45050282c0f3c87965974135051b5c86d8436e236bc1b640dba06f701bf01bfc0724195ea1328587027aa0802ac784415a37492184cade14de490861d50bc76654a141014140a0b0507015500aac0aaf2694134650be80bea075303b781df4bf2445b9461c85e3a332917cc0be7031001884188c0e9f03b602f6c0be00ef75f9222dc814dece7a08028bc746653336115a60ad703a303b1817bc0be2077730f491e7e8f2f45b9029bc9004b3702617930b499c24d0242e8984682472332918d405e042ec02ec819ce8a8e0565a2a6c0f60cce2024f2375d1b5e06e806f7038cc1c94091a45aba1870118e08d603210273d1ea4898b0517235991a2c06b49871088e8a1307304733a36bc1b7406e89861048e4665217440ba4530a97484cd026689334891bc0e72999f0438999f0e76999f4c991d57040145e3b3305130e073c05ef82f8c1dc6c590453782dcc2c52ae4d661e878a8200a1239178eccaa443b810f010f40e73473f239ed14de08b246e32371d0dc88daf06d901b680dfc072206fd01be1a475322ce16d1655d89d32781df40e73077b83b8c1d560eee02d2022a8142c459597914c98264221db01dbc0b870537ca0e8200a123910ee043c074f83a98170e3f2445b983a4978e60a16045b233291b8c8dca46d7836dc0e60072087ef4c471f39131fd0ec207b898ef4c7c4785816924efd31dd1d5c2ce9261f3f24a2c8c5c28200a2f1d98a08beb03e70207808200bde05f11283c87a48b722401229bc18d40a162616930bc2b66105e436d0374c0de806f6037c0392c5c9ac7f24246218700ddc847804e7a36e8137c84ce47338cdc031c490be0b483f2445b901005178e8a6f24942261c0f2043b6178e85f405f501d441db607c202d202e1c92c11fbe16e524a21be486da06db837680dd51fca0918c7f2446d837690db42e4d44cf0326c52541bba3f94384998561c2a0e3c8e3f46d781b681bae0dd38fe50e8e0777a3eb80ec80f1203e301f601eec0e8f04bd828588b2a0a6f2607caa3a5fb032e90da48da74bbf234581a36043291bb08aa03344c0e85b9269282003300512fe079103c4230ac980888fe053382dddf06c3b894d248b7270f34beb461592fcd17ae0c7a063d818f81db40bcb02f410eed16e40b772494077ca5f4b2fb00eeca69265d302dc895403cba16eee60a1f5e0f8b25e44be386ed037d81bfe070a0ab03bdba5eb01e8197b686101205a36490d180d5e975d26930777a299c76268b727c150bc744d982a6c48708a8a0bffa1b680df00e0b2092328d109c8860a0517bc9b8615927347e488b72249409b31221c18402c5e8d92434603578976a4bae03d322a6c82488acb436d02a28bffc38490e148daf036d036b80e4406f88b350bc750e105809139e89ce46d78265c09b8f1963052414661a28b727e4929990e0505c293d50e5a472f236bc1b6e072206f90b21129941409140c84b444f101368139e88fb46f7236bc373416041a172e2e1bb4070a03991254e066422a887a48b7296f707304399239991cce8daf036d036dc1b7406e806f7036cc1c8e06ee969b05a41704014e09690856405650e6b10e60873247332399d1b5e06da06db836e80dd00dee06d98391c0ddc4b4d16fa03ffc0ef4918d96b7040142472222c111c082b424f223ce069c3ffc54b690991299324cc7e2e417a164203d191ece879a47ab22a4c14fd24e61ffe4ace03bd229780a6128b61ffe4b3f259b83ed90b74077a4200a1239142cbbd69678c0bf65170dda850b0b7a857e2ac05087dcb2287ff83ead1f6c85a42498025e887a485ba0ef54b2d656d4b05a58d12ca993dd169e1ffe0fb6658a12b68142c469772ed0b4a025c49808200a1239116e845c445301144ac8c1b681bb502fe1b5c86dc46d7836e81c3c072496150fff029c029bc14d4053607e9a1de91ece8f5645bb3b9d85e3b0fe00b108b1242be2c1f857b92be0142c4afa46d721b711b5e0dba070f01c9087f0162295eeb9770dc9056195dd0401445ba1171114c04510acaa20ad1b5e041e2a1904014247316990db406e406ed022dd08b888a60228812792b2a888a06d7820ad1c3c06dc42c4236e80e490fe20ac40ac71cf6c0bf82462246911a60468230a8919e2ec4463516ec182d0d430401424723ffc92a6399d0246224691eac852e153f0f67864fa41a9cc80cc786d72a58c0918891a62f12159230ac2efd15942efa955ee81608008b76223d0f8845916916595450baf057b82efd73702c3e158ee8222c3b0fe2178e871007238611587f004ca0a8c8588856320cb839921b6a4f2517522c8411c4896a103208008fff02c0929bd12fc097f02600130409840f0e078b83c6d1e3c05a405e3ab8001dfeca7007712299c36209b270d3781580158c0d120804329681e0c87304398a1cc91ccc89b306d7836c80db40db7251a237b80df80e4e06ff036cc82488df7195c8304e2e4429bcc12d29950b484a4c563ba9b4914be062c062f83d7d42523cfa1ffe3f2403a603b4887a48b4b24a01143c2a7c10c424e5c9c69f4d1294820100f06452f8e1d914de391c1dc53e9a0804129341dc48a6772390a6b2fb1244108010bc746d98374c0df00e0b072385569947ac59a4477026dc0c14114d493c848a85e3a36cc0df00e470aad316690bec89b72081042409b10bc7437c104912080b9360db406e42b9706da61950a161299242648b342c841e9d0cc74332232ac0ca8e6f6141d224a1b2c869017393c548200a123908c0091a1d572e896452017d9195724d2142caf4e0a1427be091c87304733a36bc1b74071e037714cb85a5c8928200a123919948460023081d91123496fe4a98afc910dd08b7306d783b2d0e610fd61ffe0b92074983a581d9e078c07bd01f201f260fbe43f003f181f8e49e324f407d4836d0e885cb2c2b280ac40ac71cbbba21825f43d48239172e82e1012fa2d3c100110944a161b6716660b0249d10779225ee4ed42e1e494436b90db88daf06dd301184551275491a88d1322c948bf85b902e3c87a48c2b1f9708aa025f1273493983f2e18571fc21a270dba0d908d96468b01a401a3f146688c4e756178e8cca463f031fc19c64989079d325a41a16499624d6245950d148d1f6287a34580d20069806cd0365848160fdb64cc2142092ae3d2e93500fdb64bf0902e4c04344c4a98872e472f21b681b6e0e3f1d1081c44178c8b9e2449126012cfc87d8430845aba4ba922483ec42dc8170c0fdb45339262d481686c846cb234580d202c8088dd3e2108b2c541a4490342c0fb0c97e24c02902c1fb685c60509c97597f48459627ac1b211b268d96468b0346c0d20069806a30347e4b5410051a260cc6461b839691cbc8daf06db836b81be407118c95116572d70d5a46ada34580d18068a069904595ce4c344c8bc0331a92641f62489410061b5c86dc46d7836e81bdc0724928739c4899d0c4e0221018e973bc22ba091c897204bb049e853f117d87ff82739139ec59a04cf0b2101ece8f56454982ad914fc0c5f20fd0bc7560f089844e7c1a851a8c8d16068d836681b26240b73ab4515156d040164998a96d20f0fa3a182c2dbe0a10f0d60c7807ea91250fff07e701fa2449524ad582e426658482c1717222e97a49021d080e9c47f7461583a9d883e0d1391b9048e46653237d14e60a77029e029ec1e140f7a07bf81f001f0c049a247103e290d0c0c2b053792410162c36cd45b983ddd2c12870a560d21b6808d4b0a60ac83f2445b983ddd91c20b2b05d78cad4177e879e45cf042591b348d1606ab035f8162648ea46d7236bc1b8c045c445ba10f808942bc667832c7846e9a1b680dc8045c523a010f8578c1e5a1a26fa1a0e3cb2811c7f48a122c8c8d4834545c498120d97472d886da03991232458f00b1691a50a6f050b26928200ac0906cba396c436d01cc8918848bd4bcc21ba11bac8daf06dd01c8a46041768176648b9245d091a872fafe887e5a42ce452c12391bb40e3f8fe32cec1ba7048e45e3a234808d4049e46eba37690ddc8daf036d036e80e180e33072d01c601cce39b245a70b95917f615d218571642178e8c8f16160b5b85e3a332918740f1e03f003f5817b605f0066d833789090865a0689829c89095221e8b8c962f43642364d1b2c8d16068d81a400d300d46068fc8499a5e0e5c644242859280c1239178c85d2242d121a51b5e0dd7072b0e5b1093c86da070701c2890e82501455d124582473176111d604b004af832cc52f00a16045922b2d111615220802848e4374039680918891a423502d5810568cc64477023a81966849e63f98e578247236b90db08db346d7836c80db406e8072d0395c1bb4048c448d2127916ac08eb4a6345e98f6910c4897f07ec4615920346cbe8b7303ee2123918d40a6f14fe91ed10dd08dd246e9a1ba91b5e0db2036d036dc1bae0e0f06ef8379c0e34072a0385038fc1be40726030e1208d0ba4049e423b02ec80bc4855e248b482142b23f12824721781142c0bb204e7a2739093c88d2240982b2d0954959550cd013682a9410050a8c0a8a12b20133908402d7a0ba0480345d782efd0e3c8e3f46d781b681bae0a6f72d947f80fb90566074503c381ee607ca03e703e3d1f4c8c2b05b9c59085b9bf24848da24ac1d3607505f030db20dd929f6091d151a0bc10b7786e10bc74665218f018fc0c7f0320019040ea20edb03c901f081f3e0fc703f5017b88f6207d863e011f58142c47b307eda30ac87a48b73665f04014563015901a260fdb461590f4916ee0b73077d23eed0918ab5a5a5e01ba1176408b7422e236bc1c6e159542150b6f850b118308f660fdb461590f4916ee0b73077d23eed52b88ac614feac788689814e1886412398c380efa6365a236c8e2e4794470f21c411b5e06da03730375c1c6e06e4071f91e748d4c849e42b2172c8200a1239125e474a44290fb191166856404a90bc6a3b491e35142c1063524181b681c6d1882091cc78544af812c40bc4872046db83728ac341005091c849e46eba1bb11bb48daf06d901b680dc00dc6038f037381b6605e245e331db51034085704290fb19161e88b3428546ca8200a11f1105685b42a27048e4685015780ac00ac602b20344c1fb68a6723a8236bc1b8c0e33045ba11717d8c095f23a9012790dd88db206e701c723a541239094d18821b5c06e60382038dc8e8a47491cfc847c8200a215814ac39f911f50400448da123912ac095f0258822dd1b8e86e446d901b681c0c06f82393a108811e608f207dda1ed916ec174f4fcc01b491a2c068a035081031231a092e4232090b8200a20ad137e4718561403eed11f68b761e4d829591e9689c60505089800a343d6e8ce010060802848e430811be90ac00ac602b211c25125e095f2353022dd8cf846b2786f4706470f317fc388410058cf846b20415a36b98c2a16ed06d7837981bdc0702235989cf8200a12398dc6892f23720162110ae46ed46d7837180e3c0bc644a946e583730565408f885b402f121c811b6e0dca050b045ca2f40710a370a285a35341005091c8b1242c42215c8da68daf038f01789096205b4024f211f124f61bb20802848e46d70375c1056849e6331010788984285a364c2c9c449c12398d7e8dae46d7837181c66045c4a9ba2548094c2d6a0802c66c468501578158c0d1307eda299c8d3246ad0415a9474ac4c28d8267410050c200b12420f01081222c94740802845c420f020e816b69c031c670401470f2387d0e208daf06d901b680e3406e4045ba117179e8841e8c4b4696438821b69f89410058cea082b633e05eb51b8c8dc746d7836c80e080e37038d0295c0f6cc6204463811b01eb68afa05b783eed16ec04720fcc0ee751566242e0802861002c4210a8085808b7493789ce8445011711b8e8db2038d466e8589210804e7c15c80ba42d5e20c686da037c0382c0e200e36071d119108cc2a4838c412514091d04015cd70edc0116e845c632d215ca312c1005091c882b5e7a2214c113e045006d7814b009c8849e4b7e21b8013ce224e08028610058921621139c89cf421601080415c296c0ab8462446eba36bc1b8c08b7422e317f10c20053807eda1a18137e0a6a029b01ed91eb6c62c21f60ee751e968a0b0e168f3a8200a2dd81f768b6f42bf016181056883a16b7461e46d79187c248a85d24ad12483248b0dc6038f10598537917e10ac84602630602469741e848e46d7236cd1b5e06da06e303768116ec57908b9048e43742374d1b5e06da0372022dd08b8bec604af9595824621ba11ba68daf036d036b9f894100516248588420f3a0ea2fb028592fc517888bd2091a62f302469142c048e4bf1a920c1b94849e46db812c50564374d0db40a1620c70dd746d783718142c5f8e1b5c90ce73f9048e43972397d4a9486da06dd038fc1bac94c20802848e46d70375d66842e1d20dc3ffc1f568b7a1f6d0faa5cfc0123919948fff02e602e68177e3efe70e809b3228f301b8a39459587bb0d460a9f45059d89a15848b7ae5960f4cbe7b78c906da06e9c3dca2dc22ddc0b741f7a1f648b761f4f0d5246a9a34581a3606c80367054a05ed42a4c525441790db40db38b29056c16250ac608042584162ace6a408028bc746d981c401c8e43f802c422c4915c6057273290c4e053f126c973a89cf837c0391c308ac3f85ceb056453bd07101211441d85632e3d856335baa22aa3428158c056408042344c1a1e0d12039821cc91cce8daf036d036e80dd00dee070f036cc1c8e06ee22bc22d288aab1532094c921a199e0400448db159d1176045e045f022fc124e0494075701d840ed4080702030247c0924b7228ac8878c07c9a155a2af23c7c1f3608aa21e910f503eb5154d14140a0e22aa91558783007a0478924028b14b9c48200b153c5e3c1005178ec54b22a622b4c0ad443d2884339e842ab4542478581ee00f88b27d0775212e014ce450389af452f8a390a671f10911e88a06446e5645af06889dc090f468b1121518ec8c7743640848973aa2eaf4cabb89698218bfa4743211651cf4111748a4e39c41ddf0401448d212315bc8451f4c22b0fe0107cac5e1f64ac2b1ea7254f899b0d0b227aab820a9f41a600d780b0b62840b0a86b7235c91a2c0d1e03640367974fc1a291a3e8d160348036681b2ce75611a4b0d208008458626008af869983519cb5c35b9741b138a152c2ada58b010020800891b4fcc0243d121c8470046f0103108c81eb2125d2fe92278234580d302e0872d706a188df04b4093d06ce46cfa346c0d200d3e069b44d9872d239791b5e0db70391037c9fa4435b90d708d72468b0346c1a3c068a069f01a68121cc4d5121f091b453b16cd820021161115e883328690cf272e70a67223d090b9cbb81c281c7e10f642f1212391994b972488ea341cc0cc1991198e864806471624820d30398a9f396b8200a36cc0df0071007238bba01056c3f81e3804e682002246d0d0c14fb223d0f068121e890e441b020cc08c8448d468b01a841aac06c8049722748095808ab4699234cd0d348d3643460346c1a3c069006ad81ad80da20da706b90367c197e8cbe5091273e0150e9fb024e1091b434c111b911568b47025602279581624ba123686a104972128488e88d33434d2346c1a3c0da706b9178f835021a401b5420d5197f0e47039710a482002246d094004640a1a08ab96f0396b82002246d0d300d3b022c222bd121e890e4250020cc109604ac218d0d9a46cfa34580d200d367393040145e3a2b4c0ad40b0f0f8d05081e7f0b1262018588845510f48884c8eae078581e301e3e0f2622252ec4878acfb42137f1122114ef1d60800bc560795228580d0c105e436d01be02c528a6f0535014d81dc68f0743c12832d773a8ab302aa0f06988028424042390fc8885a0cbf4d8d8cbe8369236a91a2c0690035a01a8087e6a56e08028bc761eea2b4c0ad407c6450b15d88537814e077dc1005091c8cca539b29ca90bb40bb30673a1750093c8dd746d781b801b8c045c445ba91d1d0942c490b10c407421003019cca4100587fe09cb4216082b8200b0fd05e3c1001083059ee178ec3f805892162113968ae6060f85f695c28bc785e3217890ba256d60af8b2860a20242e0d908d92468b01a3039020d6a52b70a0a44c105380537829a80a6c0fb24777a1ec51ea6bc1a4559bb9d8c3b215101324088e78430a1676273f201f90a740593ec36cd0db43972488ea1540c104285872ee417a1ffe058121b8218f018f40c7b031f019a819ac075003a903b680edc0f2607c301f400fc80fd605e5817a00fd084be050b10e8514b643b661cda299def7d0ec487648a6717410fda9349077c88042344c0e6087324733a3f691b5e06da06dd0299c0a6206e806d981bb80ef8b99d1eb5439614ef10e681fb4bb135ef702e1c3be414e0667e077c5f0bae8385050282c0a0c055a02aa015581e94879c61c58b0706c4c3f6a080086d246d3234580d180d4f035a035381ace2c6e07ad214d81324054421ba8402030b88a9b07b5a59d5148e884f135f07304399236bc0db40dee783d066886d924327d4b05387d77153009b10fff1f9203f3c1fa4074c074d03b481da6078e07bd81ef81f2e0fbe07df9032c142c0fff211983f4d0d0c424521aaa25ea15a43ffc865e853e215a23ffc11fc434b07ab216907432b0ae1ffe050e02a201e69787e8b2b0200226fc0b482fe7062709a2d18eec1b44553836691b368832056d034580d180d56035701b206b8a0d4e06ad8263d21ed0acd0abc42b5447f026fc787e8b2b07ff816905fce3a191345ab0ac14be0f5647b3b0a0d0db406e406fb037ec1bfe430d2188a13a913a689b30453826487fceb1ae1ffe42da07a32229df87c1005178e8dee46f7a37c91b5e0db206db836b81b7c072206dd838180dd442f644cb82658591205f64415a2bfc11dc045110b50400617010bb1084408ee02288cb8910b4883205750b078200210051056841604698cb890914884a047582c1d2b2a056c0843040144db820ad11a60a334527048a87ff90b05133c09b7026e10b14139ea18f45f70b0e056f609ea03cd231382c760c7760da22f69217c0d9a42c12c3c8200a2f1d132e099673ef0bc747ff8273909c885fe10c7a2648180e079a4627058ec4b2306d21ffe42b20ef542af45338f88422f8f0fe1ffe077a5e1fb09ec091c8fff04df816905fce3a1917f48b0ac1eaca68b452f83d9d84b28a9b02a703d1973d44283436d037681bec0dfb024f213a8127c42900af5079a8200231382c7641b4463ba20c815b40d9a42062b09c17b48d1604d5160786df8391c178e90314aad2265c11dc04517c31040047ff82d1860083e9b5f4682a9c14be053107b3a3d5984b28a9b07a32467d0c600d9a46cda34580d1806ae06bf01b201b5606c106cb8d714160e884a1b322cb890c4804180417275785e3a31a815968e124385238591b5e06da06db836b80e0807220725840c52ab4ac8444cb8b22411dc11360c390fff052d8f88484800a6f0ef50fff08be100890a6c0aaa0557025ac231a8f5646a32f0281a360d93789d4164029c03ffc137e420544b5025e8817e877a46eba37691bb68daf036d036dc1bdc0e471f8b8f0d44a649099152da3d9d1e8cac8420bd02a4c14bc0f5643cd229f8841a917c4345242f52cb88d16063718de8b46a35b90d708d16068d81a280d420d3e61ad04014247231a883a2be9a17888e6b0784a8dc646e3a1b9181a48daf06d901b681b5c0dea070781c580e440e5207158393c0df0072e1f8b8f0d457e29099152da94c983bc845104dd010b057c6063402a92259c2d041005178e8cca4415a26f942f804200266030780cc4c0d7489a833c859543ffc787c85a417f4845f00ef48b2b20bc8ddc0830e8a9220d681e6983640f4646858bf9c83688b0743120adec18be2b7e484b236691a2c0d8e036409cf05ed4d6f566e631de786a88a702a80ff3c0db4fdf20800848e47ff8313882a20f465e1aa229c0aa00a9f054d81b681ece86e406ed0389c1c5e0e3b0459212790b14043e049f0b0e90b820fb645dd0aff515d4084a02d0acb890c5804180639a342c2b528a7e28e30fff0565a38490e148daf036d01c880df03c351e4ca94c91e8cc15360b48bc785e3a3ffc1a1439ac439821cc91b5e06da06f70391c786a3c99529923d1982cc079a57d0a1328137417da189c163b6bbd0fff055f02afc0ac00ab720908f0f90b482fe908be05b640ef4b77007ff904ec1e8cc14f03cd231382c760d0b6bbd054620a5a1b681716afc60802848e46ed01bc832fa849e42ee022980968ae30571a823a813ce082b46d72bec836e41239786a88a7036d01b880dc80df60459212a0825c89e60cbea319d72541001112689d3020b0b92965c4862c042509b48583c1b681b6606f80723bf48a079af0951b8c8dc74372236bc1b6406da06d70375c1bd407160391039481cac0706071581be057e286610200a1239178e8cca46350bc447e2e25325e4cafd20183c05f644df2b0e0132e0c060228810b081e88cda0547818d01966849e45db85a0a06d048ea0788c34de12cbc44784a8bc74665237191b8e86e446d7836c80db407220383038ac1c9e06f80397042644a64866245190180819e623d781af054851eb8254c595431a818ac05a805a78b2a85db84b486e3237291b5e0db703980385873582b2e1ffe050405050282c0a0c0ab302ad01550155e0f4643cd3008a05e4123912ee0973093d048e45e3b028115760abf04bb825cc093c8dd74376237695f360daf06d901b681bdc06fc06ff036cc1c8e38745fa4217f0431e8c1706098453509e41402803684482042a15780ac03f3706350229c1164ae3006e32371d0dc8a45946d7836c80db406fe0391037e80df00e4b1f572e1d15870061c4279114da01b10174114e040145e3a3ffc1164ae3006e32371d0dc88dca522ca3f4d1b5e0db2036d036dc0df406fe0391036ec1bf406f8070b0fab91596854404f1045491eac914d026d017d910568bfb0210afa847e0a046a0ef5048e466523ffc156e0a9f02a80fdf10db406f807238e2407e908f56484c83f4d7d423f0503bd300e811648dc646e3a36bc1b640dd703980377c1cd4049e4673aaf3518a60baa067b22d4c2554100508a009fe0c01882b8247233291b5c8db346d781b681b8c06fc0709037680e6408b24229012790a8c0acb42a8013f819ce8c5309ed0fff029c029bc0a6c0fd343bd2fc887ab4f0f90b4808a7200b22b19cae41239178e8fff1ff2a15780ac03f3246d721b611b6686dc46d7836c80db40dba06e3037b80df80de306ff037680e64072404592e6b0111c0fd3424f2ff9d136609b607b3a17d917dc04ca161c027a913f622ac064d832f90da48d16035a0ae9d2eba0bab096909ff44f184e48200a12397f9e3fd01c982b8d45c60aa5a17cd820ad111c04da024f22a7c7fa686da037c0391de4cc37fc0e643fae5e4308fe7f7f048e46d721b611b668daf06d901b681b8c0e1206ff037681164888e024f22a7c7ee465f60802848e47ff8feb01fa6ae3517182be6c1056888e026d01279153e3fad436d037fc32fa8c67140d0dbf7eb1040147ff8cd647ef28a9f054d815401ecebf7c436d036fc0df017d507ab2d9c07f188dd74376236bc1b640dc606ff01c201164888b0415a13685c7484e455fca319813c6ae121236848e424f224f845580c9b065f21b491a2c06a106a781ad0574e90b75f870256c52541b901bb407325e433f6f436d01b901bfe070a0cbea22c915968c6704f305028200a1b781b7e06f807238fd217eb48dd743762376d1b5e0db206db837181c240dfe06fb822c91596888b196991529fac0fd3c45941005091c888b0447020ad093c84da04750afe571d437191b948daf06db81be80dfc0e167e8d09ce599409cf8200a1239178e8acb42a30127908a41152599401368136c082b42fb2222c17f6fa3e091c8db34b76a1b68125e5ffe1994983d46e32371d0dc88daf06d901b680dfc0dfa072781be070e88cef65730b161f823c179f50bf0591150cca824721cc11cce8daf06dd01c780ddc05e25d320bc686d981be01c8e2a5b5644a532824721b901bb4852e1536580e133c040146d981be05c7484e446038264c2ed826be22f8f06a1d2605a46d9b0b8f61910bc742fb21c891c8c8daf06d901c081c143ef5052ba2b2d1516589219948ab7054f2bff8665213700cac0618029621c111b5e0dee072d027290cc48c8e0519156985e3a381c1c160e471e4b3c9885e3a36b90db086dc46d7836c81b740dee0381038280e483ed102fb2137065ea273a7d222f1e1dc68a671e550401424721048104c0877021e01d517d7222da08028852116f0b861e55052c4295219800cc20ab704e52d8a428d42e183aa428599fbc29c848bc37190dc88dca46d781b681b6e0722039801cb80e4010992cd10bc75f53817d9136c09ff5ced21571a4543148099427ae785010081e1eaf9c5e6c41a291a3e8d16034801b481b2c90327d24f9d2091c87304733a54111b5e0dba06e301bb9e1d42d19345c265c3098273e08d4108610ac26fa2db2b006068fa9ca50d200c5b2c79254c1fb70a1678af0c4a24d9071e4390236bc1b6e0dca79f130ea470921c2968e4385a091ca7365e12a9ca9174e0dc642ed112785a30f86d3a7416917c0c1005091c8bc746652f095438e215506e32371d1b948daf06d9036dc1b5c0dbe06eb81be81c1e0e1b038b01c880e6c0dbb06ef837e80e0c0e2b0735038587c023e4102f0af8a8176605da02fb2339d093c8a8f04478f8b9091009130467886581596882b4c010552824722f1d19948bbb05d302e9c7c080ce7424f213a80aa2124548b505d191224048802fb211187c582b2e174e3c7a0955114f0ab185488247233290bc28bb302ed0339d093c888f1e3d3c93980721a291a2c06d2065fa17e0905c17900aec3635161515880bed3e0b475783c281e2c0f17078f01e440f240a1605c301e510d0ce4720cd0091b5efaa24ac0ea02f8142d20e8e8247233291776f0be0802848e4453011447846049e4415a2e9c78f404aa441f846a42f0cf78117ae066a076d03ebd7bdc0b861fb50686160e248d00da48daa4949234580d20068a035081a80231a090e5862bc1c85c30f3c81f1607d4076383dd81f540fae03ec03c480ec807c607d921a18142c3cd80200a1239178ea1c710e1085547af08bbb1ebe8f634105684161ecca36bc1b8c0702022e222dd2dfe17ad021f020ec107408a6045381e61093cbc5543d0231380dd896da1130036c81ea68deb029b01391139e914d04df2863d17f40bee051ba1471149e053e0545885a50c58147146392263d572e366e1bae0e1b071301c580b1405bc02472f641114c546a178eaea25e0e859e8200a332908a208b746e3236bc1c4c07161751216280b3c885702e88174819ce8d06248b048e46d7254dd1b5e0952234f0cca42f0a2ecc0bb40ce75eaa8f5ac78aa87a04b6d089801ea685367a4b0401424722f1d114e08b746e32371d1b5e0db206d70375c1c4c07160391039a81056849e42c509214127c05f645f723258200a1239103404161ea32229c116e8dc646e3a36bc1b640dd70aca8377c457e127a0800bc5543d025ca02db42260020623d4d108c0424029b0265819948b2b10e38870842aa05e144e7a4534175e0bb302ed0863d1f4e8ce745f702a2c18be163a511302a4842ee32fa19948c6a02de03e9d438e21c210aa8178517560bb302ed0339d0c940a8b1e84022dd1b8c8dc746d7836c80df4072206fd0393c1cd404ea19b2833d95870315e0802844a0228820ad2c748dae4a9ba5bb42c388a9206d7824f80f30ac38072701cd0af3c22dd08b8844604478100548b6123a79b8876603e4033381f9686861e1fa45f10d148d1f468b01a401b3406d0036903658197e85bc07d9a9058191485f82a2f3c1843e921a180b48e60a0b7805d00200a1239178e8cca5e248871c438421551e12a17851b8c8dc742ed02ecc1b5e0db20673a36f80dcc0dd703910377c1bce0e2b073501279151e088f0ab3a9aad792608d702360314c0bec882b426702bfc229a89ba0228829a914242ad90a8204e82e3d048e46d721b712a6e8daf06dd037181c240e5a039201171792204a815970a9b791509b3054d8a56829c2a5b82fb2137173b4265c0c9028de1b64396e22ce0c4f16550bc7484c8a96d4a648528026e0a840331412391994a1c710aa822dd48708dc646d78375c1c4c071602c508c5c19ce8a8f033d12b3824722e9c129c559e142c05385d0509ff4879bc6f82b20402164a822da08581622091c8dc6070901c78116c8acb45e32178912a42b90216307220bed08a7045ba37191b948daf06db838980e2c0730039001629a43c16884ada60ae0a70afbe0a705a8629f61e820d908d93468b0346c1a760d4625090cbf465f253a00c98121e17b50dae46d9a36bc0db40dc606ef038a80e3c0dda03993c14858b01691c8841239178c983473b708b7422e2227c8d3420ad2082371a1b6606f80723894c921323328139d0ba705d30127919ce8a9f08b504560922c1cc148040daf4783045c445ba11450be42dfc8584ae590db406f80723b890860d058082de0fba9862890e9e050e748d9fc2c580b4836cf6cbf2ba4197f05e1424721768093c888f045b2559d0b380b522bd10a16780506d246d52612d1a2c069004b581a280d408f36091c8fff1ded212f81576056204bb825cc12f40fcf07e901d301d340ed2076981e380f7c0f9607cb83efc093c877a42d201bb11bb48ddb51300ee741f568db2036d036dc1e8c8f6746ff037dc114e2c5504d98274c4ffc3ffc74703bcf43a303b181ee607ca07cba1f380fa205a447b7048e47ff8ee1c1f9e0fd203a603a681da40ed303c701ef81f7e05a407d5aeed917140a6f1a5e0e5d9116e86da0453037685740abf3093d0fff03bd289801e8c88a7045ba37190dc88daf036d01c000e080e56037c02868773a0f674535084a515363976560f0319c31c08b7a195f1973448da1b491b4e8daa468b0346c0d2006a1035801ad00d7006a008c682a5819360ab6453f824b911bc090b572f8a4785e3a332976da8be70310831180ce40ce603a703a7c1dac076c02d203eb90b843b6e077ba89800f4888a71d0d222dd0abc0dc6483eba679d93048e82472332975febb0f1da00ece50a780a7b03a103afc0f0c0f87024d0337c170e05a402d1029bc1eecb976595a81b680f3c8e2707178394c0b143b4e45d783ddd745060ae178e8c6a1d14060ac1eee8af7059da18d118360c1302c4227390e248dba1be7048e46652173017340768078d029bda3bc2e1c0802848e5d952118008c20ede1cffa29bc1ba690a14b7f21b680bbc05d172e7048e45e3aec6517d40a6f1a5e01171116e88a60228856551b5e06e81cffa24692fc684a62a6f105e436d036cc1ba63b121d1309089d884100574522f1e69ba332a0802848e4665221dc0878093a049d83a9811668b8706e3237291b5e0db7039801c81115c1005091cbae6421c021dc0878087b049d024ec0e700ea60739a22cd0b480dc646e5289801d1e8daf06db839f90b840716039801c81d6741239759a88ba049b812701cde0ede0755a16900ec8a26002e103ad9114e08b746e3237291b5e0db7071301c580e60072002c504021a43c332975808e7603a101d280ea223ed42d202b181d1c85c210aa8e9591fa412391994bab11d49a173017340ece0779a169044c00faa43d121708114e25d4177f048e45e3a33290a780a7b03af01e181f0e0eeb42d2089801eec879e42e10229c743488b74633037190dc88daf036d01bf80e4407101cbb227fd0bec89c705718b12820022f1d1994ba6345f5031fc0c800641076d83be90b48226003ec23d2d0b8408a7045ba37191b5e0dd70382038dc73f20fbb4c15a1b491b548d16034801a280d4206a008c688f3574ce855e0563063800f6c8c9f02390242d4ab688cb5735048e539b29ca90ba442c647da8ac61d2e0b3a40b480eef5d2aa0cb8665288c14196ba55475701709a6f488a139548980460c3a4c065fa32f9444e8512068b035b91e9c10010da48da646d3a36a91a2c068c068d81a400d1406a106a701b380d40118d063928f3517e604180627098e866523ffc0acc0e8b03b103c3c1ee40f9207cb23e681f3e05a4120b88554438e88ae130e54ea43c20c5f444d0ac60804256ad0918a4670e61048e4665237681c7e10ad42e602e685df4229cba6c1b491b4e8d16068d81b200d9c2fe018ed0b3a0449a1078587cd2f0bf1c10a8415c34580d144596159405621cfc0bbe9d02a158873da42b6178eb9eb5cfb22b1818640c365961097b0537848c96f5840182472178909625c26175eb0a272ee38fe5c7820ae736eb9a6080421cc10e648daf036d038781c8ee66a1baeb9c01bb539a673c90d465cef90bb866521e181e340f27551539c41cc7ab2bc0db407107339116b481710be44f902fbcfd8442bc2f1414051574281e0db40710061b8b0e863b231dd18b458fe0d908d9346cb234581a360690069d835181a3ec35a08b088af4220021f8b5dc2b180ac81008439821cc91b5e06da070f397585e3a3329191e06462c410710596515d61c7f2caf1cc7ae6980db4071073350cca43322331d0c8c56ba0ba00adf16af0cca434403438673c1b680e64100859930db3496da1b681bb40732166d90f683672346c1b4eb0f614dcb7fa178eab850200a2f1d1624858842b802b88599817da162485884571ac1d832b164286ed038fc0e642ea321ed0a161cc409a4c3bb4e5f81f168d0b1cc00e60867ee1f4a14ce0c2b58ef05ba13660f8e82c08332942aa21c7120ba22a85c3877682c0a417836d01c405dd061160db4ba262c18332a5cc044760e3c8e3f46d781b681bae0dd364fb0400448da22bd08b0887f022096b786ed30f296480138509c4840044872243d109e083608190fff04df829bc0a70393d1caa83ef9c984246d7246b94645c902e4c0b940b9605cb83a580ecc0ecf078b01e300f9004916d5d04005c9f8db3512fe0e77075783c5dc8d43a2c1f24e4de12368fff024b01e101ede365f1ef739305c91ae4a510d408ba075781d89ad8c3ffc1da40f1b07cb01de91fa6b04365d739235c8e0e4856c448a0b163b87d283bb03b89b66c100110ce391c1b1122b39c8cc100112fe1b100f2904005b1122b3c0bcc07d24583a832d1af4ab97131d040047ff8e2990acc0ace0567815a015a405ec074581d800ec40f0f07b783dc80f900f9207cb23e681f3e080a040781798161686bc46bd235ed0d7c8d1603460346c1a3c0d3a036201a581a9c06c1036301b381a7e06d406858e3110a080a0a050581418141c0ab3055783cf91e5c898e025f0e351158c0a6f029c01dd941961f4a6c46091b43e9232f9197eb8c544872e31819340c9b023a2247808883624163f0c4b51f736280eed15185369231380c580f2e484b019f80cf80f3e45af8283c1f1c8baf025f0556c5d448daf06e301c78116c843e058fa2e780bc28bbf4689817000fa487764533ac77820023ffc70de897e04bf839dc1d5e0784078503c381e2c0f17078da3c780f240a167111091b46d324a490d1804a1035b0a8785e3a2648229a09cf4272217d913660bfa5c6704be1c402296c158c053803ca21a1814dee1d670f88d0a03430cfdc3ca4e1c00f28a9de1c3b2299c2fb03b8a304a1b101dc5040145e3acd90678c20ae1a26cfde1ffe36cd07e783f481d340ed2076981e381ef607be07cb83ef81f7e3848431202b68161686bc46bd234580d180d7e03608342c6c54b35902820282814160ab3055783f4d1e8c879a5ba5814e06cd010d14453b771824723ffc6dbc0d0b1c1383f4d7036853804bb825cc12f4049e43bd2375d1bb48ddb46d781b681b6e0dee06d98391c2132253244e72b21066500f5647a3214c014142fe917f3b02599ac8df041616b6ff5bdba2c6c16340d16138e23668155e2f2b0c710fff029c0df446f6eb7fb03bd2e03c6e02afe7068b02c2d1b34ae62091c8cca47ff8282814160f4643cd2be6c114e2e30444701279153e0cf705c5895010db407320cbea1a20673c10016fcc0b0b45852bfb86dfe8adb058d82c686c6e0d16069d835cc0d800d9a0eb3831dd21928ab30557810a04874246d0d788d7a435f2bf9d1a2c068c068f02acc155e068a035081a700d8206c6069f82439121eb0301868012884674df350d788d1606bf36688585a2c295fdc36ff458b82c4d1a2c0d7f46cd0346c0c708d932c61068619ac82c2d6dfe8b17068b09c711b340aaf115606388200210051ffe374145050282c1566055a02aa02abc1e8c879a5ba58de5c1fa6b14b17ee0c0380ef48b0b4585229bc15b6040c4453810880af00fb642df0d2f053fa2ea411650cca429c0de311a1c06880673a1cc10e648daf036d037b97dec10011ffe376a468b01a280d9006cc05ed2dbfd1af4868c03608229c6ee20591458fa31ac15b636620206233dc0844366717d0a3d9d0db40a9b32fb043e5c610400456d810311716042215ee2fc88200a12391ffe06bc0585a2c295fdc0adb04538dd5c0ef48b8b161d0be6c57b82c05171a81279599e12321236b1eb57e8a49dc6c6e0d174864a1a3018160c0e06c781b59b33412391ffe056204bb825cc12f4049e43bd2c52c5f363f4e0800848e466523ffc5fd23701468b01af01b3406d0036902c2d16148adb0575010310844057807db2342c18ee8c764623831381896062c03cd2317c4df80cf707a323f4d613608a705bd8be850db40dda0713838bc0e640e6b02c50339d0b428688054701918176e370d467b2252c24f43ffc6df8893e171681de9604a8a5e029803d9d1eac8cae064910dd86858bf9c16168b0a456db662820023ffc0d780d9a0585a2c2915b6040c4579021380850057805ed23ed91b248d9345bd81a301a360d4b06a3042dd1a160c76467b833f80cfc095e48c68b8b43bd43ffc0a08050a050901e691e8c8c4e0b1d842f84da40c734585a2c291b348adb6d5f091b4495af81848dad97d17240b9302e502e58172e0e9603b303b3c0f180f7a07c981f801f8e04911b5b234280d0c0fcb429c02858097ccfde097cdaba1b5c8db346d781b680e3c0dda5d390d166cc50a161b1c03bc96cec368614ef0da8d14b605381b390da7c7e5ccfdc1f968a671b390da4008008b0b46bd21af96c6a868c068f0282c156606960360834fc163e9084121f0adb1b4421af11a2c06c81b3102f692a22d9de1614b6376cef117c43452347d1a2c069003690365817b4a155080d8d9e86a903f2e14ce0cbe432709b307d9c189015b412a857d70b1e8507012e1b2a410010c480ada032202c1d2576884a020c32e285958b138328ac4983402256d496c15d8487e5fc60800868a036430bf84df8334db114375d1bb486ee46d781b681b740e5a07238399d7f4410016c8a86bc46bda1af91a2c0d1b068f01a281a660d3f089fa1161121c887f28690b0b45852bfb85fa28adb093b81a296c6e10c9468b0302c1b34257318e70a6f2fb10aef15fd2fde835e235ed0d7c8d16068d834780d9006ce036a02f69245031da15b44ab62dde381a170e32264d250d13029c2fc687ff8b9f8689afc682002246d6bc488ba045d81178117c08bf039c03ab80ebc0761076703b581db6080702030247c092435e5447f0342c097c0a161afca282814160ab302aa01558155e075a47592242d0d3c868c06a70359c5b729d7a59971d9394f92189018ee8d9a4367234581a3606c806d38d7a01dbe8a67065f2326848180eca4ebd30088689814e0170cb5461d54897b0537b00798218ca9d664c0a166b632fe7063ba36691b368d16034601ab81afc0d5b036081b186ba2854c6b8b04004583ad6f510940b1342cc0cb89105c04180593240cc4c6e51c608008ada056d85935217c32e244d5021184fbc1001160eb5614ea51008439821cc91cce8daf036d036e80dd006ee64fb0401424722f1d097c357044138105008c00461049b012700ed80ede040d812606b1c917c57f4a28281416055a055783ad91d66b2cb03b82229c0a7008b746e321b911b5e06da039101be17ca43aad14de048a4374237491ba686ea46d7836c80db40db7037d01c880e6006e106fd01b901be4100817f781dc1116e845c44538224d1d6c84ea05050cd944e7a1d726a8e8d0a0343015685fd2117c1aa7a29bc6abe874603e501f380fa20fa645c7b3788417021299714cce86ab28f1a03f103f28667e1f9a51128b8f128082f1d66f08bea12a62d2f04a94a52f08b90efb477703b8c1dee0efa073983bcc0a70cfde69b68a5b0563029bc0a700a6a1a9d8d4f46a72b4780fcd0eee59758fa68739acbac3aa4d3c10b783518077da3db90fbc917c4433811c80d148d17468d21a391a3eafe9468b01a301a360d1e03480282c1a5606bc0360036281afe0d8706cb0ccb50b4c0ada02c10a5885ed4246d091c8cca59e389a2d1dc60ef7077d01dd10ef0913c050502acc0aa8182b477321b4958d40d16069701a841a9406b410aa8871c114e08b746e3236bc1bae0e26038b01628462e0ce742e881785175605da170696a39a712cf1c4d168ee3077b83be814140a0b077321dc9438e0bc64e16a1748e15c33291fb60f2a03f608554438e2b864e550bc746652d2d90be80bea063f031fc19c40ea61a6703f6d1a260b864a0933c7077d22e1c6978045c445ba229c08a208a607a5a565514140daf1345a1ba00a62091a446b0f5b86e321b911b5e06da06eb8374d6fa41005091c8bc75a4321048104c0877021e021e812760e9f0459237191b8e86e446d7836c80db406fe039101cc01bf40dd3037c01cb820102fe803aa2cf1c1ce68b87048d223580e8085311345a282814160e7e473dad2240bec89b60280a304c4e741328587027ae62e8332a091c8cca5a292173017340b9b078d01f280fc409331a362344c0fccb47719e38ef385c382efd0e3c8e3f4390236bc0db40db706d70374c1b945f9608028bc742f0a1c791c7c8e3f4390236bc1b6406da06db836b80e4406e1038d01be01b942474022e2224d1076083a020f04534139e987e0b5d040145e3a3329678034344569815a815ac07ce0777245f15fd28a0a055783cfd65d608a707d3222dd66608d1305c30371d176624220e15a36c819cea483038d30cc824722f1d683c8be7077ba45f1438e2fe9450502abc0f48b2eb045381fb1116e8d1305c3037194e548bc646d781768b6741001091cb3ca19fb03b8c438e21bd03bc2cfdc4e828efb45050282c0aa80ee651f621dc9114e0674054701744116e9839121c217851b8c8a9b05d5836bc0ee88dd70ba7a12791b4c893e03460af090d2c082e08890b865d07117c443381a291a2e8d1a43472347d5fd28d1603460346c1a3c069005050282c155e0d2b035e01b001b140d7f06c38365865d605a619eda2e1987b4cd5c0f4c8f3b50e388fb1437a0a8e02e881f79487085e15996a2a6c1756058207b7211c82d84344c2010b35742ab0a6765d704da02280b8e9139c8c13140d04e844cf0bc74665223f8170e339645f302f9c0c400621062302f6c0be02b710200a31a80fd8b39e1345a14c414be07ac47b522358123486e84375236bc1b6e0dae06f901c980c3809cf55b789ce85050282c66c487a4479ba11a861b4912d12350401424722f1d66f08d1308042cd5c644c87304398a1cc91cce84f806d7836c80db40dba0374037ac0ddc091a4246223485bc6849e420802f7817c408eb04df2e4d8ad5a920c385608b7445321a186cd22c4d1a2c35fa091c900843982399d1b5e0dba06e301ba00ddc048c423b16e682a218d984c98222c4f7c100514140a0b03d223cdd61b486da06d98cb4d726cbf9d155ebf720802848e45e3a2618130e04c4078d01e401e4e0bdf05f18b9350db40dda06ff81cc8201028bc45050b9780f00849e454f811484ffc344c171e2dea16028c39981441005091c8412043b810f01d3e0ea603aa2344c171ec352256a167a52b83eee5b98263a160e8aeb057782c4c60702f6a0802ae63178f048e4665229dc0a780a7a053d83a1c1d7e078607b981f001f0e049a025f0285866248d13029c02b2d170cafba178e8f8a43430cb4914b60a6702988297c1dd68f4f47af22e1c11ac091a4374237490dd48daf06d9036dc0e0807220703028cd146c8602164222718431e860a14ad0bc746350264813d4862a595ca2ff81bde90bf55b1117c5965a282d7f4c114009b408ef04ffa123152c61bfa0800886e4b3c040c8200a229c116e8dc646e3a36bc1b640dae037f037e813feb2b7026d082b9345a28281416079e596583bad14decafa22f88867034523469601c8d16068d82b6860060d2b0360035fc1626c0e2170ecad60bec89b604e72304c280431a8587018aa1326088b09e908a7045ba37190dc88daf036d036b80dcc06fe06e9827fd58f0048c44d9ab8082002c3050a080a0a050582acc0ab40aaf025f0c8190abc056005630343c1a260d12193f23a1c1d7e078607b981e791f14b20057ee02c2d16148ada056d8229c601c040c445ba2e1c0af00dc6437223ddd1b5e06da06d732279907b27c85c3adf48200a12391994b26f4230011840938076c076f03aad19ce873054b1848a82472332964be85cc05cd017380f4487e64779abf70170e0b0a45750229c0b3cb052177f040142472c851170e3253443b810f01d3e0ea6045924021297c371a178e8cca591d8c89917cc0be7031001884188c0bdb02f801e911e6e976b586d228e80db40db306e78374c4a802e4d42462b1e15c041001178e85f405f503d2d1fb68f3a57ee02c2d16148ada056d8c0380818a51602bc054dc2ffe8fbb436d0374d63c412392010873043992399d1b5e06da06dd037180dd00dee0377024692c5208d216f1a12792be43cfe1ce60efa077703b8c1deea77a11fc314b18fd01fb01fb6075403f303e981e54a77a63ce8a6f029c029a863f431fe47c52c52c775cc7f01de6c7e2629607e663e5077058a58eab82002c7c81df68e73077703b8d8d1cc52c0ea80fa6079503db963d684724d9b090e4b32034fd22c4bf460802848e45e3ac5286358b14b03f603f6c0ea807e607c503e981e5407a6479da1dc0114e25a458dd891d142aa23ec46e32371d151c0daf06d9060e448708dd7071301c580e440ddf0735012790b142baf446b82d4c1056a3155242818a02fb412391b5c86d846d9a36bc1b6406da06e3038b81bb40e27045b21628111c23175c5f040058cd03aac1df68e73077983bb81dc60eeb17ee02c2d16148ada056d8c038081885781366077885c38c6590f3c95f661d5040142472c634630c8460075b22469114e153b1ba7048e466521730173407a242f02229d2ea41005091c8cca58b9a21dc0878087b074f83a981cfc88b246e3237291b5e0db7038b01cc00e40231731c70bc746652c58517cc0be7031001884188c0bdb02f801e911e6ea72a586d217680db4171d426d2e4d98ad21f441e7e88a70ad5a22dd490670ae08008bc758a622fa81fb6a6cc17ee03eed16168b0a42bc02b6815b6300e081930f14d252fdc60670b860200a12391994b122441381050126c0937024e01db01dbc0eb644538c4d10db40e27071781cc821ec858a118ba55085e3a391c0e5c109917f42331d0cc8873147332323c1b640db702fb238b80e28060e06330162859f41005091cb0e61887a1048104c0877021e024e81d3e0ea6045b237190dc88daf036d01c880e60072e5fd10cca58852338c4a98a9bd0e5d310447b981f381e7e88a70e1988b7824722f1d1994b0f645f3833980f488f3753952871c385a8bc642ed05b3c6e34c3cd0f0c2bee61d530f15d050e3f5d39040145e3a26182c52ae5e14da06f885d785b682472332914ee053c1597048e46652173017340f1a03e501f881f9405e0471fa1b695f8c60e8459437ec5c948546044704f684872c340487c22c921f6afc61366b7364d243bee0800891b44650232c915417440c8c2d7a1c8e10995d132bdc122f065402ec0b6b82002246d08e24886243e10325fd20d0b617b0bda4579040c82002bf9c16168b0a456d02b6c15d4040c42bc02bc817b486c8468b036680da006d2063ba31d9189c0c4b03160317c4df8166618278c26c097c3072184ba344c0fd80fdb03f303e29833c296c14de053818128efb983d8c22c6124306258418fdb8247233290b980b9a02e70178560a42cee178e8cca431101f710f488baf10dea229d83442f1d19948c7f032003eed175e0b7f087021bd82472332914ee053c07bba3e2915968baf05bf98e18200a12390878087b03aa23a491a260b8605d78178960a4168660c49008468983e981e54855660b43051479fa3e3d114e0baf02d02c1490dec1e011e54878a445382e18175e05a042f12433838b4aa01170cba0a0802848e4230823181d968770425f02e18175e0d1310dea437c2db41001141c2fe908620342c5fce301a4585a2c2915b6084e0819091b4312041c921a2894708890b0b57e8a2b69807410011ffe0adb0419811900b208b1f46258b9f8200a12395fdebbca5ce2bf461b5c8db3436e236bc0db40dba072d01cc80e48bfa25fd24312601e953e4350a35191a2c0d1b035e036681b26aec21cb407245ec32eba115f068a468fa34580d2006d206cb223e82de2dc885c3adc895ef05b657f9c31793694bff11a2c0d9a0369032fd0bf00c5e0c71068a08be0bfcd1af686be468d834780d9c06d45b1d04004585a2c290adc57de171eaf7208008b0b458522b6815b6bf264f1e5a2a170cbaee0d788d7b5369234581a3606c80367031dd0c48a6460800917c586b06bc46bda1af91a2c0d1b068f01b200d9c06d4065f219317e54100122f80b0b458522b6815b6127708192d8e17b50aee5f8f17f8581d057620f92fad552d0be6c08a40a9f04592beed0db406f807238be417d0c1bc81bfe070a03990be3915968dae436e2279c1b5e0dba06f701c912994be3c8be4123954b42f9b024f21518111c08b242280be850db42e6b45c32c058200a36cc0df00e470415a264d29942f1d1bae8dda46d781b681bdc0e47084c894c9139c84ca2ebf10992edb10520d15040142472bc850aa00acb42a30127908a405da025a222c95c6a09e622b50400448da3ffc081008120409810e010e40873021d021d812540e6f073b01d081d14074a03a621d380ea20806178d2141014140a0b0283015680aa80aaf039f239e9097cbd822132ba5e5e4c0ea757a722b1814de0a6a073921d0548128b771065a326c197c8da64346035380d822e74131d2f4c54ef2f4687472b1550db406e40bffaaf0c22e490c85e5208a711f6222dd151c0dc6521c236bc15360dd703a0a8c700bc28bab05d781d212e9e8c9f0369236991a2c068c06d581b040d008c6b5e5506c00868a2ac85b902ddc4d2439ca0a702a5a0c1ea22dd08a45bb6091c8cca4673a65f5151c0a9f1735849e825f0342c5dee2f0145b90bac15e2029de05c32a5f952d17d3852d82b1814de05380eb5a39c91d4ea0cb55d2032fd1b4e8d1b0367031dd17e6a4aa5dd2aefa4537814e01ce48ea745bbaecb9777839c95bfa9a4a0a102ddb0e7d2c0516f50af705874048c4bcb849e850b0a7785dd40ea745bba889850b2e8297738e8e976d0bc785e3abaf81d4eaed7456301590201087304399236bc0db40e1e0c22ab3e9186c0c06162508aa050b041790db42ec217658baa5308aacfa447f0299c132ebaae14b61d6b55d2032fd1b4e8d1b0367031dd0c48a4aa5d7e8a6f17550e7297552ea98689814e0142cba9a2132ba560d308d33469b258b11a2c0d1b034801b201af60d9f4e5d05c21d1d0a6714c8a17e00cf832ee47da39fe16ecbaa25d4e39ca4d981d225874b1422d6c2cb320c7088b10572cdb0bc50e26038b0162859fc31dd18ec8c4a217d048e42f122ecc0bb42e60093d0cc7574986648663aba3c33242f1d199486540655ac8d85e3a3329191e064602fb2329c673c2f1d1c8e072e0663a19911956426a20beafc6537aafc6123686c846c9a34581a360d6e06a3046349bf41211149484242d1d06560a592c89139d062421a30690068f917c8559846351a8cae08468d8364cb17c1005111c2b9644592264cc1d431780cfc044e12bd04da04db2c85846f090e8c118cca850f0a1785050282c0f008efe4b14a1518111c2b990df1048e4665212790ddc8dba07338339d0c8c05d116af0c6a037c0392caf7c12391bb40dff024f22a7c08a4140a1cb48e5f46d7836e81b5c0dd706eb2a5596121008836e2565c2fb42f1d0df00e47113084e4823809af952d0222c45941c041c0e0a1b0a352a5a1165197d454f849e866523ffc1f6cac1716120af7021320ce74246223bc5c40aa0f0645866485e3ab05c5c088cab0bed0fff084b2317c1b348d9e55bf234581a3c0d56035801ad01b1c0d7205d72b7cc55b4100111cc0a4a44af2109822741a855ba88d1603121824960b823bc21322a0f198f10964949add996f2091a880421cc10e648e6746d781b681b7406e803770b78c48d4246d56fc84ae04ad8b76d5b9c84e8453f0a178429254d86eba37691b5e06da06f7039696f0cacd8247412394a80a92a1c8eaf4e1a6c96834348031681b3e31da212c929344cf0400426001304c6d4af705b9612320d428d46468b0346c1b340d934ac30a96148f0a9b0a552d8f0a29048e4475844c94c04b6290a080a0a0505814181566055a02aa01558155e075a47592b6e54d24a40220110eaa5201a34ed0d3c8d3e4350234580d180d1b03480353c0d680d4e06b381b381b542d9a04c7014501d6e899216ce03ae9153609b3108fa1391201094be1bdd0a474ef7295b82f2026bc0a440eba454d8b6381dbe8d13108f83add3cb28bf614570cbe465fa17e00cf818e2178ead5007552342c5aa2855e02b20344c2010a9f2476fa1cc10e62873247332179017dc0a6706d7836c80db40db709418332c32720dee06ff0391c1bee05f644df82f1d229a898b0ebd83add13242c8447592274c18260c32060b831280a000ec748b0831dd255692bb43ad2366924b80c5f068b0353c09b0840a5a28b4ba178ead324685015901a26100854f923b7d0e60873256120179017dc0daf036d03b290dd00dee06d98391c53ba091a42fb2326825061078065f22739519a0c321d8f2d14169683b7d0d0c0a1653e52d155691a14201426075a4759258ec17b490be0603ad228685a9f28627031cd1b34acd9468b0325c0d6806c403660a5c81824a950026a0eba96600ec785f70b3a0178eacc9436d0374c0df00e4703970b3e80bec8ec746858b40c142c2bd314770edf967e03aa914ce0a5e076fa3ae92132a5e653ba2ccb1dbf040145e3a36cc0df007100723817d92e568c3202c422bf8183e082b421004e6836d2cc984852156024341690763c16901d8e840145e3ab3710db40db303880391c0bec8c321667172b850b105e82472b2906654a8c00802848e54cfaa8dc0db4048c448d237695ba4127911d420ae0ae40588457f082b848d223492af4123919948dda071f81cc821ec85e242e881749651412392d8a16b6165922469091886da06ed038fc21ec85e244a7812c424f41b681c8e072e593305f64247233290e448e4746d781b680e3c0dda0399043d90bc48ba705d3043e424f417d915cca65e19ae066c074d81da82a509625231b0bc756488a88d0cc885884589218380c0217da2c882f1e0800885e0433040c82fb2322c673c12e022ca243a08028bc7426e026dc54ee17da178e899604cb8afe02fb4347c8b2c246d1b348d9b468b01a300d4206a42b5b108a08030400456702b3c1f168b07536921af91a3c06d423a52c560801084a0417840c880384e48575810010da486d4468b034780d900d2a035f02c1d16148adb056d021b917b4842403270316c93fc211c0848292a483228aa178e86f8072386115583c8986223a86da06d98374c0e20091a5624048c84d58c128200a123908d425400415a127910ae0dd74587a36bc0b548f0a193632ee1a2c06cc1825048e4497abcd85e3a17f00c00273e2ebc103212348dd246e9a36c80db40ddf071f8604425542fec332414c55d1c229c4594374c48d42bdc5b5c246d25f8844c125d07305510236bc11de06e809190ae30bed09b620e10afb0bed0c7a063d8cbb8200a384920de1c2a0e448e474392236bc0db40dba0374037680db8a9560802882b5507abe9835121a30697c2f1d0cac0cc7460b852c86d721b711b5e0dba06f7039695f24339d191c28da160ea47d433f26d28b1e8d1f857f98008200a36d81be4082b44dd09ce86d781ba0c0241be01c8eaf7e15968e124385236bc0db4072257c10dae436e236bc1b740dee03922bd386652341c1a0c16820df0072e57a70c5e4e530852116506e84375237591b5e0db706dd01c881be40e5f05e3a426452c20cc744e7230782fb42348123486e846e9a36bc0db406e457410c4e063baaea82c8c223873d43ffc0da48da646d3a34580d180d1b06bf01b040d8c06ce15d9018e118bc0b1305cf85918312031ad5d3c9cb863bc332914140a0b03d32aea479dc4a906cdc1540111c581a0d900dab09160bda8322292a865fa32f90c88adee08b888b74228959587ff828282fd83d1a109410320db4ae5a163431de0d18353a0dc80dfb0385022c909e884fe15970cca46eba1bb91b5e0dba038f0399c0bc48bc645d9911191140bc6861b14e98200a23b810ac05010aa50401442b047e863b21a012c0a366a19948fff064b829bc56da867215b90fcf82350a92c415cadc10cb4940655041fb2136e099610572aff42af0ac3c091c8cca47ff8ad6117340b9b07dfaab041a2607e6553d03d995402864e03ed211e00918a96416dd040145e3a3ffc5692898704c501e391a261008479521cc554f40db20783a382852b4ac5856608d13080421cc10e648e6746d781b681b7406e806d981bb81234848c55140acc456682a241edd17950234049e953d0a8050c9c1eca5630123a1ffe2a834247233291ffe068806870339d0e6087324733a36bc0db40dba0374036cc0ddc091a42462a8a01f6caa01465303d9d545241a24abe273a1ffe2b1305c3aacb9500a1938170e0fff558f0bc7466523ffc0c820fd2468983f6d54f407b645c38a8050c9c0fbb423c012312a72295e178e8cca47ff8ab4d17d40640067103f1c1fa4aad61500aab9c4a980fdb553d019380f6c8fbb423c012310dd08daf071b82ebc5b741005091c8e5a472fa36bc1b740dae06eb837581234848c551403eed194c2a7e0f6d099202a2051a85c702e3c54be1f62557eaac1156723ffc170e3efa1ffe2ac6156502e2c7e9c3ffc5402864e02df0fb685c701700171e2a80552fa1ed87ff82e1c7dfc123919948fff1553a173017340f1a07dfa17811c7e86da06e981cb80918aaa907b3211e00fb48c9a03f32a805180ea67e54f42a560fcd040145e3aaa19130e098a154703c1d5536048c4375236dc1be458a65402848e465301e2908ec162946f7237c91b5e0db706eb81ba83008127a5510847803c521941500c339d47de1cc2091895390a590fff15248aa041fa6864c54032a7954030fcb152f8fb28475823b9512c1510132428ce14bea7fa180e065154ed04cc10572a5e152f819301f648f6e55368123108f006500fbd040145e3a1ba10dd48daf06db836b80e440df202fb230d8139e89ce4266102182c0a8bc87e5a193852b83ece2132273a1b8ca45946d781c8884cca94d4cfc2469545012320c30331e0802848e424f211f9119e0dce5218082b84750234824f4a805180e299f436d01b901bb42a30151b82469091884014bfca1005091c8852047501279094c22ca178e86e846eb236bc1b740722072fa99c85e3a36b90db88daf06dd039680e48a67211d6a8460802848e4477aa139508882b8328aa0183970a67d185e331e0802848e439821cc91cce8daf036d036e80dd00db30377024690918882b423b0233c24f418082fb410051cb48e5e472fa36bc1b6e0dba06d701c881be40dd60415a94c9107c246a17b486c8433e18c1864f26838247236b91b668daf036d01ba01bb4091a42462234808ec127a0800891b47ff81178117c08bf075703b381da48ed6076d8201c080c29900763a170853bea92b029c0edf94eca85548044297c0a620eba481e8eb794cc031d91b3486ce468b0346c0d6806c40364034f81b4e0bda46038a6cc4d240eaa54aa0a7101d9485b145d5a72a94de0291c197c0eba476fa32b8533e86da20c70bc74533829780a600edf475d23add195ca6ca0db44476192ea6a2186e0cc7472d239791b5e0db70391037c80bec89974a650cca467b819301dbea99f436d01cc821ec9561223b0bc7472381cb80bec8cc745fd0cc686d78722833e2996857d082b94ca299182c50b3b86c921a301b14a60a18b42f6a52780edf46898a56817b486c846c9234580d180d9a06c5031d9170c067c033f016c54aec2f1d0df00e4703970a584213205f6432b0cc7864902358198c891a472fa36e86eb42ba80c100c0e057783b29175e2968075d2292d154e1492195c047802dc212311c6e8daf0dd10ca60b650bc75299242640c0419921d948baf4e550a5e0a450c5a063b236691a2c06c414a928bd855382aa9201c2bbc0ca016ca178e8c1242d9026781d948cae023c012310dd08dd646d7836e80e00070403910397c0a5885f646632192050d4a4a54e08a68842988a4d11b4e8d1b0367256092f2233a818b40c7646cda1a300da2322a1ffe0aef3a070a5b13442683863ba36691b3686ce468b01a301a3606c806a70356c0d280bda46038a46914b69a22178ea90b42b0040210e6486da0723817d9521e0eaa4533a6889344214c41d6e89972063268945558299c14be0a66029883aa91d74898f075baa3e810dc1518457783b290b80418219d62c7a170e28f0481ea2a780db4070a0565a15101d64844209e10cca45c3a8d29344833dc199619391341a4a0c519a0cbe465fa3268193620d502fc0191017ec0eca475d24aad1d6e85bc146a8a35940848aae423b15b31d550cca443503aa911ac103d436d01cc84c4e339e0da48da7436a295b41a2c0d1b068f035d80d8806ce035f031d9160e867e033e016c457b49b30765412391994a889453b814f014f4074203c303dcc1efe07c007c383e2915968686070921c291b5e06da038201c880df028a01451a179144a49a0d0c48268b4e390bc745338297c0a6228900775a3d791e9e85f64aad2137011dc14aa178e8c0702fb29a2114ce0a5f029883bad1ebc8f4f4a85955a82002246d4f7288720439810e810ec0e76074503a6c0e9c075104030202c09200ea743430a0fd0bc82866063ba36691b368d1603460356c4d108aa705558297c0a62129604ef81d05504c39fe50aca862062d095d422b421ac4d108558055382aac14be0531045721d051cfe869854248d32939aa9a21154e0aab05338297c14cc0531043721d051cfe8d264693a34580d18129606a70356c0e7c898f054d8276c423e39ea5046282405ed21b211b248d16034601a981ab40d9a03540357818eca2ac455382aac14be0a66029881d0509b00e7f44c7827cc13b6073e52c10e7a9384271d9404858b018ee8d9a4367234581a360d76036101b200d280d7b06d382f6950208558053382998115c21ba25060cbe4583a19f019340cfa059b0af693e1a21ac10d427fd05ed21b211a2c069806cd022b918ec855845590bf205f9817e04f9a27d5045722aa8155c0558065fa46e00da48da646d3a1b511a2c068c068d834781a740d4f06bb036180d88069c06b381ae00d9c06be04d7831d9160e867c033f02bd90b4c046602d8a28b82dae84aa0d308d33468b0346c1aec0d7b06d389760583c95b419748cbf42ac022b90d308c5e067d034580d842cda0c480bda4364234581a4c0d9a063b28ab114ce0a6610dd274147cd81f380fa20fa6434309e184f2a279653c629e8c22f80eee431202f690d908d1606cd031d94f488a5f455921af0f61040043452345d1a3e9777468b01a300d20084a0369035dc1b2c25d817b527094e3905e413c909cd538e49cf41ea4a78e462d272988be056cc77749cb422f80eee5345a56cc0a623d4a4ef68c5b02bb09b484e520c764585236691a2c06c2036626c393a729dac4ede0c7746cd21b391a2c0d1b0364035ec17b48ada160f0c5e136909d01162e2c1e080085820577031784e520c764206236691b36882e020c034580d180d7e0364036ac0d820d9705ed2189017eea68b465b82a9c4bec1a0218ee8d9b434601b042c8431780800a6d21394831d916168b0a46cd22bb81a2c040c4364015b85ed419a139441001160e88324b6d05314d17091b47ff8182015de160742570bae90e38bc6862d09b4818ec8b0a46cda1b39181c9b664aee31da0d148d1606cd161190e385e29379868a845509b2c4e18271c138f0342c18ee951846cd29b4c8a34342c15b44aae0d0c0c774a8c24aad1b348d9b4367234580d180d1b036401b441b4e25914607085e52fa49b8c4df08686138222fc80bf00b0b52ee26d285ed21b211a2c0d9a036801b4818ec8c4b1156219f00a620c8a19750f2a031202f694de206c8468b03669367c2f690d9086ca468b034780d780d870585a16980cfc21c710de81f7915b6424e0bc80c5a136902c29181c26d34343031d91b3686ce43460346c0da20da7065d285e52ecc3ca9367435ed1a3606ce06858c76857781f79438e86f64c5e268b079501fb01fb60d0b135d09a6063bc10010aec0b07441901031108c0424059ba33e860949acd18b40c7646cd234580d14117c4b6f0624062702f691b2c8690068f845f1294c2e1c77dc123908b88dc646e3a37291b5e0db206db8375c0e600ddf071581c80165485e145e32176816a41567093d0d9a468b01a2822f80efb45c38418d2b5686da0469036cc1ba61c2b498106861343a1790244a90fa199619390cac09a0017b4a2ac0c6086c8820024a0c4c9685f8062502fcc197e86d246d32369d0da8a56d068b01a301a360d1e0345034e81a9e06b006bb036180d880d67035b01ae00d9c06be08be05b640b4c0c76484b02c1d0cfc067c04250103115ec89af0417816c54ca6212a451716d5848da993d2daa88e632d9091b42860239d0a2c98e208008c7749058366d0d9c8d9e43460346c1a3c06c10363035ec1ae40b07442501031105c2634531b8b26848f0a87848da3ffc09482e7e12368fff055b22c99127e2e7e15640aa70555897284ba68531052f8299931341744b7f410014be00c7746cd2366d0d9c8d1603460346c1a9e0d5606bb035f81b0c06c40364036ac1ab606c106cb81b441af60da702d3096f90804082e04190106009e00b074274097d017b484d805fba6368196e258145c3897d80d008c5e057b216c511b610634896848c82c822cbc589c1790181c0cba46658c8a83120312c4bc68c5a063b2366d0d9c868c068d81b441b4e0c8a03260cba85ed21b211a2c0d9a036801b484b0831da0d7c8d1e036a258386750c8a82f2017e015ec8c9a197515eb116f0f2a03f603f6c1df68b8710ae056cc1edc852e0f5d0a67052f045f11edc868a485e834580f4c8d9a054d831d90c5884a24b440f2a03f603f6c1df68b8712d7231392874100118ec8d9a468b01a280d84040c4423059a82002100518ee8d9a468b01a28081884220ad5a5484843c8fb1438e638a080085310533096411a2c068a036401b300818884a021202c1d4b240ada05ed219306094316815b42f6a08008d2606cd01b400da4086e463ba31d910940b0745f90312c1914067c19750a9b423f0efb477323be81dee0ee303b9295bd0a620a9b108f8ee78585a58c4585434d9256e31da0d3006bc022c21638585c299c14be1dd22fe6369e178e8cca431083118280c2f1d19948c7e03200b5a8665233cc1514325a17b48c5a18ed08561057048e52a00956424f436180d8884821bae86ee46d7836e80e3c0e6705e32178949a2332a0ba2339e0db406f82c530857167d0bc7529e8cca8247239694a76449e178e8cca4332233190c140c7f03410cb38200a36cc1ba65e6218fc0c7f198d048e43972397d0db40dba071f837580bc484b109191099139f0cb3198d10711235048e42530254812348bc6487d0dd3928722b18157c252343f6229c877bc14e01e540efb479da3e981fb6947224ba4916170e1063436d036cc4a2c1c2b48e9088e0469249b86e3237291b5e0db706eb81c80c8fc2f1d1994a5011275231f818fe0efa47eda344c171e1063466321b6839741239178e8be605f381fb11dee8d1305c78418d0db40db306e981231123497e35241837191b948daf06db8375c0e40172c093d048e466529228499a8eee47d32344c170c105e5211056ad0db408d206e981cb83856048c445ba257c093c8dd746d781c78178c85e242e882d5819ce8682198d24bf4689840211df68730439922e1c1b5e06da0ad5a37180dd00db30bf1848c925a03bed1e768b87082f256ad0db4248306d98374c48ca91c6170c105e436d036cc1ba606f8125401dc92b56848c4469070acbf1c1005493c85461230022dd08b896ff04f3820ad10a61392492e888e1241811711b8e8db202e91818824722e18385615ca0e16822dd159684b2024f2375d2df88daf10cd94c68200a2f1d130e15481dc7095f093d0aff06330b3e8247212990d1c22dd08b896ff0447101d848da2c1d0d788d16035081b10125c88e603290b668200a22dd2dfe49e2091c905e4ad5a5cf80db4049e4b768374c1bae848c46d783718bf1c12392b56848c44a705f8d19948dca4884236dc0cf444ce1b5c0dd7203b040145e3a37190dc88daf036d036b80e4406f804e72273d0994099302fb226e8415c36cc0df009ce44e7a1368c10c273d24de117216ee0b730ef10ace05678b0788a30d9a91560c7682002246d09e084ee443909d28c1c82b2d2c748e164228036dd0e1c1c7920828f221b641b62091c8cca4673a15400bb00acb42f1215180e3c910806d7822dd1bae5ff20e608e6746d7836e81b8c071e0377105982e10eef82390a4a8515a20d84c7417087c5c902c197e8cbe4322114282e10fa7864d823780cbc890b42888a478d9fa309c0c222f6a1cec0e8e473d290080b841008415b20421d55073043992399d1b5e06da06dd037181b6606ee2fd9091b455b22a581534050c32c90e76074728554438e05c221e90daf06f716299141a3d58200a2f1d199488a7045ba37191b948daf06db81bf81c4c0716039801cd81c2c0720080423738200a2f1d15a6056a2bdb0448044785488e45076651e046cfd19f60d93455b2346c1a8c46360800929244872612d119657ee0e3c872046d7836dc1bae0dca2fd9071e178d11a81e57091b466528e241dcc873e03ad03cfc0f00215510e38402019ee0ce751c621b491b4e8d16068d81a841b0c06c4036401ae0231a239911ce82ad914fe092e50f122eac175e07a1464d0237d1acc246d154c0a96054d226483220169817b4a1bd02e8819300f4285e145e322eac0b840b5f457787a0865f23268437a1e8608028bc746652229c116e8dc646e3a37291b5e0db206db8375c0dfc0e26038b01cc00e6c0e6a070b01c80201023700673a8d6115ac8c5e0800848e518e08d1d0bc28408073922eac0bb40baf024f21d21151e0acb454d81d0508e4174f464f81b491a2c0d860362016982d8c123919948ce745d98154018ce231742f0a721115968a0648b508af84292858a45298254c929c10011236848e518e01785175605da05d781279127c0a8f0565a2a4815362330422f022f81d748eca4ba7a327c0da49137148f22b65192a1910197e86d2468b036ac464e23060d010c9a064d87b2915608c511a2c0d9a0369031c9197e8c47032123158247233290ba8067a0c1c849e85d98319c59fc2a3cd7fc246d199486a10364036ac125c8bda454d033dc0c9806804673a2eac0ba817860802891b45e3a18b045588bee0322032fd0da48da7468b0346c0d1406a106a501ae0231a0cf7033f033f8156c8a7e053f824b912ac22e842b502b581e7e88a7256d0b160200210051994a2be10aa8871c20100ce7516aa1128114e045104af23cad08dc16ed020621058415c1005091c8bc7445ba37191b8e8daf06d9036b81bae0e26038b01c881bbe049e42c5017d90ba80b3e457f820ad2b2a08d72acf040145e3a261c098807804453822dd2e9614061ddc0ee3077328ac444603bbe455022ac1156a34590e5c36690e4431680cf80bda50bc0cbe8200a2f1d17dc0644065fa369d1a3606ce10eda18b0438408a7045ba37191b5e0dae06df01b980df406fe038b01c880bec914d5094826d80a028a0644e72274d153e0c1604c98168110568baf047d085a827c046442e50040145e3a26fc44ee8ad302b503a280ec215ee1ddd0400448da894d08100873021d0201810160e724a922899d1a2c0d2606cd021bd18be87220d5c0c5f02a609f68286024b9119428ae099417da43c20c5f112b832f9444e8d1606cd031c9189c88f61b4ea226468d81b38a84c100112368b2b1108a878418be2226065f2889d1a2c06a606cd031c9189c2230511ea22ec08bc08be040382638fcac461c5ed41530367e864c064d836491b26919d03460346c231a0d5e06ab879f083f433291dc6215510e38170820100bc642f12174488f41b20d9fc246d0da48da7468b0346c1a5c0d56035701b201b5606ce05ed231c90a98064c062701a0109d012964a98012b844dc10011236a1fb445d81178117c0eae0763a3aa92842890b50aa88708438e0aae0804076643e3a8a2b45fb086cc437a3b2a43f08ee350d80f1290aa84020438e21da10f08317c43d88d160369032f9437a0c9a1f4f0cca4364036ac17b48cf702a60193019ce868045d5817442f0c1910197e8da7468d81b3818be062418e521b010e921910197e8da7468d81b380b48425a18be21cb468b01b48197ca1bd064d0778836402f69244a05a418ed072050dda36dc08a20dca116f06f850b8a1b68114c06e4116f0baf02de05e2838f21c811b5e0db706e5022dd08b888a62b2b0c9a065f244e50c6c45f0a9241239170e15ab482f223480db40dd30246223ac4342849e4a60100884a785eec22e4123911a4049e46eba36bc2bf4871e31c5040144e7a27391076408608b8958546e3223b808a20daf06df158885e3a31a90c042f1d18d406c8036602f69217c0c07057783049133c04e444e7217f80bec861c4391236bc72541005088c088f2b2d0531197d11390d910c5f04fba35790d180d9203280bda8247237b90df08daf036d036b81bae06e42f5d048e46652339d153c0bb30342272111cdc8daf06d9037180db006ec2f5d04014ad5a41790db41068440d020e8ac2c12390e6087324733a36bc0db40dba06e3036cc0ddc08b74bd6901e845383329426c88b745d7837191b948daf06db81c580e60073603900168120100ce742f122d9c0aa01a12199488a7045ba37191b5e0e56039801cd8196410080673a1540bfa48488473c2a6c114e09b3050321bf91b5e0dc6116f091b44ab922b82d305b282a202648c2e4325c1934067c0765283ad4204a0e80200a2f1d1a9e06c8026c22f69086c0bee0763a16f020bc9c2f036d01c401c8e05f6457d8544c105688f62a110fff1073a34581a5c06ae0364027dd17b4889b48b8217e81b3686ce43460346c0d8206c606bd86111173e0b460583a2cc883941d69153620e4468b036680da0143518e50d5603640274817b485f806392366d0d180d5b027703ac930ec8544044701748d52434ed1a7c86a0468b0346c0d2006c80367036a839f632fa0800855c055f0762140f6874403b001f301014080f02f302f48415e8aaa055702acc0970096b08c6a1a850d448d16034601b480d500cbe464d853a04d9482ac14d43d7e386670b60e40178a40fc2092065fa1b491b4e86d4468b0346c1a3c0d4f035c01b381a5409bf04d7a14d8152613c743d422ad914fe0a7e0b93842590b4821be137e053603d4281f115260c9b065f21b491b4e8d16068d81ad01b1c0dab035c01b38156c8c5f084b278d8340428280a0c1e1432e71fab065fa1b491b4c8da7436a236a91a2c068c068d834780d20068a069701a841a9e0d56035801b081b0c06c406c701b201b5606a406ad8359c1b2e06b80367034a80d402053474d81da8179e152848c6828280a0c7852406c203e102101430409a1d0240970a0a02831dbc82002810c3bc49dbc4bf82232c2904842408191f653ef30400448da22ec08bc242e155c20394f2c83ae90a683ade0a18118d45151f5d82002246d3f5e1fd2430301348181e0608026a026ac3ff40c765008a2ab8231a8872021d039d81d141d6b439f2276c145c8e7a4463823fc0b4c05b203a4216f0385e183d46e3a70ad1b6405d204471818820023ffc400c040c4ff2220bc12168a3f046f011c83c621a020800891b47ff82018124c0a96034022d280b4805a2043785b245d74282c141c0ab302aa015583fd08e760745075ad1cf4873e4515214780b4c05b203a4216f0175e7ca20800840c4ff227f803404246d2524890e4232125482002246d1ffe082f0485a237808e4092e444d02eb939f885a2031c216302cd42f693f9a8a0a028302accf0a41001137e1fb608c687851134e13bf45498520910640431055b220bc17ee890b48c90148411bc11b8462f8425911368b2e0d010400448da21cc0874080b08dc09af862509de82002246d117608be3af90400448da786c3d709f8b445d81178117c076a0fca83add0a680eba4fcc0242d15541975035a0326c523c1a810d200daa32e71d99028a22ab812168d3b4350234580d2006c806d51b3f820027c6c3f0895284f61a1b390848549a08009f5b0fae87d943ef2918d46a325aa91a36042404331608820027dd10848084f0b1984e2820027dad1a2c0d52081fa21982db4040c4b4609b2820021a281a9e040c44d922198a5741001181e123504d3032f9081886d44433167f83a0a14d073fc1001178e86440ec107664207e84240433010d83914050c0f8e87c9d180e0606060781820246a04d0065f210310e7c86d246d3a39d81d140e8e468b0346c0b840d860362036ac0d70106342d301b680e200e4702fb22b8c161e9f2d467f82d7c15ee1d22156c8680453f02eac1cf49d2f0bc50400448da2f691b248d96434601a400d500d1f097089b285570241c28a41344133e04d20f6187c510c881d993caf0400448da7b8915540aae04b7025ac3e048d1606a9040fd10cc10c64439010e81cec0e8a0f7d073e835801ad0142e0c9b065f2291d0da884822cff048e4665235481ab406d2081fa276c2e9e0436073d21d211d1c8b7e0e16a37191b948daf06db8375c0e60072002f122f191764597a0800891b4f66221c8087404900cb9a1b491b4c8da7468b01a301a3606c806ad81ad80d700bda466582a58156c85f8247d0400464d832f90da486d4468b034780d1406aa3d750400474d854a11b3486ce468b0346c0d140d5302062219881fc7a8c3ad61de24ebd07ac5231a99750d430c9b065f236991b4e868c068d81b440d7006ce054b02ad90cec1dde48b80c8a82002246d0c881e300ecc8795c3ce81e7c43030303c244a118a08c8031d9197c86d246d3a1b513b788d16068d8347813540dab035c034a80a980ab64340229fc144c090f4485a2d280b48045e04ad821bd100c24ba08008bda46c921a300d5009ae426c21090a0fc100115540aae0f2c879891a2c06d2065f2303c17b48d9246c9a1a301a3606a806a301361101646360800891b43508353c231a8873021d0202c252c135a08009e3d12370400448da2a5819360cbe43692369d1a2c0d1b035a036180d880d8e0364036ac0d7006ce05ed218180c100680463b278d8156c896b0f1da22ec117c14521ffe05a602d102eb908e416ca1ffe0a1f0523a237808e405a2175d0e9b03b5054a114d40d9a4367236790f688d16068d834780d420d3e06d3835c8231a0cbe429001484156c8a2612170a0a028302acc0aa805560ec9819a0f06410010da48daa468b01a401a9e06a00eda09af82002246d3bc88c870643033ac3ad61de24ef7032f90da48da646d5234580d180690034501a840d6006b4036401a900d400a1705ed2291d135608de0206273f049741001181e052105ed21b211b248d160346034ec0d5077823b9e1dde0535014d87a7426bd0848243a19360cbe4369236991a2c068c06a781ac00d6806d1050b8291d08e009af42f20c8a8ecc8770919360cbe46d521a400d401dc5428f01444485c145111961db20ede032f9367e8c0f06c925a2c4d7410010da48daa468b01a401a9e06a0026b21090109e243a0800891b47ff8326c197c86d24dd3a34580c0c09ab030401a280d6806c206c7036ac08188a474340221cc10ec0926023902eb90b44166a1acc8d67468b01a300d900da6367f0400448da22ec08bc08be0485a14d80d3c8eb743460359c28a4100112369d79445f029a8364e3aea1aa486aa468b034780d9006d4367f17f03af506442fe105361d6f0400448da73d5102608720439821d81d360806040581240124c1d024eb5014d873fc73fc3a000ccb3ac7063842c82302c16142b7a1ffe0c9b0d93a2a58197c86d246d32369d0da88daa468b01a301a360d1e034801ad01aec06c206c701b201b560d67035d01b040d8c06b80367034a80d7c06a00525211c83a6e8aae0559823fc145c864405ed2316824fe8680463b216585d74743c3a3285e40e9502ad9143c090f43121d2e8af59c2d895da31dd160c0b4a10df0fff02ab028b909000b9f0e91231ac0c6c16461ffe068045d7274740b4418e218de0bf202cd22c2c2bd43ffc17b48c5a093fa1a01175c857602cb02e7c15bc2c7e1ffe064402888287c17b4890f455b23168141c127f4340221bd0aec2eba14d41d06219c375e0a0c13820d548d1e036a19738de28400833e01930235431ca19d40c860bbf8c728535014d838049c730e7683d39142e99750d61091b4e3d8463439b88a1f050f029fc197e892e4369236a91a2c0690035801a800a1888de1217091b467b8723119361c81454b032f91a2c0da646d3a1a280d680d8e0364036ac0d180d1b052521a901ace06c1035c0236c11bc0470023902ad9125c984b45050282c127c08ca0517219080c881cb042b303c3c1f1c8f3e4797216f0385670b608008fff0206245f017b4883204170301c18b4094a4340249fd173c0bab05d722ba80b2c0b2f02c82311c2c381c9307d3a1e851e648f8f03c501708385660f60b7805e0438f236bc1c6e0e56032c05b887af814310d6086b2468b034780da406ca367f0cca439801cd8c1ac34ec0da40cbf465f21444147c242e0d428d46468b0346c0da406b1065f2326c286417a81876061e061f03c7c1f360bca033301ed11eae9c5f0e3222acc231a962518e51c27464f828ec147c1c5d1f6f0556050f9256820023ffc387e88ca046581444197e86d246d32369d1b548d1603460346c0d20068a034b01ae80d8206c6035c01a8008188b9f055b2243910be0a0b050702b7896ac242d1a7c8d1b035c02ad914140a0b07a3a3cd90b781c2f0c1ea372938568db702e911338b7222ec896dc418d248c60f61b94910846db81744899c100112368cbe4369236991b4e8d1603460346c0d1406a1035a01a900d9c152842aa01558149488db046f011c008e4092e4c25a10311f6e893e0465020b822f8094a43eb22e7816fc0bc6438f236bc922c6e1114160a0e0559815500aac1bc242f5030ec187c0bca033301ed11eae9bf20bc00cbe848da3ffc192e0c9f07dba6f491a2c0d2b069d835981ae606c006c581b40145485144465049c0173e04440dec824b9218c86a2423819728b56223781ad4890e43460345c22f859f60d1406b40cda21489119408db028a2359d0d18069e0487a45f02a101f5a08c8094a4417090f82002246d364e0f5f07a726e7d19f4064c0dd386cfd0d908d9246c9a36591a2c068c068d81a401a760d6606a5835181a3e051444650232c368624ba0da48da6468b01a300d900d6705ed219105154100112368cbe4369236991b548d16034601a400d1406a1036401b301ace06a00515214510c8808ca046582f69125c840c462d011b81824884a121d091b4d9306c9c1ebe0f4e4d9da34580d1406a106a501b200d980dab08c686cfd1b4c8da746d521a301a36069006b381ae00d9c06a00da786d940a288ab6446502a684974246d154c0a7f049726d682fe0890b43220256c17b48c5a0d01040044658103108dc090e44250211812bc867e063923048834c100112368cfb067d01930156c8bda453f81910125c97f044658103108dc090e4423095e865fa32f90c88064c17b50d3b06b701b48197e8cbe43220325c19340cfb032601ec917b48d9346cb2346c0d200d46068f84634362c2ada152c65da2a5087b447aba36691b368d160346066d11ace0a7f04650514878781e091e0e8644064f0bda85130242d121e88db08be054203d8c1001091c897e0260013040984073a03ab03c380808080e0cd0224bc127c1b0045351ae18d0a1afe82ea0cf68d4b01e050ba41aac0d6c269bc35888a8f02a30332919ee0ce7439821cc50e648e6646d7836c80db40db7038f037381bfc0e0a0380837dc143409d30d6f83c1932ea66d2080289b30295227fd10a4047c42de0bc6848da3bfd2a4897db0c6d269ad231a092e468b02a981a760d9a0369032fd144c090b4256027cd1abe995c212d0bc74665269bc15968e124709a1c291b5e0db2036d01c880e600e6a037c033dc19ce9a1c468b066d01e0c89b30cbca1391316c273a14140a0b077fa1df90a8c088e067b86a3408028acb4cbea384d1c2c86da06d9036dc1b660ddf06e5012a9116488d73075050e054506a2d14140a0b077fa1df91324185c454d869b4c76c69a434d60eff448da332919ee1a6f0565a38491c268daf06d9036b80e08073007350339d0ba81a1c468b01a843368118d049723c19153409b30c3b9a258d2ea2a6c1a2c19741e0d17db08c693cf855702a9819ee1a5b4d2ea34581ad60d9a036902a1d197c867c27a318ed0c6d0eff848da2f1d19948acb47092384d1c2e8daf06d9036e81b5c06fa037f01c100e440730073501c8419ce85d40d0e234580d420d4a0c0986368125c8f06477fa26cc344a8da646d3a1a301a3606b6036702a1d13ac09d304ffa14010894062c06392311c19ec85e1464982eac0bec895e43060236c52d41005197c8c97064d029691e2688f60415a2658c2e436680da40cbf465f219080cf80cf646238c72833a05fdc0f028a8a0cfaa1558154c067602a1032fd0efc86d2468b066d01e0c89920d00a2a6c27ae3bfe15968e124709a1c291b5e0db2036d01be80e440dfa037c06170c6dc246d178e8cca4cd8067081e0c99c70ce7a34580d42118d049726754156c8a92054b82b2d1dfe8e1244d9836bc0df406fe039101cc019ce985c44c90265c13a605f64319050086b7a1ae10d180d1b06ad8369cce6c35680da416a2065fa1df90c8409920236051c866521c0928108daf054f160f8cda234581ab406d20b51032fd2e9e077e432103c4d132405d202de011b0a64c246d0d4206b40b56092e86652282814160eff43bf222381324185c42a80339d0e608daf06f701bf009e884fc09c9197145050282c0aa80eff43bf265ac178e9988468b0604c31da0f06467b826cc32fa86da037c0391c30ec04e444e7265e5099462d60da40cbe464b833dc19360f0644d982a6c32fa86da0c3b1979866521c280e6418261597070107058286852b4604d1a2c06d2064d8cbe834616588cb1265a11a2c1969454b1965853f892e8cb423458302665960da40cbe464d829a878341451119424ba32b20eff4a922637d2fac8d5f468d82d280b48611231b86556302e1a8619dc067625031944429f044750db407010705863c11a2c06d2065f2325c19360f06454d826cc14ac9898143519350c7a246350d428d160369032f919360f06454d85728565c33ec19fc0cbe48a18c76824723329156e111d436d01c041c16191608c6863c91a2c0cf70c8f01e0515160ce743982399d1b5e0dba038f01bb82162178a1236848e4c8321744178c871e46d78375cc7ec12390d428d160369032f9192e0c9b064d03c191e2689b3052b229691434847a0ae0049e848da1239199486a1067b8339d1cce8dba03770127912ac092e4465014511ace868c06b783698bc8c63c11a2c0d6e0369178f867b863a815968a92054d8604c783433291c248e1746d7836e80e6007210673a17445e345cd42f1426cc52b4637477fc35b855b442e8c6d460f8c6c413a8c6cc1ab8beb460fc5e3c1005091c98b44bffa1b681b6606f803808382c1c8e18c3454f812791bae8daf06e3022dd08b8845004ff05bb8415c630130fa6262252631da178e8a1a02de03c4d30180f0644d981391139c8a5642ff018282fb43bfd2fb6118d02de03c4d30180f064c51062a41596853e279f048e4709238591b5e0db706eb8372880fc12391524054e024f2375d1b5e0dc6045ba1128305c27ce0802848e45e3a2b2d28100e124385238591b5e06da06db836b81bae0722037c03728093c88b7422e2227c1056883b041d04534139e851c45fd05f6829f015100efc8c4e063ba51bc2774452855b41239178e8cca42a20264830b88a9f02a802a6c093c8dd746ed21bb91b5e06da06dd037b80e04070107238399c229a0a1b0673a17d91926146a178e8acb4a04038490e148daf036d01c000e4406f8027224534139e89b302fb2286c17f4146a123686d2494923458119459da19ee339e30822f1e0d280d530270086f837c0391ca8b42648b99c1708bf341005116e96ff0228082b854f8114815969730116f068419cf0dd74377236bc1b74071e0733982a8357234580da40c9a197d15b4199517d542a201b6880bc2a38673c2858bec4366863bc1cc82ac243da132620ae091c8dae46d9a36bc0db40e12087b2254c565c377c255434581b3406d208e90c76835a0326c52341239199489530547856d42f04327c2e9e86d2468b01ad0152c291a08a412d2119e20ae11a4246a1326139215fe09bb022a085a824721b901bb457ce08a4127a15968a8b19cf082b4235091a864385f792fdc32fe17661a121a3606ce062f0c76865fa14591b4c868c1acf04014247222dd08b884500229159182d20788824622469080288b7422e22148107420ae0a620c8702a00a2a835121a301abc5f5a2f5017b92fa50c5f2195054404c910318224045c824725f04093c8dd746ed236bc0db40dc60374036cc0802845c445ba11441056883a05c3891a824722e1c2ce615ab4bd6a253c1b94950d178d048e480421cc10e648e6746d781b681b740dc606d981bb8093c8401445ba117108a2088a105717a105c3822980bb4178d0ad5a11a8ba341005201087304399236bc0db406e806d982e1c0918891a447510878200a1231123488ea206f0531053f832f919f62ada091c8cca425801544091886e846e9a36bc0db40730071f8339d0ba217822cd21b4a18142f6a080086d246d3a1b511a2c0d1b068f175883452347d1a2c0690035e036681b2c0b07463ba2fc85ed413684e741088415c2f1d19948c6a03108311817b605f007b5226cc0a0086fe46d795f184db05f682bc0b0a82472236c12be0a4a44cf0a06834501a841a6606be0206243102a7c0b0a442708af852f8327c65f422dd0a0490f31b8d16ff44458371d218413da080288b746e3236bc1b5c0de20415a23a825a41239223a86da06e981231096204b002f122b2d0e428dba1c2f114d04e7a5cb44f5438591b6e372a193e16ca0bf817da0962178a178e8b0f460b0b12891a9179848da1b491a2c06a106ab01ab8125c84e8044b8317c4fb41005091c97090415a264c2e20049e46eba36bc0dd006fc048d220e84f5c1518112408cf04f7224691bf48db21ba5048e46d7236cd1b5e06da037401c781bb4091a4b350bc68445845c848d244b487b433291bae86ec46d7836c81c24071e038402b2d0bc48d070aa504e448a689be86d90def841d84e48247236b91b668daf036d037181bb4045c4447049e8247233291b6692db436d017601bb40732087b2558424f4573c20041001086859f20d0c0c9f065f21b491a2c06b0035a0285c523436bc1bae546a1236853a03e221a1855b411c8193e090e4a918cbe83742374d1bac8daf036d036e80e440730071f8397cb24c10011236868a0350858b4206438790e20871146d781b681b6e07220398038fc1cbc592611bc054a0a4506a146a3234581a360d5206c9858f8271449b424f4189827743c49186e040145e3a2618130e0f124273217181bdc86f846f9236bc0db40db70398038fc21ec8e5e2ccf0604135f0d0b156d0d17434606a883452347d1a2c069006cd036581a1644a60d30962c468b018908a4444e827142d28b0a42b782c9410c0206410010818886f43452345869341a84497431ec0c7c291a091c8dae46d9a36bc0db406e806ed043d91234894f093d1137148d0bc64ad905e2850901428795c1a291a348d16068d834ec1a8c48b6093c85d82ac3068a468b036681a1645b21ad4148a08008d924365236590d180d1e0348035a80d640d1f2c9916410801040c450b811c029142f1d0b8c0bc642f1256c9185e0c330bed06480bed068a0a97840c86250bda861316158348036585ed442e836442b2d1c248e1646d7836dc2b2a0dca08b906aa4afc090e85f90302c5ed418500c242f6a112c24ba1a6c869006cf96118200a2f1d130c098709c912930d430bc74665232a80cac0ce742fb21cc90db4391e19948dae46d9a36bc0db40734039913d086150bda862701108258e2c9a1a1631de0db41cca0e60339e171e05c61ddf07320673a38fca63c2858565c346820641ab881ac5584255434586d5c36bc6f7426cc4ffc37181bdc08b744e721128133c40d6297c339e08dc1032091c912619950d1e1a7f0aee08190e1646db83728ae5c127908a422de1bdc0e4a030e09ce8aea81f190b8457622a1a372a111c099209e9088f0b290c6a058b0313818ae1227067b24674255e864208c68237c197e86d244af234586a544179161e86da0e210b770ae0a219c10be117c491a93bf843302178277e9235081908a7116f0e12470b2385d1b5e0db706dd0375c1b94072120b314fb1e7f0cca46eba1bb91b5e0dba070901c781cce0acb42f122a2c0bb0339e225e178a11ac56b2199486644663a33c80d04339e129424ba170e091a4896905e87ff836691b368d160346035f81a9c0d5b036081b181626059142c82434415b60b9f44c7903384cb85f686dd07248a9b882b8200a12391b5c0dd70415a222824f410050db00e060415a20ec107428ce08a222de09bc0aff10b50a16116f04014247211711b8c8dc746e5236bc1b640db706d70375c1bc4073006ef838580e40082b4804055bc093c854e04759240824723329119e156744a98175015968a9e19cf0cca425521785151e447a13360ae7084305d419cf048e422902a6c093c8a8a159708a71e7d040145e3a31a81b660dd3037c0381c1c96082b44cb0234c139e914d0272212290c388a4e05fd0a3785c390ed8200a123908c00461048b228581ba686da0372045c848da25bc096c24ba21f622de14de43b60dd08daf0e09048e46d7236cd1b5e06da06e310208850848c8a948400820021ab80d900bda485f030fc24dc27da1876061e18e504e2468d8d53866914fb86d521a40350412391b6692db436d017681bb410f642e9049e82be05f688960c7782d20c7784e7a4534186c17da0b840572161f064e065f22d7d210a1b4a1b6e1c821c3c2c3e136e099709c905a218ed0baf05bf02bdc2564417a080287304399236bc0db40dc606d981171088c20ae0800891b4a5a212e015540aae04b5852f429d088130439810e81d3614ec42f211b8894b234580da44a62186417da231a86a14351235191a8e8d1603460346c1a3c0d9a0369034bc1abc0d930356032f9197e91700200249b11876064c062f8425917b4880f0860827d90b44226e0bc48bb2093d10f64879051c85d985e28247233290a9c0a9e024f2339d0ddc8dba1ccf0daf0e6104004260013040e74080e091ea46350c6010d00d4504004a5721010101c0bce05e994128a438525429381482430f030fc17940bcf0639250cd1b3486ce468b0346c1a7c090e4487a1190a1441001100c080b097d050490c5c1144230f0400448da30ec29048873021d02018101612fa0a092461d0da48d1602a61296820022028101e05e605e913c7820024644121c890f4a3a2119025f414334317048d40818884f02140193093fc510528b6146e24d904f04639241fc6adc100112368aa6092c8489c24161262049724b7809d084ac02062275c106e12d4062f82f6918e492930d9112b10a28233b813b4119246ab234581ad606d20543a289865fc246d287a8d16035081ab80d900dab049722f69217c0a9702560256c13ee8c0f0d01142c4a1e050f51a2c50ca1adc45f619dc1432468b01b400da40cbf4513017e06454212c2064507c9dfc246d0d421428449721790095846e2123692590497212b08d2c246d0d4206ae0364024b9217c0a9724450400440b128c820022038101e0668020022f6923220d92448721a30109e084b06af103582002246d278e84c0026081ce827e8891e09fc81530a0041c091c0c8daf06d90375c0e600e1308569244855b235b91a2c0d2e035704a6d16944c3e12368aa602508243d27b034ee123693e6065fa1b491b548d16034801a840d5c06a0049722439152e04ac13e7091b49ee8243d1a768d16035081ab8125c8a9727ad13ca09e7a2a98144c13d5468b01ab818be13ea1ad60d9a0543a317c189c31ca19ec339e0a980c5f055b213e9234035ba0cec0c8709c288ce82002246d278088130439810e81d3646e2276e0400420621a2922f28d16061d818781b3431ca123687cc099524e4919961313468b0353c1aac06ae02a60317c27300ab64250829fc0a8212920487a13a0197c869e469fa13e91936068c068f013611a9c06aa026404e286b7a1ae10d180d1b0368834f8988c246d26f88676064384e14119c090f469da34f91a2c0d1b035081ae09bf4246d1a6e869c468b01a300d420d6f049722a5c55b4153018be135e09490243d197c8d3b434f234f91a7e8c9b068b01a301a360d1e06a7835580d5c06b6035c01b380d540ab646392464809f484d84271231380a242a1e26ac8d1606b5835b81b340ab6463922898995c246d0d420d4f06ab01ab8125c93420936231c9241086ce4256023781a36103544fb213611aa604e844eb84e2848da4cd0156c86b8468d834f81aa60da70487232f9095811b644fb243002714246d144c119204fb212b0121c869e434601ad8189c2a1e12368cbf43692369d1b549292468b0346c0d2006a106ab01ab80d7006ce03500243922fe092e454b812b0156c8c5f08c98c72869d81b40121e88ca19151304484b2246d0d9c8d9f468d81a401a7c0d360487a128022c4246d212c8d9a46cfa34580d2006a1069b10bc8200242f42064179017940bcb02f302f3825180cd208c3045e4121c890f4971a10011236880b096f2128425c80cbf46d3a346c0d7045fe0bf049b20800891b4206221cc087446e20800880b023712af86d7236cd1b5e06da038f01cc884dc11102c944b11257c0cbe462f831c91b3486ce468b0346c1a9e06ae06a9813888db411610d82868c1a650400465fa4aed1b548836034812a986d3a346c0d9c45c2197e8bf746d321a306cbc1a406cfc2cf9116e925d0e2d10b10bc3127a0b7105f806251261848da4674497416900c480b0b48958c778350090f82d202c2d20e48d7a434606c186d7236cd1b5e06da06ef043c508d80a8a095509f3427d218c044dc317c230e46d20d5c06c8085f09f6868b0d9a8369236a91a2c0690035081a80942410011236840a045d811780ed40eda245d04710b61118d121f05fa05f9032fd228631de197c8c12436923458366436c86e741b6871d4146029641144415c100115e4042805ed224390d908d161a7708cb191510e30dc9042609f5093e125d054c062f831c91b348d9e468b034780d420d7208c68ab6892c0d56865fa13a10da48d161aad0daf1b8d0c9b065f244e087141a851a2c0d9a22d90c7248a18cbf846f092e8200a1239248a8daf06e301171116e8446045301144093c882b46ed21b686d9c490c24744020565c375c1bc4049e42ed0229825a42778543c2aa812d6118d435121a301a5e0d5e044d903688c4868a863d03b68197e917c4369234583454464424344634487419303404256855b4103108dc24ba181432fa244a0c5a18e506ce468d8369c8c3c12b04fb4103111be0464125d04004643017e00bf40bf603220482c22f812084905010310850058446bda1af91a360d1e036701b508fbc47e834541001080447f623f28d16035084634121c8d3e43502346c0d2006ce06d511f788f1047ac23ec8d1606cd01b4823a431ca123686a106bb04634125c895a046f82ad90d708d1b06bd919684b701190121e8d3e468d81ae00d9c0ab6467f0c72848da2ab823b284a104a30243d0838869e4346069288e3831c918ee8b4608e8a34580da4067c197d091b4350835d8125c88df033e02bd8197c858448b106d48200236691b3686ce468b01a301a360d5606ad81ad81a7c09d20543a243d1066277a0a980c5f23691034464d84d884fb21ab91abc8d160346036680da40d920639232fd0bf02f6a0b38165208900dc608b9088f093d054c062f831c913ec8d9a468b06ae831802d1863b41a851a8c8d16068d836680da40d9322e50b0b42c222d1857b427d913b413a2230c86a04348036a88c3c246d12dc096b125d06a1468b01b480c9832fa1a7691464350245bd0d2005f806d50cbf848da12840a982ada0800885f0433840c83452347d1a2c069006cd01b481b2c0cbf45ed217e08b6434f91a3606ce062f8c72868d8d9385e3a43310c624506178e8bff22b70400442d810c42064347835f412e01696086a063ba243922801b3a0c0233da1056885613ff04014633816810d08885705b505808272227fd13c4274e18a4099a13d70bc744e7a305c27241ae11a36369e0d902f6a13a6140217b48d160d910c7248940da783270bda83070684868d8d3e825c021a8169622be0ee88c9f0ef10d1e0d550d160da506d2468b06b483050a5a8665231a8866c1c805e341b681bb4127a12be22ce178c8ba6223d06da1ba70b0a43672346c6bdc42505ed4346c367441f424f412791bae86ee46d7836e80e3c0e6702f122ecc673c123919948dda0385038fc0e6410f6424f2178912ce0bb60565a19e8673c123908b88dc646e5236bc1b6e0dd7039010f88247233291b8c8dca46d7836dc1bae073003900127919ce8bb60bc504e813ed06da0dc906da1c7f0bb619cf049e44b305e2871f81cc820102f1a1b5e1bfa0db4381e091c86e406ed0407845b41005178e8986039e01d600f0c0f1a050b0417909c886da0df10a93052f0a4785b5a1c791b5e38de091c90aa0663212791cb488a605db811e80a9c097306d78378825a42b682c841a301abc13ea1b5e1c7a0cf0315a176606310b41054c09f50bda457b2422c6c941001200a246e0800842e210d0db21bf50c4e09d104ec09d10db21c0d061e217110ba0d1510a3125d06a1468b0366884b418b85ed4246d1ffe0f7b07df092e87e5a2dcc7d9c176824f42ebc2f141768174e127a091c84ba025e049e86eba37691b5e06da072d0391c21321992096c0897115f06e846e9a36bc0db40730071f840202f14323c2fb42f1d0c3406180bed0d0b062f8c7683120c778200236491b2c868c0348036281a3e10830819068c1aef048c448d223bc08d420ae086410321a2c1b12106611120800857802d82211c58541a306cdc13a027d436bc6ebc2f6908188d9643480d1f8200a2f1d13740c170415a20f84e7c189058f4253c5e3430c84e7436bc0db40dae06e9820ad11de12320c482f6a08028db306e9820ad11dc12320dc80dda071f9059881ea1b680dc80dda071f81cc82010045c445ba12390bc48bc644b30254824f43458360412390a8809920818a1b681bb40df606fd81c280e6404ea0804013d11596888e02a7049e86d78dae82ff04e4853301858271410051b660dd302462246911dc08d310570a0a13e7054c062f89f783130150827841005178e8db3037c01c041c0e0e4702722273d182e05f645fd014710a3488d3050da26dc415c3768116e88a6093d049e444f882b85c903de80fc00fc72011048e4665237680de0070a03990402015968a9f02a80127919ce888e02340175025544004665422c913f413d20818892e468d2346c6a34343c1a24339e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20671 24766 == neg 32 ||| neg 38 ||| pos 42 ||| neg 49 ||| neg 56 ||| neg 61 ||| neg 63 ||| pos 68 ||| neg 72 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| neg 38 ||| pos 42 ||| neg 49 ||| neg 56 ||| neg 61 ||| neg 63 ||| pos 68 ||| neg 72 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20671 24766 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩, ⟨(sz.holeEC 0 (by decide)), ⟨(sz.holeEC 1 (by decide)), (sz.holeEC 11 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 12 (by decide)), ⟨(sz.holeEC 18 (by decide)), (sz.holeEC 19 (by decide))⟩⟩, ⟨(sz.scInitC), ⟨(sz.scIncC 1 1 (by decide)), (sz.scPropC 2 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 3 1 (by decide)), ⟨(sz.scPropC 4 1 (by decide)), (sz.scPropC 5 1 (by decide))⟩⟩, ⟨(sz.scPropC 6 1 (by decide)), ⟨(sz.scPropC 7 1 (by decide)), (sz.scPropC 8 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 9 1 (by decide)), ⟨(sz.scPropC 10 1 (by decide)), (sz.scIncC 11 2 (by decide))⟩⟩, ⟨(sz.scIncC 12 3 (by decide)), ⟨(sz.scPropC 13 3 (by decide)), (sz.scPropC 14 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 15 3 (by decide)), ⟨(sz.scPropC 16 3 (by decide)), (sz.scPropC 17 3 (by decide))⟩⟩, ⟨(sz.scIncC 18 4 (by decide)), ⟨(sz.scCapC 19 (by decide)), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| neg 38 ||| pos 42 ||| neg 49 ||| neg 56 ||| neg 61 ||| neg 63 ||| pos 68 ||| neg 72 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106)) (b32 : f 32 = true) (b38 : f 38 = true) (b42 : f 42 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b61 : f 61 = true) (b63 : f 63 = true) (b68 : f 68 = false) (b72 : f 72 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = true) (b104 : f 104 = false) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 77, 84, 99, 113, 123, 127, 136, 145, 169, 193, 207, 208, 213] := by
    by_contra hno
    have : (neg 32 ||| neg 38 ||| pos 42 ||| neg 49 ||| neg 56 ||| neg 61 ||| neg 63 ||| pos 68 ||| neg 72 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 127/2=63 by decide, show 127%2=1 by decide] at ek; simp [b63] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 208/2=104 by decide, show 208%2=0 by decide] at ek; simp [b104] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b63 : CertH5.Sinz.extAssign p w 63 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (63 : Nat) = CertH5.slot 62 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (62, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 62 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b104 : CertH5.Sinz.extAssign p w 104 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (104 : Nat) = CertH5.slot 39 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (39, false, false) (by decide)).mp ⟨i, (coord (q i) 39 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b38 b42 b49 b56 b61 b63 b68 b72 b84 b96 b103 b104 b106
