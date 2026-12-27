import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))))) (.fork (.fork (.fork (.fork (leaf 10939834499) (leaf 10939850883)) (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651)))) (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))))) (.fork (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011)))) (.fork (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))))) (.fork (.fork (.fork (.fork (.fork (leaf 78582687194285503361908741) (leaf 90718904295555)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427)))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))) (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))))) (.fork (.fork (.fork (.fork (leaf 79187223900077411688054791) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541129293831))))) (.fork (.fork (.fork (leaf 40133315338247) (leaf 40134925950983)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 40134925950981)))) (.fork (.fork (leaf 40134926016521) (.fork (leaf 79790579942186610048679940) (leaf 79791760533807327459983364))) (.fork (leaf 79791760605869320014209030) (.fork (leaf 84122371432583) (leaf 92918464454791)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110510650499207) (leaf 92919001325703)) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581)))) (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941))))) (.fork (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))))) (.fork (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941)))) (.fork (.fork (leaf 24740152582149) (leaf 42332338626565)) (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 80999653353768227677749252))))) (.fork (.fork (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612)) (.fork (leaf 81000834017453136398098442) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)))) (.fork (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253))) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 95118293049477))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311)))) (.fork (.fork (leaf 25840603766799) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044590043146) (leaf 81605370723245044522893318))))) (.fork (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175)))) (.fork (.fork (leaf 113811198713999) (.fork (leaf 113810124955783) (leaf 113811198697607))) (.fork (leaf 1187857) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 120899075936032527735685256)) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)))) (.fork (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 1220629)))) (.fork (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 46732801122309))) (.fork (leaf 83417800140907063963435012) (.fork (leaf 86321931657349) (leaf 99516339658901))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99516071190661) (leaf 122109330011298504329281668)) (.fork (leaf 1237015) (.fork (leaf 47830836371463) (leaf 47832447049751)))) (.fork (.fork (leaf 47832446984199) (leaf 84022336846697872777953286)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))))) (.fork (.fork (.fork (leaf 100615582834823) (leaf 100615985488007)) (.fork (leaf 118209782210711) (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718)))) (.fork (.fork (leaf 119307280507029) (leaf 119307280507017)) (.fork (leaf 119307280490633) (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548)))))) (.fork (.fork (.fork (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 2080612379) (leaf 1946378259)) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219))))) (.fork (.fork (.fork (leaf 2080595987) (leaf 2080595979)) (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 1812094987)))) (.fork (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171))) (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10671595675) (leaf 10537361547)) (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 12550660251)))) (.fork (.fork (leaf 10403078283) (leaf 12550627475)) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 33537051025421)))) (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389)))))) (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))) (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771))))) (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663))) (.fork (leaf 53330676293661) (.fork (leaf 53330676293649) (leaf 106113677910169)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106113677910161) (leaf 106113677893785)) (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 88255274378863047984037892)))))) (.fork (.fork (.fork (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 125906229502117))))) (.fork (.fork (.fork (leaf 125905692565637) (leaf 126945623585573977877397636)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (leaf 56627600613383) (.fork (leaf 56628003266567) (leaf 88859811084653856798556166))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 127005338427527) (leaf 127548389367904913555996806))))) (.fork (.fork (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 22542605918217)))) (.fork (.fork (leaf 31338833158153) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))))) (.fork (.fork (.fork (.fork (leaf 101716168335525) (leaf 128104447402149)) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)))) (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702949702855835786))))) (.fork (.fork (.fork (leaf 1417261) (leaf 59927477723179)) (.fork (leaf 59927477723173) (.fork (leaf 59926403915789) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))) (.fork (leaf 95119232770189) (.fork (leaf 130303739125925) (leaf 103915460059277)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103915460010125) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 61026049810471) (leaf 61027123585063))))) (.fork (.fork (.fork (leaf 61026049777679) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (leaf 96218744414351)) (.fork (leaf 105015105904783) (.fork (leaf 131404458746027) (leaf 105015105872015)))))) (.fork (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 1450033) (leaf 62126769446959)) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929))))) (.fork (.fork (.fork (leaf 106114751783085) (leaf 106114751783081)) (.fork (leaf 106114751783057) (.fork (leaf 106114751766697) (leaf 106114751766673)))) (.fork (.fork (leaf 106114751733905) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29140480991253) (leaf 64324987412517)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702859460787) (leaf 134702859460757))))) (.fork (.fork (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 1499191) (leaf 34638307581975)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))))) (.fork (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (.fork (leaf 135802505322675) (leaf 135802505322663)))) (.fork (.fork (leaf 135802505322647) (leaf 135801968320663)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))))) (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 66524816023593) (leaf 94300641405253634983526424))) (.fork (leaf 136902151184567) (.fork (leaf 106115288703129) (leaf 136902151184565)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))))) (.fork (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589)))))) (.fork (.fork (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 1564735)))) (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))))) (.fork (.fork (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362592305) (leaf 4362592289)) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))) (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 4362477601) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))))) (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217)))) (.fork (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))) (.fork (leaf 12953526433) (.fork (leaf 12953460897) (leaf 17248559281)))))) (.fork (.fork (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))))) (.fork (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213)))) (.fork (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55531042086981))) (.fork (leaf 46734412128261) (.fork (leaf 97926681079912863791333380) (leaf 117111747322053))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125907571875973) (.fork (leaf 125907840311429) (leaf 136617030286623793684693124)))) (.fork (.fork (leaf 136617030286625992707948676) (leaf 1630279)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 98531217785703672605851654))))) (.fork (.fork (.fork (leaf 118211393167559) (leaf 127007486189767)) (.fork (leaf 113812943986823) (.fork (leaf 127007083520135) (leaf 127007486173319)))) (.fork (.fork (leaf 137221566992414602499211398) (leaf 137221566992417901034094726)) (.fork (leaf 1646665) (.fork (leaf 40136939708425) (leaf 99135754527527676485877828)))))) (.fork (.fork (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 119310502125765)))) (.fork (.fork (leaf 119311039013063) (leaf 128107132035271)) (.fork (leaf 119310502125705) (.fork (leaf 119311039013061) (leaf 119310502109321))))) (.fork (.fork (.fork (leaf 128107668971721) (leaf 128107668906121)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)))) (.fork (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 138430640403999518663131274))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 59929625468997)) (.fork (leaf 59929625468941) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)))) (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 130305886871749) (leaf 121510062301381))))) (.fork (.fork (.fork (leaf 130306155323533) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452)))) (.fork (.fork (leaf 139035177109791426989293708) (.fork (leaf 122609573945543) (leaf 131405666967751))) (.fork (leaf 131406606508239) (.fork (leaf 122609439695047) (leaf 139639713752531290929283214)))))) (.fork (.fork (.fork (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158)) (.fork (leaf 1712209) (.fork (leaf 62128917192781) (leaf 62128917192777)))) (.fork (.fork (leaf 62128917192721) (leaf 114912858317001)) (.fork (leaf 114912858316945) (.fork (leaf 114912858284177) (leaf 114912724066449))))) (.fork (.fork (.fork (leaf 140244250521373594172883144) (leaf 140848787191137255437123730)) (.fork (leaf 1744981) (.fork (leaf 51132995625029) (leaf 51132995624981)))) (.fork (.fork (leaf 64327135158341) (.fork (leaf 46734814781461) (leaf 51132995510293))) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 1761367) (leaf 52232641470535)))) (.fork (.fork (leaf 65427317907539) (leaf 52232641470487)) (.fork (leaf 65426781003847) (.fork (leaf 47834326425623) (leaf 65427317907527))))) (.fork (.fork (.fork (leaf 52232641372183) (leaf 65427317907479)) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)))) (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 135804116066455) (.fork (leaf 142057860602721072089546950) (leaf 136903762043081)))))) (.fork (.fork (.fork (.fork (leaf 119311441666201) (leaf 136903762043033)) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136903761928345)))) (.fork (.fork (leaf 142661511833270045606740120) (leaf 1794139)) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811))))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407790235) (leaf 1810525)))) (.fork (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837))) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053652125) (leaf 143871470702081848601378972)) (.fork (leaf 1826911) (.fork (leaf 69825498701911) (leaf 53332690001951)))) (.fork (.fork (leaf 69825498701855) (leaf 140202699579599)) (.fork (leaf 122609976598687) (.fork (leaf 140202699514015) (leaf 144476007398866557538582686))))) (.fork (.fork (.fork (leaf 1843297) (leaf 53332690051153)) (.fork (leaf 53332690051105) (.fork (leaf 53332555735073) (leaf 106390194929471084095537232)))) (.fork (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))) (.fork (leaf 106390194929469984315408416) (.fork (leaf 98) (leaf 226)))))) (.fork (.fork (.fork (.fork (leaf 6913040483) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7718363235)))) (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))))) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789603)))) (.fork (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331))) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107)))) (.fork (.fork (leaf 57731139264581) (leaf 57731139264549)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101))))) (.fork (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 130307766132963) (.fork (leaf 128108474425541) (leaf 128108474425509)))) (.fork (.fork (leaf 134705544192197) (leaf 134705544192165)) (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455)))))) (.fork (.fork (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 131407143526567)))) (.fork (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66528037642343))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497)))) (.fork (.fork (leaf 66528037642313) (leaf 62129453998121)) (.fork (leaf 108807751456828358694338600) (.fork (leaf 136904835915977) (leaf 136904835915945))))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185)))) (.fork (.fork (leaf 147497805479605312215908520) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))))) (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 68727060930661)) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637)))) (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104127590573) (leaf 130307497500845))))) (.fork (.fork (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897071)))) (.fork (.fork (leaf 69826572574767) (.fork (leaf 110621361574202983892762670) (leaf 140203773452495))) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 149311710749391465442230446)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856913489) (.fork (leaf 62129722695761) (leaf 111225898279995991999184976)))) (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771))))) (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727329300565) (leaf 68727329169461)))))) (.fork (.fork (.fork (.fork (leaf 64328208916533) (leaf 112434676557187077582389300)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205941) (leaf 139104664461493)) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69826975162455))))) (.fork (.fork (.fork (leaf 69826975162423) (leaf 69826975031351)) (.fork (leaf 65427854778423) (.fork (leaf 113039213253971786519593014) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672183) (.fork (leaf 136905775440055) (leaf 2039929))) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905775554793) (leaf 136905775554777)) (.fork (leaf 136905775456473) (.fork (leaf 141303956283625) (leaf 136905641238745)))) (.fork (.fork (leaf 141303956185305) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624))))) (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731)))) (.fork (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833403))) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 935920755438411884356153589818)))))) (.fork (.fork (.fork (.fork (leaf 17114833147) (leaf 16980599019)) (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 16846315739)))) (.fork (.fork (leaf 16846315707) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))) (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732019293)) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067180221))) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423)))) (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824383))))) (.fork (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 141304358969537) (.fork (leaf 141304224751809) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717)))) (.fork (.fork (leaf 4210951) (leaf 4227337)) (.fork (leaf 4276489) (.fork (leaf 4227341) (leaf 4243725))))) (.fork (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4292879) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260119) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127))))) (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4276519)))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4358441) (leaf 4210987)))))) (.fork (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (leaf 4292911)) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))))) (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535)))) (.fork (.fork (leaf 4227385) (.fork (leaf 4276537) (leaf 4325689))) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4211007)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260159) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4358465) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167))))) (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4211019) (leaf 4243787)) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405)))))) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4211031) (leaf 4260183)))) (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))))) (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))) (.fork (.fork (leaf 4211047) (.fork (leaf 4227433) (leaf 4227437))) (.fork (leaf 4243821) (.fork (leaf 4292973) (leaf 4211055))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 4292975)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))) (.fork (.fork (leaf 4309361) (leaf 4358513)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))))) (.fork (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4276601) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071)))))) (.fork (.fork (.fork (.fork (leaf 4260223) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4424069) (leaf 4440453)) (.fork (leaf 4473221) (.fork (leaf 4407687) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4407703)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456855) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105)))))) (.fork (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))) (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))))) (.fork (.fork (.fork (leaf 4555181) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4407731) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4407735) (leaf 4456887))) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4424129))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4424133) (leaf 4440517)))) (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))))) (.fork (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4407755) (.fork (leaf 4440523) (leaf 4489675)))) (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4538829) (.fork (leaf 4407759) (leaf 4456911)))))) (.fork (.fork (.fork (.fork (leaf 4424145) (leaf 4456913)) (.fork (leaf 4489681) (.fork (leaf 4473299) (leaf 4456919)))) (.fork (.fork (leaf 4424153) (leaf 4473305)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775))))) (.fork (.fork (.fork (leaf 4456927) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (leaf 4424165) (.fork (leaf 4440549) (leaf 4407783))) (.fork (leaf 4456935) (.fork (leaf 4424169) (leaf 4456937)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424181)))) (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))))) (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4440573)))) (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))))) (.fork (.fork (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))) (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))))) (.fork (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 745483) (leaf 1794059)) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 1925131))))) (.fork (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739))) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))))) (.fork (.fork (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523)))) (.fork (.fork (leaf 12080799796) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))))) (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643)))) (.fork (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))) (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 745491))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 1925139) (leaf 1925267)))) (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072))))) (.fork (.fork (.fork (leaf 10939990040) (leaf 92369177608216)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))) (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))))) (.fork (.fork (.fork (.fork (leaf 112160387203096) (leaf 113259898847256)) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 15771828248)))) (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11677319203))))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995)))) (.fork (.fork (leaf 13825761358) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))))) (.fork (.fork (.fork (leaf 1925155) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (.fork (leaf 95668786282536) (leaf 98967321215016))) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))))) (.fork (.fork (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 113260972589096)))) (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 15771959336) (.fork (leaf 11275231272) (leaf 16308830248))))) (.fork (.fork (.fork (leaf 100067235512366) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 113261375242286))) (.fork (leaf 11677687854) (.fork (leaf 14698266670) (leaf 15772008494)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11677884462) (leaf 16308879406)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180)))) (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 113261777895476))))) (.fork (.fork (.fork (leaf 12080341044) (leaf 14698315828)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12214296630)))) (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 113261912113206)))))) (.fork (.fork (.fork (.fork (leaf 12214558774) (leaf 14698332214)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923)))) (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))))) (.fork (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 1794107)))) (.fork (.fork (leaf 1531995) (.fork (leaf 1925179) (leaf 1925307))) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990843) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))))) (.fork (.fork (.fork (leaf 1794243) (leaf 1925187)) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 112163608428616))) (.fork (leaf 113263120072776) (.fork (leaf 13422518344) (leaf 14698479688)))))) (.fork (.fork (.fork (.fork (leaf 15772221512) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 113263388508236) (leaf 13690953804)))) (.fork (.fork (leaf 14698512460) (leaf 15772254284)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 13825171534))))) (.fork (.fork (.fork (leaf 14698528846) (leaf 15772270670)) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 1925211)))) (.fork (.fork (leaf 1925339) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 1925235))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e5d11f485d7a76333fc90bde4ac663df615fb053d835ec18f616fb06638339c188e0801060087ef43d1608cb0555879ac15d60b81046087d0443a20cb10b1c829e43cb20c030fc18330c15861fd90f2282d8415aa0a091a0848fa610020c011f348f5a413161e8b05c08230413ea164d064d82a6c17161f8b0f2587d2c16b60bbd04ee8237c15a217d110048cda43df615fb053d835ec18f60c47172487d0266d33ef106b848da63f0e0a789eb4c226c3bb60a3b0b268a1c419ea1ef510b4c2d8c3c253e6984008236c3db6098b05258226c189622698b26827d417012c69853d8339c5c51246984008a6a411820b810f458312c13160a4b044d828ec3db62da905898e12453a12da98f368ddc42ebe165919804a6a618021fbd1dc487bec2bf60a7b06bd831ec19ce0c470f9387d0456520a6d0f3682b7c2ebe0a8d19808b8a43d9a097905c18eca616720c029594c30043f7a3a290baf8cc0449a22e2904bc8358416721ecd05c18300a5c531fbd0b518228c18053a29840085ef4779232c90589828ec3c76098b0fc587a2c15360b811fe4c5934149a15f513e4c2c3411f93bc984008236c3db6098b0525829ac11361ddb051d8312c2c9a171305c087f042dea15f50ee08ab263df20b629964c20042f7a1fbd1c248226c19360a9b04c582e2c3f161e8b0465879ac3c961f4b0f1d82e0443a2171304fa8d92411fa1f830f718300c19de1e831724c58e414f136498bde87ef414061f030b318298c18060ad10b618864414f13849840085ef42c9a0a4d14c48250c170215f5047e4ee266ee2348895c4c5ef416da09b1046f833bc14c61ee3047e4e62616da348094c4c5ef43d160c4b04c58292c11360a3b0f6d829341626171304a185c0c11f9348984008bbc47fe231d104b8893442ebe290904fa82e043d160c4b04c58292c11360a3b0f6d8942650e20b129c84c28ec1625290984008593411360c9b04c582e2c3d16099b0f258216c170231d106388594440120a791404c2b7c179a36909004c5a6443213ff1860082b6414c2163904b8833bc49a2175f18f885934113625f184c58232c3cd62d5098f8c33d411be3ef185b682b7a5de30c010fa0831ec2cf6097b0bbd829ec3cf60d7b0fbd8301c3f0e0b2704038349c2e0e1ee719b84ddc614da166d056f8d20411bd337184008e6c417021e8b06c58312c13160b8b05258226c1476096b0f6d82c4c2e2637b1056c8a1c42ebe085d1268835c4546209709438c5ef42c9a0a4d0f7a8250c11f937b18bde87ef412f20a790f418300c3f0608a3047e8e9842ebd39b18fde8eac45d620a791f58c7a0c5c812eb18fde831e42d8629809d58c35e412f21699056c8ccc41ae20c7105188fcc449a2175f1058c27d42c993f31844d8262c3cd60c8506778acc613620ade9998c59447262175f04fa859344c620c9a9c98c217440623c3104c5879ac546236319268825c24c630b8b0f258864254630a3116188321419dd3c318b258864258631e490b58828e43d1208a90bd485e2240631fbd047a82fd411be1f6d1a4087b343b860d8c91e8c20042f862f1105c0823046aa229d18f2e85d7a63a30ab1056f4874618021efb0afd8a34414f60d7b06a2831ec188e0cef0fa08d3462c7209789268c5db415bd38d184ee87af251a30c010f7d857ec14f60d7b063d8311c3e8209790b1c82b6419de2d518698832126aa317bd0f368208c2c4608fd046d8336c15b6098b05c587e2c2c961f9b0665825ac173609f505e682b7c1a62369106bc825e42d320ad910c8859447b22339186778351419093d918600826c42c720c710fa08a6463df63191853d831ea432308210ef88ba4614b2161e9b48c30043f0e0c47053d835ec18f615fb0fa082ac412e20c7105b68594411be3f1184ee878b25e2317bd0f4585e2c1896098b0fc58292c1136162b0f6d879746b022ca10b11823f2422317bd0fe18288c11f936118f24827442e420c710bf885ac411513c11856c828e468230ba50f4f4904618021e490fc38311c148e0a7b06bd82dec18f60d070afd8781c6c823de18624829243e8217f104e88a786115231e18674831c243c31e7b067d85c825dc31699052c828942c3d3ae18b24832cc16ba175d0ade4f386100217bd0448832445c0217451c508918417021e8b0bc58312c13161f8b0525822ac1356089b051d858ac3db62ca11550879b41a460b130b898a98474c317030b264a9862f7a08fd06a182ee42f7209e5062c49186100217bd0448832445c0238a105c087a2c2f160c4b04c587e2c1496089b051d858ac3db62ca10f368348c162617130b318aa8411fa3aa184a18293255431649065982ecc2f661fc89650c59242f7e175f0fe44e286100217bd0b3a879d43cbe0c3f1a008ed041316089a9590c30047c420a490b038781c1af60b7b0afd8229c1ae21e210ee64f88618020a210690898861ae235c10ee64a8863c920d7104b882f44116208a89a10c300457820c490b038781c1af60b7b0afd8229c12e216610ae64af0618020c6104b08f70612e215cd1ae0c57ec1af61f269ce0c7ef41946172306014870618021efb0603825c418c20c489d60c31ec12f60a7b06bd87bec180e17071260c3124149228c18f24835c412e217a90674822a26e831f6d04068773276831e6d06918313266830c010fde8fe0414f60c7b06838339c3e82364110a0c35e47c830aa31720c7c8c18053641860087924188e0a4706bd82dec2bf61e0706248292418c20b090638881062f5208a89fc0c3004180e1f870624835e414f21f230f308f60653021f4096c0c2dec148d35818f2e8ca041046175e94c0c7ef418f6177b053d87dec3f0e1ee71d40c35e455030aa306014ca063cba175f0f368b206161a0a4c9a40c30043c92097106b882ac43d623f018ae882f446e031f410454825ec56030d7b0b834cc063f7a1efb0afd829ec1af60ce70623835e414f216c30b518300a5c0308010b2485ebc10de096f05c087f247803178b1600c7e2c2c5534018400859243d160c2b05c082cfc3f91) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd851ec08833613a2338d14a6835e43f0e08470623829ec3cf60d7b0683833ec150e394d85338a6d2529b1fbd1a26829ec11f60c8705a38219c2c0a29b5054185c1c18062c4d86bd85b9a689b1e490fde8341c19ce08a90601831542d060c051b0887d1c1af60afa99c6c79243df609fb053d879ec1a0e174714c6c22a418aa0c0490c6c30043f7a29810fa08274418e22a8d8f7d857ec14f60d7b06738311c7501248d84ee82ef2711b0c010fde859643cb23f0d8fa08bc361806370d8bbd87dec3dcd3b0d8400830047b4a2af506a282cd4126a0cef1006859643cb20a590b0f8d4546b323e6505608f4545dc21f410475832c413162b19063885f4464f208de9006c30043c920813045e829e43f0e08470623829ec3cf60d7b063d85bec1a0e0cc7067d82a1c2bf60a6714da87d0419623bb4957aca754716a098b0f45893d259eb1efb1a7ac29ec19cd24f58400830043f7a31750b4c859643cb20a590b0f8d4546b320b8105608f4543e8231d1174a8300c3f062f9498bac30043c920813045e829e43f0e08470623829ec3cf60d7b063d85bec1a0e0cc7067d82a1c2bf60a6714da87d0463a23bb58638825c4486a1dd10be8822a411da0b090ed682d82536b0c010f248204c117a09d11b08831c41ae20d2104d885ac411da08a90f96831542cd138b586008792411d6095b0eed828ec1626171305718218c11f23fd5053c87e1c108e0c47053d879ec1af60c7b06838331c2e8e15fb121a8c7442d621f41045482744686b0c550682490d63c920c710f228774413aa08a89feac20042f7a16990b2c8796414b2161f1a8a8d6647cca0ac117708a1541a4929d586778fb5441a921d58bec8a7627dab1e4904e88596414f21f8704238311c14f61e7b06bd8341c3c8e17470afd87de45c4920d58400830042f7a1fbd1b7285a64542a1e59052c8587c6a2a35991f3282b043d823d150fa08c7447e2a2e9506018be54131608eb04ad8776c14762ee1069285c4c50ab0d35058182ef47f2b09dd05b14be562f7a08cb0f358236c11fa1f2310e88214c18e20d2505fc85f4419d608df05c5858ec7c712e958f248339c2dce0a7b06bd87bec17f60c070b83831c43ba208a9058485e242cba0c089f8ac5ef453b21ee30fa182c4c3f1a1e3b118ac7e2c15353d15988a87ef25a2b098b046d4d45618021fbd0f9087d04622b0c7b0bbd829ec3ef61f870f738b90412f12a158400830042f7a1fbd15c28598c1ac621e50f7c8e7943e420a010fa08a11411a2177b0ba587dec13161ee7046d8300c3f0608fc9cf2c20046b320cc11f32487962f7a0a6b16b2859aa6dcb0c01053c87e1c108e0c47053d879ec1af60c7b0b7d8341c2d0e1e4706738225c2e8e15fb053387d043ef231d106388a99412e12d6584c582e2c11b6163b047e82c4c1a8629d89f32c2004170215e11332c7a2c13160d4a9532c79243f7a0ab30409822f43ba217d10454823b416120b610f46856b4180609e90eea87cd42ee6176305024f69610020c010bde85f0c1046162304bc823f43f0e084706238236c15b61edb053d879ec1af6098b0fc58292c18f60d070f2385d1c2bf61f9b05cd8312c6a4a1f410f908d66417021ec114044d496724a165918924e49613a22b3106384c4963c921f7904e88b896180a0c71062a822a43d620ade9912c7be413f20d6304684b0962f7a30c50be18208c2c4608fd066d82e2c1996096b0b7588f14578b097919e2c9d64728923c5856c8e7143e42163906988ce42738b1fbd1ca28fd141af236c519ac833ba6d8b08010fde83514190a0d310f508796414b20c030b0f834e4708a1e9e9862c9be45b0920c59982832127e8b0c010f248339c2dce1ee7053d835ec3ef61efb060385c1c2ef63c449ca2c30043c921f8706238291c14f60d7b05bd831ec1a0e15fb0f038f1163e820c490524828845ff138458b7282e92508b0c010fde82d643d061f4104bc89e1618f63b85853d87e1a570b09f90b89859ac7b0b0b8b0b1d4b61618021fbd12088a814760a16590f2c829643e820c030b0f831ec14f60c0706248292414121ef11b7c82b641a721e9f0b7282e945dc20aeb04c5823aa760b21410fde4ac162d862a809982c34c41b4208a105264b41614120c489a82c792413a217f106388581419d20d85045487de43e0e0b7b06a34a81618021e49067385b9c3dce0a7b06bd87dec3df60c070b8385dec7bc12ff98bf88a7826ff30c010fde8301c140e1607053d879ec1af60c7b06838339c19f615fb0fa08300c2d0636109b7cc7c8c12f126f98f2487ef43e4227591bdc8bee41a8a0cef0b1c832c414f209790638879643ba20bf9173c829ec180e0c490584822a4160e17070f3d835ec158e16e705228330c18052e798f248341c198e3a7984548275410893279840082774177a095b06ad8262c17161e8b067582e043be22ee097dccc744437137b9860087ef43df615fb053d835ec19ce160706248798414f23eb104bc4c6e613160aea90dcc7ef412e20c710b288db6460720a7904bc87a0c100217d105fc8296411be161f1f1c828ec2c76093b04c582e2c10961e8b067585d6c170209dd0ef882ef41a6a2ee0949cc292462730ce7109cc29ec180d3e398bde87ef42e260b13053182b8c11fa1f830f718300c19de0ae705228a0e63cf60ac6981cc30042f7a1fbd056c879842c720b390624833bc180e0a7b06738300c140639d9847e8a7663dc60b130542828ec13161e6a9b6cc200411b60adb0f6d8262c3f160a4b0fcd82e6c18960b81056f82f3416da08df0b7a8fc426eb30a7b066349d663f0e364115acc29ec1a0d33598f2c878e418053d598f24858e41962097906388b8a43ba20ce70b73829ec1af60c070b838312464b30b090454489663d3e16e506ac8587a68b30c010f7d857ec66020a7b06bd831ec19ce160706238b8a418920a4904bc824843cc21f409accc8f4448d20d4505a282cd419de37190b36879b46ee20adf046f85d7c3df615fb0be88cc0414f60d7b0b2c8339c188e3d911714825e26e33) (ReplayFast.packedGroup 6 0x37009e99c5c1c2ef639d30fa0494ce15660c7b04bd8d90c14f60d7b04e98245c152e17730529822ca646708010bde82bac2dd61eeb04c582e2c3f1609ab066d82b2c1ad60c850542834c411421ee30bdc8f74e3c4608fc96e9c2b643d8a24e31d694e74e3c920c49052485c242fe208a89769c7d0449a22b209369c934468413ad384c78e94c3df615fb053d835ec18f60d0704938339c2c0e1f271ce08797418021e490fde8312414921e610fa08ac841a4217f10bb68273411521dc30f84836325ca717b91289876e24ca708db047e4e94e18021fbd16898f24c7b260cfd0ee1893441ae23023063d8eb0414f60a5d0b1382c9c3d9a1e210be8824324727098b051d4f64e49a21e4904b8835c46046167b04bd879ec1af617870b838c04c11713a938fb68aa4e2fa20d709949c5db4452709b104b84f24e3f7a16c317898a24c3d060c029449c7ef45e260c0305418cc4a5e271ee71fa287dec119a177b18114cc4e3f7a0c030b418e44a5a270c0105308d8c24a2716c105c04e44e3c9223e3063d859ec12f60a7b0f3d835ec180e0b470bc385c1c197208b91ff18233412e20d711809c5ac440271dd104544ff8e3c920c49052485c24115217a90fd48341247c70c01181187d04119a22e3053d8341c170e08b91bfc8d84418920a49057d8d4141af61f469171c301c168e0c491a828292249c716b91de187a8c61c737c311b189d8c2c3e0a59151149d8e2dca098f1d4187a7a66c716e50f4f48d8e18021fbd18318ec8c70c624630f7d857ec14f60d7b063d8339c3e4e0c0305ac82e0c3e820d61126887b3268c7098b04ad4918e4e46388c9c31ccc04530234229831c280c54460c010fde8d68c3df60a7b063d8339c47470c03059c859643e8135a3860087ef46ee230a30f1c82ce42b860cef15e6858843e820c7b04bd829ec1af60917054b883f43e6628a38f2e8263a61471fbd060187b9c3ef6177b1a1149c8e63a236309d91c20042f7a1f830f1c834e411fa0cef0f4f8336c17160ccb04b585bac7b052e2386ac825644c470c03059c87d025447330106bc87e1c14f60c7b1a11c9344604524238f0d85c4c1096093a9811c300412e20d7105308c7f26f870c011ee18792277870c010f2485f0c49863dc386a2833bc2c721e391c468cc041af21f870423829ec3cf60c7b068385d1c3e8209d1063885ac41b0a298c9261cc80c19de2c4313a18263c53fa3a83112c835e24e870c010fde8263c53fa1e5d1d418a60c1af21e9f059c8570c2dca161f04ac87d046c870c7b04bd829ec1af60917054b8f10e41fa1f329621c5ef465061e0306818263c100229fd1d41835e43d3e258304c58232c3cd60aeb1ec1c3214174a1ea106984960e11d6162517484a60e18021fbd16018300c3cc236838673884e418913a83849c834e45805328390fe8262c2bb6098f1a818844419b60b8b0665825ac2dd60c85056f828c42eda09710f7d8cc0414f60ce71b624d40e2f7a0b230fc18210c18862c030542824e41ad61e9f0fc587bac2f4932038b1c878e4131e2c03860087ef453fa1e5d06bc8fd1418060b5906c187d0418f6097b053d835ec122e0a9716fec83f4116535fd8fa087b44115139fd84e88301253fb1e5d19e24c7f613a21f4090fec5ef43cd608db047e8210c75fb164305424abf62ebe1e6d1f2e8263a79fb1ea104ce4b3f641fa0c749a7ec24ec2e6a084b0f0d4a3f6115216b1173c483f61566168b146e4bdf63f7a0d450677892f42c721e391c468d2f413a22a8d0f2487ef4102608bd0638835c4136216b106c28c6f414f60d0705538339c11521fcd060183154180a17470fa38231c3cf60d7b0fbd8211c18ce0afb05d3835e411da0a830b4185c8410d21eac98dec79243f7a1f8705a3835e42c0a0c05054183154180608a9165ecac042dcd34bd9ec083002497b303d179e829e412f21e590f918c3725e7b0c010f2482acc102608bd0fc38311c14f60d7b063d8341c198e08970afd8309c14ce1f410658831c412e224350be88774411da08a9173c85f8c13aa1ff915364c0f63c920ab30409822f42cb209d1053c87e1c108e0c47053d879ec1af60d07044b85d1c2bf60c270533831c41ae209b10b58823b411520c55060283414170a08e3063a8a37615161772986ec7ef418062cf51bae4bd7614f61efa9baec79243f7a0c031c4682b9c2dce0cb10f3d835ec18e20ac70b838774417f23a789f2ec5ef4584a3b0d056c8e0742f8608230b11823f411b60cdb04c582e2c1136095b0665825ac2dd6399d06a282cd4126a0cef0ede8f04414720c9d0bd287a7a733b209d0677858e43c72388d0600835e453021f8704238311c3e820a7b0f3d835ec1a0e0cfb0543857ec7299209d84008321414620d3106d08228415be084d067a8237c16da09710f7d857ec14f60d7b06738311c6d8a0d789b0ec79243f0a16b1063a822a43d121fa90bc44b076147617129a0ec25641ab23f0c9c0ec30043c921fbd15668eeb42d321659052c8587c44da1e39059c87b0c3b860d39067787d043d3e0c7b0b3d825ec2dca0a7b0f3d835ec3df60c070fe38219c3f4e17070f5382a5c579a17d10ee8820142f9a08a91cb6828c419d20c850bc4879ac3de2098b04758289272db1e4905598204c117a09710476831b42e7a1ee91536c5dcc2d160c749136c2004711a1f210b1c824e46b320cef0f4f8f9942dca0ac10512897c411d53bad9056859442fa209d1046f8db3419de29d914d64e6b64f0a1f4094d6c5ef4455a08fd057a8298c2e26163b05c58277410b60b2c9156c200411b60cdb04c582e2c11360ccb04b588312415b212d1196831c4579a0cef0f1c836142d6220cc9196c7ef43df615fb053d835ec19ce0c471582835e2425b0c010fde8db3419de2bcd0f7d827ec2bf60a7b0f3d835ec18f61e47067385d1c188e1f410fbc835e41672160505418300a579b0c7106b8828c4190a1e6b04b58262c17160a3b066d82c4c2e262b89056f4db36180216390f1c8f602559b0c0106a2833bc2c721e391c46886342d62))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2e6b06ad4d31e15220a3e9263cd18c177938c78fa08da6c13a20c709063c30043f7a0ab30f498264c2e6609170b8b829ec16f60c7b05238951e5fd61f409ca3c29ec1af61f8704bd85b9c1af236478fa082d6418053a478682826d418e132478548827da448f0ce706014f11e14f609169623cda6c18e134478548822443f1d38478b24832cc17ba17dd11fd4fe1e1496092a97c3c58e43e8137878f3d85d1a4f0f1e050f9a85912570f15dd0fd94ce1e19e61fb291c3c21fc3eda370696c3c310c1a153587840085ef410461623047e8236c3db6098b052585b2c189617b10fd883304790f08e105c04b21e17ba162c9a43c77743f9124879dc28331a710f16450ff74a21e2c920cb3061585aec5e0f2e9b0fe44dc1e61b617d112fd4ec1e2bf60c4906bd8581a460f1649065982ef43b7a1ddd19034e41e69f629078f4585e2c1896098b0fc58292c147609bb0f6d8d3aa640f15dd1103c78f42c7a23fa9603c262c1096175b1c1d82ef42bba2afb0ede4ffee12b6175b04c58212c11b616bb049d899ea47f71fc90fd98b7ee12560a4b0edd497ee56f61ec5187d4a7ee3f9231fb960082b6a43f70cc105c04fbee3dc609e31b7dc23f418c61fb29d7dc78f43b792afb8b24832cc185616bb167dc9f6c3f9134fb840087d8415c20b80947dcc9643e8130fb993d8daec6d3616ad0683829ec134d3b7b95ac8da6a56f71ff505568369c174e1e7b0fbd827ec118e273b04da85ed43c093e7b8ff4830641151367b8f0585cd24cf721111a754e9ee2bba2a7b8b0587eca64f70d7104fd879ec2e8e0da70bb38a0ea70f71e7b05034a1ee3d462cba983dc32cc42221713058987f4c2fa608f3040587eca677717470f3d8211a7b7717bd050e8780c11fa39bb85218310c1b3931bb84ad8262c11b6396b109d4daee117a0a191b4d830f41a0e0a7b05b34f2ee188e0978965dc79742c3224bb9a108906a7177095b0bad8262c109608db0b5d824ec69d5273b8f62835c276771ff105244acee2c56333b9c1d87f2246770c0106bc825e412b209390fa04e4ee18021711050887d02427717bd05ad85d6c3f16084b05d5824ec2f721fb90b8982c4c1a86243b8f81823f270771ddd05de4a0ee117a0aad0b568c1ac3fea0c3c9bedc2544170127db849e87eca77b717bd0b65826ac147608710b8982c4c2cc616f9047e8350c177121db84008592411b60adb0f6d8262c3f160a4b0b65858ac18961fb104388254416a22a6a986dc300415220811068887d0418f60a7b04c382d1c2fa21ec50b02878142f2a0cd89cadc30043c920a6d0b36879b419fe0d7f043f89e6c6d3617d10f6289a6c10220d11170d87d043ce20c7b0f58829ec11520b47183549e6e18020d07058385c1c14f61e7b06bd8269c3f4e097b160d87d0415620a8d0fd64ba6e3fba1fb29b4dc826c3c91269b8f248bc6c15620a8d0fd685e9c3f4e0a7b0f3d87bec160e3481104dc2064143208a8978dc30043c922e1b1a40820641432378b04548341c2e0e0a7b06bd8269c12f60aad1f0dc30343e812e1b860087bec13f60a7b0f3d831ec1b4e1f41160dc30342ba20aac920dc300475822b210fa04c06e18020a21049089daa5fd7165906bc4dfae19c227eb8b868293277d715cb1a3582ef267d717bd065987b8c13c635eb847e87ecc15b61f8b04dd4c7ae2c921de905f487f225dd70c2b0b15824ac13161f8b0525828ec15b61dbb1a75c5ef41966171305898598c12c63f6b847e85b8c3f65376b8fd08ed024ed7256b0b024edae1836161b04c587e2c11b60bab1cb5876e24ad71eb504824e5ae2f7a0c231ee94c5ae1af21e79066282ae25cd70b8b042d4d9ae2f620871045082e0254d71fc90b1882e0244d73463046d4f1ae3f2a16689635c24ec68d7084b0bad491ae3b720aa10fdc4a1ae18aa0c749835c31543c09206b84e2835e27f57175b0ede4beae3b9a0a7b059349eae18021e490fde82acc3d26099306c985a7c2cbe21ab06248accc149121ab86008301c140e0907053d879ec3ef60c7b04e387c5c3e820b330404856d42d4928ab965e8e70261571f7b0f738e7027e570c010b24832cc3c2a0915068a82c5415ae1ed706bb85ddc139e1dcf0f2f8257c2bbe0bdf0bef82b245ba6220b1e8585ebc2e8a3b8b1de587b943d3e39c1067385b9c3dce0a7b06bd87dec180e3d329de5cae2c18021fbd05048d52c5f160a7b05a38c32c3e82097b0bbd835ec3ef617070f738300c15061e83146587a7c46960cef056289344758128cb8f628ff8a619739c10b738fd141af60ac50b83833bc73a61e9f11a5c5b6464660ba496a5c23043e81354b8600879243f7a0c0705038581c14f61e7b06bd831ec1a0e0ce7067d857ec3e820c0304e887a0c2d0617210bf8822a43d8a31e097c5c339c7381378b86008fc043c913b8b98e88ce2a571736831ce04ce2e3d8a1e491a458353465160b091ce08339c2dce0a7b06bd87bec180e17070638881041491328b862482d84180e0a7b0b7d4d22e18021fbd10e0825c414f615fb0673835ec180616070f9385a0c189209610b664f42e3c9209c51a2c8b8a419ce16e71fa2829ec1af60c070b838312463a20b091009831c2441724730f908e02c2f5e09c515e24e02e3f7a1745177987a7c11120c4906038241c14f61f7b06738225c3e2e2df392f98300a6be709d914ec497ce156620fd045987ccc14a63ef384e985dca5de717bd0f728d5cc18920a0918798308c3c4608fd066d82e2c2dd620f305d24c3ce6ee620f38b6c833bc158a26d29bb9c2004174a0aeb0b758262c171609ab06c58b94a6ae71fbd06038781c120e0a7b05bd87dec19ce0897045387c5c18061fbd107e822cc130624d10ee6491ce18021fbd0f628fd1418062db317694bece100217bd0eec8576411fa0b8111d9c7b6c14960c4a96d9c31ec2cf6097b1d60829ec3cf60d7b0bb68301c164e0917069382a5c18921fbd1b21883f41166098304e682e741b1930b386bd82a5c41f93f338fde85dec4a661f7b0f738300a566717091999c7fc41012) (ReplayFast.packedGroup 6 0x283f151f48cfe2f261ef29e9fc79641af12d3f851d8817c131628869c9fc29ec2b8d293f84f187d543d09213f931f879227c7f1e490be8877444c7f097f066f822a2547f08ff0b6f859fc177e2c3f9b4d8ea4a687f1f6d06b8490fe2c92220706594a0fe3b7e1fbf0faf8ff7e6d36398897efc30041a0e1707053d835ec3f0e097b12a34f77e6fde1e5d0547826c4189d39df8bde8318c56ce171290efc77a417d2340104c58352c113615e104264cb7e19660a3b102f8b37e13160bdd126fc5aec3f6538df98f5876f251bf098b04ad8ebea41bf160b0ede4fd7e14c63dee97afc32cc1a8a0b350ede8582c2bc61fb3041d82e2c3d75355f840085ef412b60d5b05ad8262c17161f8b04cd8236c3e96085b054d82f3411fa0a630b1182bd4125a164d066087d4240bf0a3b049d8262c10960c2b0bad8ae7e63d60bbc99cfc5ef43f36095b05de82cd463d6162b0f1587e2c10960adb0bcd823f4179a0a630b168240c2e25229f84c58abea793f289f0ede82ef42fba0bdd158f4a27e2f7a095b0bad8262c109608db049d8b87c11f92b1f8b2485ef419662afb04c5828ec5c3e08fd056d87e2c2c5609bb167d4b87e2c460a630f094987e2fba2afa9d0fc2a6c543f0cf50fc64c87e17ba1e6305de8b1ac3c25341f8f2482acc1362176d06b8826d4180a08950fbc4dfbe177e09b104f74efbe10ea369b06998f11c1a0d3def8b1185c4a5bdf0c010f2487ef415663c2f0f8987a4c13260d930f39825cc156e0d0f0b5785f7c3d7e1dff04fe859cc5f8e3ec70fa0835e412f20c7b0b3d825ec14b20ad9053d879ec1af6169f048b87a1c2f0e0ac70ee38349c3f4e16170b8387a9c1a663f4f1b4d82ad418e209710b2885f443ba20bf90be685dfc11521e69065985bfc2eda0a7f1f178591414720ae305d68597c13d216e5050489cbc10463f2f11978256c2eb6098b042582bac2d76093b05898784c106a1e6306328234c3f653f2f859a8c7ac5a1e0b129397c8c3c6a5e098b04ad88cbe3b7a0bbd0b1e8e11a6a5f164906158266c3f920bcd0bee8fc3a7c5f1e49040987f8c15721f65054485ba4131a0c6c9e17c30043f7a389717e38cd9c3e820c7b0b3d825ec2ef60a7b0f3d835ec3ef60bfb060387e1c3f8e09170be387e9c11ce17070f5382a5c3dce0d7904bc8a71c711a0a590f2c82b643d860d390fc18570c3b863c4f19a78fd3e14da166d0b38825c42fa20cdf1b4d4cd3e3c92254f15c78357c629e093e92a7c79243fbe0aff18a7c83f46d360c710be887744100a17cd0454831d43dd20c6c9e27c79242b9e20fd1b4d831c42fa21dd1040285f3411520c750f74831b43c5d2b8f92c785f442ce20c7105b685b7c6d35258f8f2482acc2f9a27b71a87821cc14e60a550b458da6c1a660c71063a8594c3ba20bd5060487ba415d2178906368313a7e1f3c2705de4bc3e2c920cb30f0a83454162a3bc3187148c3e63d628f71687c8e4c1855350f8f2482acc7aee3e0f0b6b8e5dc2c6d3e0f8f2482acc117a375719bb8a03c3fe617730f1485b7c602e1f3d062e8363a501f17bd06598b1dc51ee32f7047e8dbdc602e1fad0bb6828f43b7a095b04c585aec3f660c6306898784c1a8a162304f74dbde3bde167f06a28298c1a2532f786598236c15b6098b0fc58256c137637b6947bc5ef4166a31eb068982c4c2c5616030fc582b6c11f933779aeb8b9dc5cad3d778f2482acc16ee0bf71cbbc5dcc6d363017063885cf440252e7786598b1dc636e0c630fd98e0dc3b763f8718f54b1de19660a3b049d8262c10960c2b0b5d85d6c63d637b7934b87eca4f6f1649065982d742eba08dd04ef879fc3d7a369b1e138594418e131b7972b8dd5c796e0a7705fb835143f5a176d0b898588c3ded3cb78bde8f4dc2bd21de9059a8c7ac18e217130615859442c46090304c58b0dc3f36384705964f4de2f7a3837134b8256c1ab6098b05c58266c3fb6085b05e68f25c1a8a17130b118240c590e2c378b3f876fc2eda1fac9c1bc32cc3f6616bb0f5d8262c1716095b041d876f4792e0a3d06a28df9c63ae167e9aebc2acc3fe609e3057785dca63af1649065987ecc2d761ebb0add8262c1716084b04ad825ac10760c6b0ede82ef4792e0b791c2387da42ed20c849babc5924196616150f0a824541a2a0b1506bb85d24159209b3056f8da6c3f5a176d157e4b95e2c9217bd0659823f411b60cdb056d8262c17161f8b04ad8332c12d616eb041d858ac10d63d97048a83454162a0ac91b62833ba7b2f0b7904008f25c1a8a33eb134b877a4186a31eb064285c041a6126978ede82ef4147a0bdd1bf3859fa792f0ab305778578c3fe617729c4bc30043c920ab3056e85b746a2e1f87053d831ec3e8209d10638858642c9d2d17865082e026a2f0c010fde835e412f2388d0b2c87b0c3b861f410b3d879ec3f4e0c6d047f4885e18021efb0afd829ec1af60c7b06238951a602f1fbd18f38df9c3d8609789bf3c30043f7a26e718f3835e412f216590ee187d0418da167b0f3d87e9a63cf081304238f39c3cf60c17067149b9e3f7a388d0601835e4770a0ce69e73c30043f0e08470623829ec3cf60d7b063d85d1c2bf61f4104e885964748d2b678f0187bca66cf0c010fde8bf1c3e820c7b0b3d825ec14f61e7b06bd87bec180e1f87048b87e9c3d4e0d7904bc8a71c2d32388d052c82b641a721f830ae187b0c3b8636430f9985ccc2c2a16d705bb8573c1abe09df0fef82bbc3c3e099f043a82e4c1a8a09550b72831c412e216510be8829b419be17cd19138ac9c3c6a31eb06c7830ac1492098b0f78823ac16492b27971382f745a4e3d2784c58f89a5a4f0cb30fd5879ac2d760b790fd98849e13c60a849f13c256c3b792e278ade8f09c12b60bcd04c58266a644f0a3d063685b7a784f17bd04ad8356c13160b8b046d8216c11fa0a6306964bf1e3c920ab304e8859641af208471f63879ec2e2a08950ba383012738f0bf904224a71e1af209790f1c8e2327d8f0c010fc38311c14f60d7b063d8341c2bf638c69e63c34b4598f)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8890b8487894f6220a9eaf88c23ac19d6098b05c5830ac1ab6383b15505ec46180233330f245ac46100264e10eee8aa8418560a2b0b158262c17161f8b044d8316c12b616eb0f2d85e2c3b7a6c11052f9984414920c490f7882824103a099d04fa958462e1a0b80b308c7ef4180e0907053d87dec19ce08970f8b883f43e6625f30ae98300ad82308010fd282424113a0b8104fa82132f0231fbd063f835b4a3c22aa10615828ac13160b8b068d8316c3e361e5b3ef08301c3c0e0a7b05bd8339c114e15cd0ee683234101a0c02bef0c200414920c490f7882824103a099d0bfa828043e1959e184008267410ca1fa10f86547863bba0bbd06ad82e2c16360a5b0ff682fb413e217f4b370c79243df615fb053d835ec1a0e16071d9d822a2c5c309f105c050b8618ea0a550bb957386f1c21648b670c7bc4e9c14ce1852a831d2e9c31e25054f553868ac20afeb270c592491c278e1aab08aa842d526dc0a470d3a842e6970e1bea08300aa1c308010438935043f620a2d05c0878c42bc60d12abb0c7d6cb6c20a4b048d85cd2b6c3095b05ad85d6c13161f8b042587f6c1756093b36b0c5ee416261f050af155586498e0c2ab2b0dae8466cd456184ee93e84a0c20c7eb4b0c5d6c2b7949618400859249a821fb10bb4858c42b7a0b812730c256cecc3098b0f455598610026c6105c5833ac2fd60b952aa087ee4124a17ab0be08292c3d364460b630c20041b560c9b0fdc87f0488c30c910b26831fab0c308f925d05a1863cba4861863f9c18613ba5061867a9a30417794061840093e8418fe6fa1867099a029f431ec50bb68b2ec738217231fa282ac469156ba195029250297431ec5235085dbc112266a1063f9e68417160c9b06ad858ec2e2646c10b265e6862c920a2b06cd8216c55420bcd0bee93a842e6a1ea93750c33d43c594ea1848d8292c3eb60bbcb350c5db450f546a184009d48413161e8b06158266c3fb62aa105e685f74ee421735050d8586c3c360b8b0fc58212c10b60bab049d87ee42f720b130af187b6417021fc10ae0878b2ee4316490f5485a54b2820b8b06558216c3c5a6d210fdc82eac86431f8b3e90c2d6c17795d21854687d02da4308010fe083162ea4308010b24822ac13560beb060d87e6c18b60a3b0fdc85ee42e6a0b1323108aa842fba16950b5498f0418b146218400828ac2c561e2b05c587e2c1096083b0bc585e6c2bc60bcd0f6c82e043f8215c12aa085f743c5958218ba88efac10e1482184258572ae043170706bd825ec2dce69812fe0d25045f7d6fc1840085b043f3177c184008256c2eb6098b042585cac2b9608e90bd88328443f563c18fe083072878308010bdc85b043b716dc1a7a082ef29b830b8b042582f6c12760b630b895e70616b6175b0fad87e2c10960a4b05d5824ec12361fb90b8982be42e6976c1844d8256c3f1a46c1861682ef2f583246b040056b0613ba0cf505f652b0613160c2ab960ccdfc2f7952c18f0885f843e8142c184ee9f30619ea17ecae60c24443fc21f40a660c22a4fa021772aa60c30041a2208110fa05e306d702396b12115a3061ab6574105f65c30618021fbd0662835e412f21e390b1c8d91a9e831fed06ad95d0617160a5ab3a0c256cea821e9cbda0c341c11515b418b638571c178a1764b9a0c30043e2216110fa050d067cf61e48bea0c2acc3e2e1697117f535061aa20870baa0c262c2cb5554184cc83664172945418b7282a542e69594186ad82ef2d2831619157e525067c821fbcb8a0c817c2e255141863d87d02c28315d90f6c83352fc830c010fde8cd041af2178105518fd1418054641b820834b2f48334d114e3569063f2e081504ab52906142a094eb920c2924a4830c070483829ec3ef608970f8b8b7f2988334fb0fd85d1062be21e24aa20c202443c164419c3d8271a88830d7b0afd5e106136e1691043b5a10614720a5910065c1065cd6163aa820c32cc1476163b04c582e2c2d7617bb0f7987ecaaf030a650ef259e06100217bd0b3a825d42c596b818b24832cc3c2a09150b9a58e06112e1772a1c0c7e4c3d2a1e24aec0c7a5414496d818ef0856e29b0315d31f995d6062f2a0a5906bc87a94a3020846acc0c3314a9016981860082c4418221f40a8c0c79ec138d618184bc85d4c9a017e819fa28b8a2bd03098b0fdd5ba0610021fb90edc82a84cd031ee105c051a0618021e49057885bc4109215b6b940c7ef4180e1e07053d82dec19ce0a470601878e412f15481851c825e2c9031fbd063d85dec6c860a7b0fbd87e1c3dce09792040c570c18057f018bde823f4164608db04c58576aae030c8b0bb959c0612aa0984a380c2a44185d7b0186008e234e602298118fe5cc061af233bb060258c0614ce0d7b06235f4062d2e1f7b04435b406dc0208a8a680c7e1c517e0a46aa80c57ec537e0d7b0f1c8f2eab2031fbd055987a4c418e0c1f0b99858e42e2e2d8104bc5b8066d361dd106385d80618021e490ee8822a41a0e0b070b83829ec3cf60d7b0fc382b1c12f61f410b1c8e71c2cf174018f3d87a1c13d164018fde87bec2bf60a7b06bd8339c112e0b1716f9580063eda2cbaa000ce1fc75253fff853785f4470fe0c7093ffc256c5dfe0bbc95ffc30043f7a37410ee68573418060c0d0b4687d0253ff1f630f2c835e467760a04977fc5ef419661ddb051d8344c2c062d7e917fc5dcc41fa1ed30f994d3fe2baa0d610f224e3fe3c920ab30f8a822543f5e387f16f7858e412f2248704224cdfe2c460823047e4f5fe3cf60da696bfc33cc16c5357f9cb588ecc69f5397f8bde830d463d60c2b0515878ac13160b8b0425828ec12d60c6b147b82de475f9347f86728e4fc3f0d387f8afd8a6fc442e0d7b059c8f2ea5f7f1fbd068385c1c5fbe0a7b06bd87e1c2dce0d7904bc87964765139bf8be88b11a537f1fbd0f7d857ec14f60d7b06738311c7a7e0c02955fc2acc12f21f87053d8331c112e1e451c5fc57542ee528bf853d82dec112e17171e214bcfe14f60d7b0683857ec667d2b3f850a87e3a667f) (ReplayFast.packedGroup 6 0xa9b049d89422fe530d83204057ca619660bbd1d3d876f2ee530a7b0f6355ca62f7a0cb30b8982c4c2dc609430fd98293419e64321054d50ca62dc23c86be94c5ef41966171305898fd7c3cc649290b718250c3f6646b13b60524a62f7a0cb3047e901c411b6160b1e93578a610021649051d834ec13160a4b0f45830ac3b967bc8b514d910419494a29854682ac47b81522985318798c7ed54229840085ef414761e3b04c587e2c3d1608db05d582a6cc71217b933a4823f417b21f4305c085bd476815fc9853d879ec1a0e09fb35e455f268c821712b3e4ca304189147c98fa98342af79308712ee487ec2d79308a925e4c7ac412e173c98400859246afe4c410438977269a8217511535537262f7a0c3f16508c7ec11f945c98559831ec12f60a7b06bd82d1c128e0a970fbc85dcc11c61e04b764c791450720c96bb64c270c180556c98eea85dcacd930cb30fd982d8c2d76098b0eed52b26167a08a8b964c7d8c180552c985598225c132e5700be64cea4c2c0a378704fd533263f7a0ab306d185e8c3f460afd063988e1ad1930a7b31c0523263cc21e44b864c30043c920c7b068385a1c3e827cd1045453d26180e2f3f0b0355d26bee20c2ab3a4c28ec3c76098b0fc587a2c17560a9b3d2454d262f7a09ab051d9f5262f720d4305895b5262f7a31eb1f97830ac1a867bf0a2a4d1ac43f657949840085ef414761e3b04c587e2c3d160c2b05d582a6c59426e810bdc87d0c17b253891da05e926dd024a490bdc5a92618aa08a8a524c20042f7a179906418ddac17017c498f2485ac42baa286b04545d126f3121dbcaa24c356c9b82175aa224c2ef440be0d5b0b8982e2c17b60b62a824c592419660cf30b7985c4c12762d3f04258786c2eb66a310b9a5ee26135a5b899ebf827ead713164d052687e84a7131fc105c058e26df420800a1c4c592419661fb3157d8582c12160da91a7e82c4a8b131fc10b265e6261966163d0f1e8a21c5a7e098b0b898776c5afd7e89860087ef43df609fb053d879ec18f61e47067385d1c3e821f790601820c411b21f6313b55f22618021fbd2184829ec18f61e47067387d04c612081f060f87fbc19de0a770b77856bc2bde1def047787de418060831046c87b943ec6276b0ba3879ec13f61ec5230458c26118a58f0a184c23ec3df60c07064382d1c3f8e09a7043382d9c2fce09170f6294422921339c10ae65c426118a09eea884d0824103e0cef053b85bbc2b5e15ef0ef7823bc3dca4609a50488c1c637617613104528262bd2720985b685f443ce162098b0c8e62284130c010fde913c43cf6167b058385a9c15ce0c970fa090d04e5e25df105c69afc4180608d93ff8c784453695ff1844d82a6c13161f8b14439f482cfe309e50f728287af7e3098b04d585ee2d7e31fbd05598204c3d2609930b7e8268c2e655df185769e7c42dfe177f053f820c41ada1e70bcf8c7ef4117a0c03107e8236418ea0a55062a830f4ade21dbf1c9d828346c2156f18b06820c43ec61ead04d682db43f994af18eee890fae5e30c010fde82acc1b461fa306bf8c06c10620a49061085812c9e30a7b05a3513c62f0e0ac72478563c6170e0cc72478c32e43c8970f18bde87c0c18c61fb938d897dc6131609aab7b8c20042f7a0cb306799cdc412320aaf0fdc87ecc8d6209aab9b8c5ef4196649710bdc826ac13160c2b0fed85aec3f661e7d0b248d21c2eaa15e2b4b8d9ec418fd49718bde8350c3e0a5e710fdc9e1c413555e718b2485ef43e0674712d388d21c14560b8b2198569c610020d55061c82aac2d56098b05c58776c1b160b8104cc8fe52e8e31649343887da47c4e787184c5961c63fb615e2b438c5924c282081b05c5828ac690d40718bde8d7ac19655fb18fc582b6adf630a7b0f3d8225c104e2cfcb3d8c586419224a30bdd8c7db419220a4906b89cec688821606a9d8c25c42b9a28ab1b4d5f6c618023ac104b887bec2bf60a7b06bd8341c2c0e59b186248e74c11121f40b8d8c5ef4196608db0b5d87eccd70278c10b0d87c0c3f160bab0fdc51ac6131616babd58c5ef419660b7d0bbe8224c19260a930b4982ecc2f6616b70fef826fc17fe0c7d0f3e87acc2b660aff3a9894cc455420c2b05158262c171609ab05f58306c3f360a3b219887ee42f720b130b9a9188484615331b69896d8470754331841d836ac2c766d60b698d6184ac62383aba98c592412921e3d3d1882004a7a21dbd0b048256caec279c104c587a2cacc20b80b718c7de43c094e318f4c82a542c49563186ad85d6cf3824dc0bd18c5924b6c26a318fb4876f2946354e105bf949442f865830a118c26ac18361ddb051d87ee42e6a1713057c82d8a88630c49050494f42b06363d1063f8e70419ce0a7b060383124141273d137e8d478455420c2b05158262c17160d1b062d87c6c3cb67de0b9e8c78f4a7a367410ede58f46100216493668878f43b7a095b06ad85d6c3eb6098b05c58212c14960aab0f358596c3fb60bdb049d8246c3d3a0a9d0b8982c4c1ad21e090bd0825a416c615e30b9a9e70419f2083906425f346161215b104f45b34610020c010f249c5442ede4941067385b9c3dce0a7b06bd87dec180e17070bbd8292418921ef105049754413161e8b06158596c5542099d065485c3411520b8105848b52abaa30801044d8316c149a164d0ff685c3413ea1ddd05c08f004554171518400929443bba2aa10615858ac13161f8b04d58226c2f161fb90526859343f825610a528c2ef4b9c25760a928c2bfcf8a268513c085f1463c7a1dbd04ad8262c2cb61e9d05048782418926611052f5a146d62217d52f889624414be0955040f91644180e1e07053d82dec18f60ce705239c3042ede0d232bb082ef43bba2aa10615828ac13160b8b051d820ec2bc60b12a2c8c200414920c490f78828249522098b062d87fb4103a1ddd04fa8aa841456162b05c587e2c3cb6178b2b088267295230c2b055582bac2cb61fdb155082194133a15e30eee85c3440be1fd9069182c4ab12366110524831243de2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f858ede878f43b7a0bbd0b1e8a21aaf0b098b04ad88c1a8f0b34470648829bab70b170904545ae16aa0a0cb2a5c2c5ef42d761ebb04dd8262c17161f8b051d8796c15b6171305898598c11fa59858f219a6161286099ca4c2c20042f7a1e7506ba82a72830b17c3374287974171d6e85bb42879743e1d7685bc8298c1472d65c0538425ea163cba178ead42c5ef411fa0b6304218344aa50b4c8504b8835c42d620cb11bc55b2165f7e369aa642c7bec2bf60a7b06bd831ec19ce0c4738605a2162f7a61f906595c2163cba0d4f0f2785e3c2b6e0d8f0b278215c191e0c4f042783054688e09c505b692c165f7e387f1b4d8d202c60b0cb3046d82b6c13161f8b04ad826ecaa0b1dbd05de858f4570d79058af49c414a20a49058f2e826dae20b1e5d0fcb5441663d6162b0fc582b6c72d65c050f2e8353c3c9e178f0adb8363c2c9e085706478313c109e0c151a239f016138a5804ae02c7974111d6c058f2e8363c2c9e0c8f06278213c688e58059c3f8e622d00b1fd7051f830fc10fe0c2f0fdf820dc3f1e1f5f0edf820bc3dee0a7f04fb955e42f8675f918f5858ac3f160adb1cb5829bc142a09c53ebc82efaebf30bbf11838256c131608db1cb5829bc102a70f904a29f5e2c3f356f906898258c2c061fb3047e87d545b0d56f98bde832cc1826084304f1823f43f661e030aee826543de542f98b2485ef419661e3d0b1e87f243f66288706ca9e3e612c639df06898210c11f970f98b62823e4b6f27d78a07cce6ec2f797f79b63c85922bef317bd06598365473be08fd2a3c8210c11e60d12adbcc236c15b6098b0fc58256c4ffe437984dd97ca2faf3396b05379c084688e387f141f555e696721f730aee8817cf5720bbd04ad8262c11b60a153f3c505e618c6233ebf3cc2efc3d8a6878b73cc59242f7a0cb30fa282c4c2e260af30631823cc11fa1e4304a1951e43f921e3d06ce9b1e612d20d693be087ec2a8f308010b2498864155209f11b355a1e62c320b6d0be89bee41a8a174505378d11cdbb16fb98f2485ef43f7a0ab3045e82c4c2e2608630631823f43f061ee304f78dfbc3ce21efb04fd877ec14f61e7b05bd8341c19ce089706d385d9c144e0c03107e85dcc2baa0c75062a830f4115209ad0b9e85834e1917ab9860082acc2bd21de905f482cd463d63f2f0b89830ac15c60c6304c59372412b61ec50be887e0c3dc61ebd04f78dfbc177e0a3d05b6879c43df60a7b06638249c2f4e0897043685dcc69fe098ca59cc300419660ab3281c857a417d20b3518f58fcbc487e0c2b0b15824ac13161f8b052582efc12b61ddb051d82b6c3b760b6d0f5e85c4c69d61fb30f6e8218c16c61ff304f18280c3d8a17d11bf7879c43df609fb053d879ec112e17470f138369c2ee609ad052a8783416420d04a81cc32cceeb26f5904ad8262c1856172b0b8d8596c2d761fb30ff9858f4cbb2094506a285d1414de3447040a85864dbb30bbf3fac8e62459ea4940b2ecc32cc16261e0b04f18202c2dc6710905df827bc142a0ab30b0c82db46fde17d10f3887bec3bf60a7b05bd8341c112e0a27326c95362c5b30ab30fc38311c14f60d7b044b8309ca9b320fd2170593662c921e49056a82754173e08a9065487f24c1b340e90f049f5a2feb337ef04488fffadeb30bbd2578876f2eeb36459102f55d662f7a0cb30b8982c4c19e60c63047982ef411fa0b5b0f2187e2cbcb15d59865985acc3cc632df0b89555662f7a0cb3046d85aecbe5234eb0fd982d6ca892080b0fc582c0cbcb30abb05e95b96614762c07049d5d9662f7a17030f81820828cb308010b2485ef41966163d040585b8c11fa17030581828743be215f105c0903a43f916459851d824ec1316084b0bad876f42c7a1e3d144358166bad20bbd102f8256c16b60b1304c587e2c11b60a9b28b45ee662c9217bd06599b7a4177a205f04ad8356c16b638bb225485c4c1626098b05c587e2c3d160c2b0b9582aac16d60aeb0b8d8596c11b616bb0595832ac16360a5b0bdd82eac2bd60a9b0ae293da4e132163d0f1e83474123a1fb30fe48e77c3cc608f3047e988641a8609f105328a9843bc970998b2485ef4d8321fc93a8c95c6411fa09430f2183672ae3308010bde832cc73be17030f8182c0c3f660a1d0405827c41b3a0b810fd082ee4af017519840085ef4196676190fd985b8c11fa17030f8182c0c143a09f105c082e8412120bb90ef25d86610020cb31cef8798c11e6621904f882e0454c209090ef25886610020a1d05d4877042fe96c19840085ef4196657e90fd98e77c11e608fd06a18250c3c860d9d20748782417021de505dc9b48417820a1cabf4c5ef41966080b0b718278c81d208fd0f8687c0c1b3a1e090ef2830e417716de98400859242f7a0cb30aee8777413ba5d69121f876f412b60d5b0bad8e2ec13160b8b0425951243d160c2b0b9585c6c2cb616bb0f2587d2c2b96093b043e87f243f66171305898202c2e061f03207482e043e1a0a9d06ce87bb412d208210fd882b4281d308010b04823a41b420d9ca7b4c20042f7a0cb314389f9a411fa16e30fd98798c11e60bed0ff685f042fe97d698f8683672bad366690ede8256c16b6175b04c587e2c109608db054d824ec1626516993f58e122c2d33b192b0882932fcd317bd0b8182c0c17d94e69847e9d9a612861e43054e599a62f7a0cb30b1e878f4bfe22d3f0526859342e260b1304a185c0c19e64928a634c2acc2b8e08971f7987d9288d30c010f2482bc4bf522306a434c59342e061712a834c7ef4a48240698f298254ce1c15fa98bde8256c16b6175b04c587e2c109608db0b5d82a6c1276171305899e6a43cc60c630efb823f43dc657290b3b827dc118a56a8bcd4c5ef419661fb304f185b8c2cee492904628298c2e061df70b26827dcad536aa90adb91aa62fa216193dd856aa62d764388b554c56dc3cba09f7225488c1ac5530cb30b5d8b49c3eaa1fb2b654c262c18561fc8ba54c77b42c9954a9865985acca09144a984ad82d6c2eb6098b0fc58212c11b6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x50758f2c88e8ac0eb163d0fd9501d6164e1f27053d835ec1a0e15fb04548da6c979147b59b4d9c822f76b179905c056ed62eda6594b5dac7db43fea17d10ee68988476f60b26bedac30043f7a09c510359d6d612f20d39049c8d91a8b6b0ac504225e6d619661fb30b5d826ec13161f8b051d82b6c72d653490b899c3c480e176b58b4c82c92ad6b1fbf0f51835ba8d6b17510bee96ad610e20ba90f6582e2c165552b58fde82ff42ffa08b7385a572d63c920d070b43827a4115154b58fc38291c14f60b7b044b85c5c41fa0d32b85ac783c868950b5ab9a8339ac16b17bd06898210c2e255f35865982ef43b7a1fdd153d55cd6c9e20d04b39ac36a46cf62886bd9ac200410e259d50f2887a84170153358b018344ac66b0c91219acd11c191d7d35aaaa993543c460d23063f85d7c187e087f061785efc3ebe082f0f7b8e5ac11b60cdb056d8262c17161f8b06958306c1a360c5b04ad821ec2c5609bb0fc782854f86a09e523ea5f0d6196677d52c2a93f54886a1735046a8ae1a886b0cb30bea85bcc3f66093d3eca8284c1a165d950ba98d90abfab0ab53764883f29fab1e3d04de5df56d7aa5bd50b4a91f56163e7bd5a63297652b7ab53d50b9a5af56bb2a4c650af882c7aa7ab0cb33cea8242c3f661fdd2eca93194163e63050fc9859b4c43179d58eee826f2b3ab096d0fd85a75610021ea105c0834241b320da50adc5fb5615b20c84af6ac33cc55f56ed58697975529dab1e3d06aa903a41b3a40f90f865eb562c920cb339608236c15b6792504c587e2c12b6162b04dd93356177a1e3d0b1e8bc1ac9ab5f55053785dbc2f5e096f04ab821dc169e44550f3695e1411b55f55b4aa98954688e66550f369755486aa72c1046d8262c12b663552b2a88c1ac6ab089104c750d5611220b8ebeaad8c14e5815d55859f85efc75c2755591359cb02aaab1de905f496154c4aa715534aac253c1122176eb8aac59249caa17af04b78255c10ee29fb222a53956ccaa46552b2ac2244136d6655844887e5a8cab7c55056d87e2c2c560891392ac263c149e31eab12ac2d3c11221f0ebe2ac200488aa344739608340411023ce105c75115614de086f3960561563c460c230691831fc3fae082f0f7b93722ff2b5b95053f8348c3ede1733048b829ec18f67b95ae6083002b72b54c1063d829ec122e1732a9cac26c4e41163958bca8296415497d958feb96652bb2b52c106005b65612a61f590fb185e0aab2b43412b9259656111a15cca2cac34dc101e599598f598c12d32b79650fde52656be2a088f06a78793c2f1e164f0fc78323c2b6e0d8f042b85a3c182a7685254a93194e6814a95a94a85ed4d9095295855985b1414b2179506bc87e1c188e0a472680829ec1af60b7b044b8309c2e2e20fd0459831d43ca6170b0bb957c56142a0c010f2487ef4b42a1f19044c8795c3f6e0bcf0f97832bc135e174f061782b3cb80a16910f3c87e1c188e0a47053d835ec16f60d07044b8309c3c0e171721a0883f418920a49045987fc43e4a08a9057485b1418e95a158fde82acc2c3a44252a3291e14902a68150f498264c3ede169f0b9985b1414b2171716c0835e2d02b54a53bf25205618021e490fc8831441aae08d70b62829642f2a7300bbf2d879412fe1fbf06b78327c2d8a0a5906bc87e1c148e1647053d82dec3ef60c7b0f038329c2c320c0106248292410121f4104b0857341ada08feb0f2c30043c921fbd05599359481ca1715044a8777c19be1f5f0f0f85b1414b229ff06bc9cc043f0e08470b23820c414f61e7b0fbd831ec19ce1747065387d0418060a050b46822b42b9940e5a1a29dd949cca0b1f271285c7aeecb1fbd043a85ed486820d070b83829ec1af61f87048b85b9c1af209790f999fca411654d658fde87ebc1aae0b6f0ed79e5969cca087521a08341c2e0e0887053d835ec3ef609170b739b4929ccb78a5107e92c94be4a1fbd06038245cae4a08b30b838221c12a61e5306bd87dec2dce70e0a632c25ec61664b24aa32c28fc2b7e0c6f0b489de92b0cb76253bac98c14460e095b06ad8262c17160c2b0b5d85eec85f177a58600879243f7a0b750bba85f5c2dee0b5f051f822fc157e0a410afe831bc1a3e7a8504e682c9c114e0ca7053d82dec3ef60d0705c38225c3c0e17170b2390d0441fa0c490524822cc3fe208a5045485c2462d56aa58fdf85a441add72a5841b85a441aad62a5863b85a4413ed7ca58fb785a4414fd6ca58bbd87d02994b168b0f29822caa94b1e49069482ca4844978a5844b82a5c2d2e0a7b06bd87dec180e097b044395c92be4b0a7b06838339c9a4a572586008792418920a49040487fc451f54b258fde831ec2ef60a7b0fbd8245c3dce6d25a034822ca9a4b09070fbd941a2aa4b09c53350980042cfd7925846d82b6c13161f8b04ad858ac71bd61258f5b85c3c2efe1f6f053f93896138a6000bb12cc7ac5bf643c4b312c256c1ab6098b05c587eac2d761fbb0bdd9a2142ef142258f07825dc8d020c070483829ec3ef60ce7283451096830a6804bc12c59242f7a0cb3054a9c31411fa084306898258c3f6673c50fea8235416aa1fc90ee2877742be20a250b7c82ea2e78b17bd04218b61ac78b1de50b9a50f162f7a1de905f485fa4186a1e3518f5830ac1456162b0f158262c17161f8b042585d2c17960a6b0fcd8316c12b615db051d82eec10561e5b043d82b6c18d64a453ea28d3acd98a0abd3c7c890fad98b17bd065987af42bba1fb3344285de4e18a08fd042191f22e18b17bd0b018340c13f140c584478353c3c9e178f0b2787e3c191e15b706c78215c109e0a8f054883054138a1f6d294250d1699920d7ebea2c20042f7a0cb30b3a879d41aea0d010440829f412fa7e450b4e87af4930a0d0920a2c334c570d7e45855e890fc12c6171333c0823443bf26a450f4c8877c16456a4585f885fb2948b08010bde824641632090119125f11614d6166b04c582e2c1ab67f84aa22c258c3de56445860087e1c108e0a7b0f3d831ecb6820cfb049c85c843e81) (ReplayFast.packedGroup 6 0x1dff2d365f9769cba1dcf0b97969b29cbb4a5d0b0a8277cb4d9665d8bbb8303c88d17a5da52e8257c3e7e5a6ca52edf9b4ef3a0b370f7f8eb8412b60b5b0bad8c6ec13161f8b0425827943dca08db05d582a6c1276089f042f82c4cc7da17bf0b2690e741499779db2ce969b2af3b0cb304d582eac13161f8b05ad878ec177a1dbd2f6a85c4a873b08010bde8e12412861fa1047e8320c1771659d84008592419661e15058a87b5c2bbe0ac904d9876ccdada09e50f728587c3d3e63ed0baf9727414761e3b04c587e2c3d1608db054d8dfac76320b80ae4ec20042f7a0b130b8982b8c93da7d6d043182bb48952098b064d82a6c3d360bbd0ede87a2c129608cb0fe58596c11b61fdb0f9d82e2c3f160a4b0f6e82774147a0adf0f2587d2c17b609cb0bd58237cc43a087d0f718350c12860b63067782ee415aa09990b7c82e0410e217310b0c82db4158a2b3104309f6c414125d9520e694876e802167ab10ec2004180217bd047e85b4c2bc60a030b3187c0c177208850f6c9675417020d0905688230416da17d13b2c87bb4133a0d0d25f6829ec18f617a70fa082ac410d94bed8b138269c3c1a09acb1f6d67b4727669951ce08339c2dce0a7b06bd8301c2e0e79eda1a097bd2b3db177b18559319293db08010bde85d2c2d9609ab044d8256c3bb60bbd04ee9f5b42ebe676d37b6821c4b3aa44ed1ded823f42da21f03050082ee4110a15e3061c830ec3f161eaaa276c5ef419b61edb05c58292c10760c4b0af198bd4110a1f0305dc5bdb62c320c911f9585c8cd329676d8bde87e0c10fa0d4305b182ee42df208710b0c832447e557d6d94388dfac77916d6d8bde9ae041836161b0f0d8262c3f16084b046d9c6c41756093b3ea4823f282db0a5b040e5f9b6149e098f2d365b9b663760bbd0ede832cca95279b532d68abeab4db77590b89949b4a8da31baa936c32cc177a1dbd0679890fab8db16490ba487d24875a546d8fea828d413ca7b98bc36c339c112e39c116fe521b613560bab04c587e2c2d760b5b0f1d97cd416254fad8bde82d6c2eb61f8b042582a6c12764868b5d6c5ef4925208fd058988e4c11b543ad86598c6ec177a1dbd0fee96aa4f36a65ad84c58582c721179ad8b2485ef419660b7d0bbe87c4c11260c93054985a4c176617b30b5b8243c161e1eaf0fef826fc17fe1fff063e879f43d6615b33e4692334cd9a772d3856825249e5a0a3504a78797418fe452d1c1d5c2b62c92094f3ca6879743f920c7f34fa955829e5b604d04a75dcb6ef9a4a410b248253cca5a1fc906158262c12b60bbd0b0c9a7d413ba0c7f1ce08324419ce213937e8594b62c324c2ca296c200412b60d5b05ad85d6c13160b8b0fc58212c3d161fdb0b3582eac1536093b0b268dfac16260b810af187f042dea1dc105dc951242e0a1ef8ae16ce70419222938a616c20043bba708d05de8356c16b60b8b0fc58296c15361fed04f882e046fd60aff063f832449f4177cd8f3482004948256cd04f28253c153e1e3d29e8876f41412160904ad82d6c13161f8b0f4582a6c2c320b8120e683124180e0a7b06738e70441620c7ea0e6d76542fc20c7b3d88829ec180e1f88ab66db934129d66cd8bb095334d59a598d04a75ab36129e4a4121fa98e2418fe16191ce08339c14f60c070f1e910c2a99b094f252095e34e11a1619203082bfa919b594d057282794129e0a9f27a685d84b31a5a8ca7a6c20042c92654d22a68797418fe708d34fa82ef4aac20d5b05ad87f2417161f8b052d82a6c3fda37eb317059536f29a454dbdea96a32f29b400d040056536129e5f8d232692904dc9a68613d18878f4ac621dbcb726deac48d194e4d85d582a6cac9b1fb9282685ee28c9b4a4130269b134131608eb04ad8776c14760bbd0b899eac4e5196c4d8b2487a2c18561fc928c687e2c17560a9b0fdc85ee4d2e2504db5c482002c09b1e5d063f9a7d494a15f8d8bb09163494827b8d2bc6c797418fe708d31c45ee36fb1a098b04758256c3bb60a3b05de94a342e257d8d8b24830ac3f926995054f97c442d2a7440a2c6d66349482718cacc6c797418fe660d31c45c6362c327c50a8c6c59242c360b5b0f1d82ef41626171306d49bdc42e69668d851e827a28d1b094f0b0c928c2b51b09e504a79a654153d728d84a794a36d32a0a9f27188fe52f91b176f04a782054d2aa7df525fa93834d32a0a9f0b6297432d11b0c071a7a9bc32e11b16490f4585e2c13161f8b04ad8aceade1b1fbd06038781c120e5241053d82dec3ef60897052387c5c41fa0d7904bc9fca43e655d0d99e2835e412f216993e2897c44fc1a0c7f1d419800414be0b7f0b7282774b9c21624bf06dc18416fe5805057f53836d0c20b7f3e0282bfacc1b1e8b0bc58262c3f16095b0b1582ef43b7a1ddd0f1e8aa82f81b0c01171187ef2d81b1649057585bac13160b8b04ad828ac6675580d840082424113a0b810f6087e32c01b176d125d500363cba0c7f0f1e876f4a7a2095b05ad8582413161f8b0f4582a6c44d14bf58bda8befc868153f59cc482db4f71143f5946f87a2afbeb4941067385b9c14f60d7b0f7d8301c2e0e43410b6293bd2d3eb16490eee87f241856098b044d9d2a4baa15ef5acd883002ddeb4329040053bd618021e49357a831247e8a0b0906309b402d5eb686105bf9fdd415fd52f58f6a85dcac5eb0801043896754a1c21e311bed82d8ae9eb1f870623829ec1af60d070afd8ff7ad1eb08550bb9523d62e0e0d7b04bd85b9cf72a5fc0bfbac339c2dce6f75853d835ec3df617071fef59dd63eda477586008271415222e29067385b9c3dce0a7b06bd87dec3df617070bbd8da6caaeb0d7115109a9d28aeb1ea3063b5e5d618021ec506b8825c413a208b10fa0585d63eda16cd3f3ac2c9c3e4e0a7b06bd8341c2bf62c3eb33ac7bec122e3a93043a82ccad4eb15d10fa0529d63c9239c1067385b9c14f60d7b0f7d85c1ca76274758f58822a2a8eb40750f24591d6182a0d6ea23ac2f9418bd787585f28267ab0eb0c010fde881ac12f2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4a6304e98574c2ee60c032ebe9198aa1c70bc504c797bd418021e490559883f4dac65b410472952d43e6a1ed50b6a8262411121773045487d042be61fd10b345b58e3c921fbd05598274c2ba60c330bb98300cdcc61f3504b285b542f1208a9043485d8c2fe56e638f24831d416ca16552dc25998ed8c6098ea331c21541ab20aa50b32831d294c70ab32a5a8794c2ee61ed5063a85c942ec96c63a1a09818a98c70c010fde8341c2e0e0a7b06bd87e1c12f616e73ada835e2a0c70ad917875818e3f7a5da3063d825ec2ef60a7b06bd87dec3f0e0917054b87b9c12f20d390601879744be563a38bde8236c43fa39d8aed1c7974db4766112f7a5368e3f7a0d7904bc88cec1ab20d3917865668e3d46175f255187a2c1316095b05de8277415be08df3fba92502ed4717bd05868790c3f1a16ed04ce56a8e10020ca1068452a8eddea694104c754a8eeb7a17af25a18277411be67230b89828ec3c76093b04c587e2c10961e8b046d82a6c3c367e2335c085d7c15ca0adf06b685b148eea5cc2b391c218cbc460b13051d858ec3c76093b04c582e2c3f16084b0f458236c17b60a9b0f0d9ae0415ca0adf3f1185d7c1ada47750b628a28cb586098ebf11d85a410015e23b96185d7c2d8a76c314388326c1536169b05c587e2c10961f4b067582f6c1396161b0ef59ae0415ca4fc304c785ef411f217d105b182c0c3e066fc30b728587c92821795052c942d2df871dd338e153f0e3ba657c2bbe1c242414c957c38bde823e42fa20b63058187c0cd3861e9f0b728263c2c3e1795052c83414168e1747053d879ec18f6084734c0835e2d38709a504c79c70ee0421de521a0834943be216d1043898d547cb976c3846d8ef241316170d044d82932b58708f927a18280c16c572c38b628263c102a16910f5198002b98760c30f4f87ef45146661104c785a44eeca702127a197bd419fa1e5914c05830e2dca098f0b0f85a443cba6994a7a1c5a44d32a70213bb299204d11a161f2f7a8cd8a96870bbd04ad8356c2eb61f5b22548262c1716084b052585d7c11b60a5b049d8246c2e266b8105728263c2f7a16910f2e87a8cd32a77650b0f85b943d3e661105249d9f43de220fd3e219110c16061703050e5f10e2f7a0a63047e85b14e0421f831f9997bd2888708f92a245e10e2c9216a905ca5a10e19666de906798782c3f656043858985c4cff0765830bde57e0eecd217bcb7c1c59242f7a0cb322c182d742eba1f5d1d708256c1ab6175b04c582e2c1096165b046d8296c12760b130b899960efcd24e68a2c1c2bb42c3a60592d819260e100216490bde832cceeb263051183858f43c7a0b130b898256c1ab6175b384697fc413160b8b04258252c11960c2b0b2d87f6c2d762887059582c6c14b615cb0fe487ecca4064f6906ca9756418c608f3373c8578c2e620d1d0f0e988641a860861317056c0e19661dbd3c928256c2eb6098b042585aec12760b130b899140c3f665d5924815140e2f7a16e3047e8298c92071e5d34025c40e196657592aac87ecc14c616e335d65b80e12b6175b04c58212c12760b132aac85c4ab4071fbd04fe9afc29407539535de85912a40717bd1f7d832ca84073a930fb69a3f2b807177f0b4f85f443eda1ec53370835c288070c010fde82dd42eea6ffca401c5ef43f7a086306318341411fa1f592d7e5bff6affa1e3ea7fed41f4173d77fd8b7182c4aaffb1ec50648985d28ffb0a8d04365eff62c320a1527d05aff611b21720a5fec29ec3df61e70a9fec7bec2bf60a7b06bd8339c3e4e4908a6fed51d494ea15ccaafec7ef415660ba30fd18e21ab3fb0c011b808792293fb0d073f7e829ec13a21efb06b85fbf618020d070b83829ec1af61efb04bd825c415621f40ad7ec7e0c18056afd8454877441ae172fd85b994ad2a5fb786d04528302285fb1f6d3e7eda3f47526369b068385c1c14f60d7b0593825ec2dce5f7cb47ec7bec2bf60a7b06bd831ec19ce1f272fbece70457fd6f7d8fdc85ee417320d9917d959df63c921efb04fd829ec3cf60d070ba38d0d41151637d84d8879c286fb1ec50ee883012bafb1fbd05598339c112e0c0306a985dca8afb09ab05d58262c3f1608db0b5d878ec69d5617d8f2482acc2daa1ed526605b9f6122e1fb505995d9f6152e169706bd87dec12f608873cf65a9f63f7a0ab306738225c18061773050187dcccd916c7d85a385d1c14f61e7b0683827ec8f69787d866882ea2b0fb17bd05b1823f45a2a1ddaa83ec76fc177e710904f7828fc16da09b10b0c9c824fb621efb18c897652b77b2f5d29ca5aef66eb21efaa5dec30043c920af10efb827dc142a1ec523545b6f62c92673506595d6f6100217bd28de824641a3209cf069782ee4e37b486d2bce546f63ba65c6d3b5e82b94142a0a4f04c79b9b2ed7b665d3eae9f9b4100216490bde832cc3cba165d31ae969b42c2a0915058a87b5c3b9e095f0f6f82b2413661db30baf9b5b4895209e50f7282ef43b7a0adf0f4f87b7413ba0a3d046f918f489ba0a011bf585c3411360c9b054d87a6c13160b8b0fc58292c129608cb046d832ac13961e3b0bd5823f41626171305ec8875454c20bb90b7c821c42e621619043082824dfb9463d8bde821f43dea164d044d8326c15361e9b04c582e2c3f160a4b0f4587f2c2cb608db0fed87cec3c961f4b04e5878ec2f560b130b8982b8c10c6621cb7eec20042f7a44dd0f90828046fd6170d044d8326c15361e9b04c582e2c3f160a4b04a58232c11b617cb06558296c2e7609cb0f1d85eac11fa0bf1062982c4c2e260bd910ea8a98410c60bb9067785be415aa08710b9882db4158a2b31043083474103a08f5266e9ee243ce14cdd8600827446f16521d0fa051376100217bd1f34823f46b02089b064d82a6c3d36098b05c587e2c14961e8b05ed878ec2f560b81058985c4c1a860b6304cc82ee2c6bb3ae1225485efafabb6d5d045f9a572dabb0c012aae85d04d2b9555dbcae9e97416be695cbcaec7ef43ffa695da8ae835743dbe5a6ca8aedf9742fbe) (ReplayFast.packedGroup 6 0xb090f2285b0cf9115ccbbac593d2414921ef125259032c460d44cb8600879241ae23ac10f7d87d0414f617f13da05032e12b60d5b05ad85d6c3eb6098b05c587e2c10960a4b05df87a2c185608db0b5d82cac19d60b1b052d82eac1276091b05b68e624bca617130589927f413f60863290197bd4ae4a1e7b27fe99fc4163e0d870ba39692c1a0a0c953e455692e1802628b0fde5292e18026995058f82794460e775904ad8356c16b61f5b30c585c4c1626098b05c587e2c14960bbf27fe8dfbc10c61e8b061582cac19d60b1b052d82eac12363989363e9f22c13f60c950f4a879ec1a0a544906c38248414060cd8bac5d2d4c3d16178b22198262c3f16095b21bc5262e171a1f6d3e99952cac317095b06ad85d6cc266098b05c58212c3f2615dd0f4a8236c2d7617bb049d87bcca5175203058958a2e3d06428b849083362f9171649065985cd4bb660d552a2487f24db7a08f3310c5622ec60a23073bac95d64dc05508ba78587dbc16de1ec5217e96de488a94f0bb1828e5aaee174cb3053f55c2e2ec20c9125859d6f4f5a60a7f318552c2e3ede4785302c98c2e2f867d34a185c57a43bd20be9061a878d41a6a31eb0615828ac2c56092b04c582e2c3f160a4b0455826ac11d6089b04ad828ec19760bbb0b75821ec2f160adb0edd975cc2f860b130b8982b8c10c65203240585d848966166f0f37856bc16da17d120e99765290174ff30b3785dfc1afe167f225998e24f7fa1dbea7f9d73cc15da6ef3060087ef43cde15af05b685f44142a455304fd857ec3cf60d7b0f138369c2ece16070524927cc135a0d210b418783293e71e49045e87b7410d21ebd061e87dcc487d6ef38bde912ccc7120bbf388482db4bca649fd050a93d24ae4a4ffd062482c7c141254f2ae79c2e343eda7d332c79952caa9e75db3047e8790c1a860c64ac79c30043f7a0ab30f498264c13fa16ff060f82b1413620a151cc4999d4fb6215fb053d835ec198e1607058b8312416660ab524649f222bae767b30fb7859bc3cde0b6f05b69d9cc2ec20c912eca9f15418f60b130b89829eca4061efb0ad7939ce3d8a5394bb39cc1ec142a4d6531398bbac88aa60010562856bcb0ca6884b139c5ef4a96617d10f629115414de0d71058985c4c3df615fb1438829ec1af608970b0382c5c41fa0a49045987bc417260b250f819bf02cf67396b058985c4ca40644b30bb098e24fa6679b30bbf992cc3b7d5db3840085ef416061f033d6082c943be20b80bcd9d32cce2120a7f05df8e624142a1efb0afd93d249ffa4e65053d835ec18920a49058f8225c162e0a090f78883f43e6608b30ba982e4c18ca1eb90592532ce3d8a0a153000552ce3d8a7cfcb259deff42cfd44b38bde87ee4da92243ab459c58acbf62396ab859c7ce4178550b384ca95112c16708152059c5864c0197f3394fd8e5aabe67163d20385bcce2f7a0cb304ad85d6c1316084b046d85aecc552093b0fd98590c13c65335047e5f4ce15660d73397e5b4cefda64940a699de5d4d5f975338450834c2aa6745330659594ce13162c1ca299c30ac1256098b0525828ec3b765632a899ddd642e25613386598256c2eb6098b042585aec12765633ad1987ecacc671e970bf985dcaf46757850b5d568ce1a8a09e30589528ce168e1747053d879ec18f60ce704239ee54b0e94c33854890004a86748f51b4d590ce61ba0a78a219c32cc3d16178b04c587e2c12b60a3b04dd82ef43b7a1e130679981d29fa708010bde859d43cea1f8ca3e9c2f744c3d7bd38b1e9cf12b7a709dd0f16858b41ac61f50a9e9c3004111a1f9d2dda94ff49bfa0b27050c829ec945266d306b85e74e100217bd048c83464169e17450adc5874e1ac60d12a0e9ca6448aa57ed38f739fdd43ef6177b3dca5db4e2e8a396b3ade59b4e3da25140a369d1ac412b57ad38ba29654ab5a70ad5051c8d1fcb30172d3840085ef42cea1e7504265f34e18024c8517df9e9043f0e08470623829ec3cf60d7b063d833ec150e0a6733a987d041962163906389b804401a0bf9173c59d4e2cb27ff0a3a9c5c1c5f7e0d7b0b738b8a296a763893ca95cd4e2b8a0ba4a9a9dc8242fa253950f5887de4b3fa306b062a90df43ec60cd8a2a9c2b14c6f979538f369654e1a4675bcb4a9c348cc7124e4cb8a9c58642fca66e104b85054e12f27c0d06bc5794e18f66f7504bd5394e2fa25652bb29c7b742cd15653860087ef46d360a19068385c1c3e0e5475053d835ec16f61efb05a3825ec1a8e167105588d07c3e8208d906068300c90a70c8d0f665c14e13626e00a829c7bec70fe4053853d8339c92815f93840087e64df824588bbc9c33042da157938bde82cfc75c2226b047e56e4e3b8a0924b5c9c262c3f160b5b3fc254e4e18fe0a910bb750e4e1356089b2b265764e18966388b6c9dae04eb7a0c1b2ac9dd984c711659397148dc34e6817993b77a9f88ab3270a6d0b36879b411be47750baf5864e2d462e2904518339c61ba0a7b11b45da4e2c3a095cab49d318cccc6175f0f369078c15b20939069c828e419de0d4532498263c86822afd0bf49f78cd1256493860087ef4112e3947054b5a24e3f7a0ab3107e9af8c2cba63131c46835e43f0e0c47053d835ec19ce0c270601831d43daa1e650bb98294ca9696313860087cd49a261f411c468a6029a271e490fde9684c1aca1709045485954dc260b5906018339c14f61e17048b82d4c1a656e138fde835e43f0e4be32a5a829ec13062246ad09c2acca8260d790fc3829ec2d8e15c705e287d9498d20c330ef99204aa8270c010fde82d6412420c03189c85e2290270c010fde835e43f0e08470523829ec3cf60b7b06738579c3c0e0c030bc1834842f116be39f999b68a97c71e4906b2826242e1251e332225f78e3f7a1fc526d187e1c14f60ce706018280cc746098b04f58306cc3c66b80a8f1c31a4115161e38ee98779283c71fbd0559825e43f0e084706238291c14f61e7b06bd82dec18f616c70ae38339c112e0a8704e387a5c184e1e071b4d9438c41fa)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17ff04bf82854e80e17613ade98164d54974078b0c87b142fa245fb0fdf9d62c1ade50532cfd823faa00f1e49055985c54112a0bcf05af8777c107e0cdf34fd82854dcb21713043187b142fa245fb0f0287d7c168e758b053d87ebc19ce49412519597ee85d66fbaa2fdc58643d8a4202acfdc2db41ae169fb8bb09d6f411221faea8fdc30043f7a68fb05ba87dd43c7e44fb0b62822442c3217d13e7d5ebee1ae209fb0f3d8369c155a0cad043187b74e2817cfbb72c85c4c10c60d3f05b6835c4c9f75b890556513ee18de758b2201828fad1f70c010fde921ec3e320899064c858bcdcf60a150f24858643d8a17d12cbd829e43f0e084706238291c14f61e7b06bd82dec1a0e17470afd8781c737e0c050624833a4d491597b8ba79b964eb16171306178218cf991417b850289dac2f2a7eaab73dc5d84eb7a08910ba7559ee3eda54b2b33ddc0848681467b840085ec410e208a10f98529ee2c921fc93c3d9fde42c621fd92a3d85cd418ca5b9305ca551ee146a587b343d83492f0f7451b0400561ee2b8a5780b43dc5b943b89487bbbf582e34dcb2171305899622c91766fbbba5d82ef412b60d5b05ad85d6c3eb6098b05c587e2c10960a4b0f45830ac2e560aab05b582bac2e36165b046d85aec16560cab0bf582c6c14b617bb05d5857ac2b96091b373c820042c920cb3298d87ecc2c16080b0f0591964c936784304f882aa42e6a0b81043885a84b0b574bb8659857743bba7a332f9487ecc3c16649aa45ddf4cc142a16490bde832cc2e260b13201d82ef412b60d5b0fad8262c17160a4b0f45830ac2e560b6b057587fac2cb608db0fed85aec165617eb058d8296c123652033c1d85acc18c608f305798578c1a8609430f219e8ecc432443b0fe49d0ec2e697a3b840085924887617353a1d87f2419aa09f10af882e042b8a090904325d0ee2c921f6906b48367288771fd52a6d5e0ee1966531b0fd98782c8cb278432a6d85cd2807715dd0eee9e8cc2c9217bd065987eccbe52160b040585b8c3c16095b06ad87d6ca892098b05c58292c3e060b030f45830ac2e560b6b0b8d8596c19d617eb048d87f248db6173505ca9db6c124a60d90ee25db6e10021df1336dd03a4170146db865985c4c16265f290b058202c12b60b5b04c587e2c1856172b0b2d82d2cd53554db8400859242f7a0cb33dcd85774a8d60bbd102f8256c1ab60b5b0b8982c4c13160b8b0fc58318c11e61e8b061585cac15560b6b057585c6c2cb608db0b5d82cac19560ceb058d8296c2f760bab0af5823f41a8609430f219a96cc4320a1d0fe485fd43f821e3d0f6083674d8321e090ee283492d4b708010b249616c3c7a49830fe485d84158215f105c0857143e4277c30b0c89eaca935585b8400859241b3a779b0fe4903a43c120b810ee282b043be27098bbcdc200413e215f1168b9d462f7370801065988c1c12b60d5b05ad85d6cdc06098b05c587e2c10961e8b061585cac2cb608db0b5d8296c1696093b0fd985c4c1626163d04059aa6ca63646593dcc82b04170216a1065083672d53716490eee9a10c3f9217610f34903a417c209e50b0c9700ca937498b32595926e2c9217bd06598256c2eb6544904c58212c10fa1e8b061585cac2e36165b157d8572c12761fc905899fde410160d9d207487c32a63717bd05de8817c88920d5b0b8985c0c16060b8b052d828728a3717b13bc987ec2b23716e505f85a46e10020b81059882b0413820870a08dc583c1a1e4a1b04db5b86e2f7a1713058997ca41ab6544905c585c0c1606416ca50dc3244f7fa0bf6a90dc32cc18b60a3b380d85c4c2bba08f30ff65d06e1966160b040587a72883717bd0b8982c4ca40659850af15c06e2f7a0c5b0eed828ec2e260b63058185c0c103977ebba758793cddd67deb060a85b1497d56bebbd358923297d70d4f0fc79a8acc0b2176139755f7ae63d63f2f06a785b141856162b04958262c3f160a4b044d828ec15b61dbb35b585c4ce6d60c1539755bbaed5d60d3518f587e3c191e46eb8b1587e2cb5d7178b34a95abae3f1e758b06475cbaea0a65433367558bae73120c4ea175d8164460e4e61377a5b3ae189e398904275d3aefad631eb1f97830ac2c56092b05718262c3f160a4b044d828ec15b61dbb0b899480c10c60a1539b590c2c2d8a4eab35b5c5d8450e23446b9b5c5ef4a4520cb2b1b5c301c80a6688cbeb5d55ac2ec275bd302c91e12ead749413860555aec756087f053f931ac14de0a150f62945aae2d7528b0b89545ae8cd61dbf0b0c85f44b9955e6b8559830141a0a0c750fbc8238c717d466b91839e9ae2f7a0cb304ad85d6c1316084b046d85aec12761713291482c4a98d708150b62941aaa8d70bbd102f8256c2e260b1304c58236c2d767102a835c5ef419667021282998c14460e775904ad85c4c1626098b05df85aec507e5d5905318fdaaa7571e7b0bfd58eaeeb166a2b11838256c2eb6098b04258236c2d76093b0b8982c4c10c60ae32901958ac102a16c527555faae1862083106045baae3c7a08e8a755c5864678a62ab295559aae131a086ca355c79242cb21e590f0683024e557086904d654aaea156752ab155c7ef415661fa306bf833fc3fde17d11cc4826c43df66c7d053d87814198e1f352afe542ae3f7a0ab30f498264c2efe0c1f0b7f964042fa209b129ca9b1f43df615fb053d835ec198e0b17059982ad42b6a1e45063c83412ea57702128299f8ac2cfe15ef3d20826c43e460aa332b09f9042c72375cbf15ce624737e1def06589ae84f481562bb11587dbc2c321ec5050a9c8aad45709dd102f9f4a2e457166f0be89f0aac457087f3ac582dbaf8570c010fde9732c460e095b06ad82d6c2eb6098b05c587e2c10961e6f046d85aec19560ceb054d824ec16da39892f29927f42e260b130f7d827ec2bf6086305719480c14f61e7b06bd856bc198e089706c385d1c2c0e0b1704d8883f418920a492f7a95c94175e1daf0b7296b2c11666273064a8341412420d83066c56b2e3f7a5a4b068299df43e6a) (ReplayFast.packedGroup 6 0xb4f04b79eb52e66f0c7f0f369e6b2c66f0a8b04e987ccafa6f455304f7574def4d67d290ede82ef41476163d166f514de3c9209710f7d829ec1a0e4ac92e5a544de1966161b05ad85cd42de609bcb71bc202c1a254e378bf682fb43de20b933920518de3f160b5b1183568de19660d23043783054f1ae41d72deb85b14460e095b06ad82d6c13160b8b0fc587f2c15561e6b0b2d85aec14b60a9b396993b5c3f6615dd0bf682fb43de20b930fc99d604123d5bd78f24825141a8a0b450fa285bbc990a2fbf3d20950cc3f0e0a7b0663824fc136270531e17822a42c7209d5121a85f8cc5b141d78bb09cb4cbdaf089b35c982a6a9daf16490659858f4153a169d0ba98202c19a60a0b050496a8c1b3e083904b482614b5a616eea66bc306c1236098b052587d6cff0978d78bf48877ab1af39c130005a35e3d320a24a46bd55d4180170d784aa85b3aa1af15e105265835e2c9e1fbf37ab9955abeaf0b6d11495bd5eeeb27d28a7abdd4cc100177578f629115aaeaf466b2b5359d5e17a2343ea3abc5c2416c97b578fde970b441fa15cd1ba09db243e65635797ae85e9a86af23071c5d9e9acd90d6d5785fd8301c18120a48aaabcf61416256557adcb9b21a8aaf0c7b1d60829ecdcf969579ce08dd0292af080105c0899943bc161578bde832cc11fa407132d68236a9caf17e50fca9a8a41491665784e89aff28caf206b0fc38311c148e0a7b06bd82dec1a0e15fb0f0389302b8af1fbd0ffe85c3c1a9e16ff322bc2714c1654457a69987922f0af0ce70b23830043f7a0979283a835e2c0af1e8b0bc58312c13161f8b0525828ec13761edb23cbc5c4ce6d60b12adcbce2ec460d6b978bde8256cc266098b06318994a872f6d970be795a9c2f1d6d97a74b8595cdd2d75978fde859c43df615fb053d835ec2f4e0ce706239250412f229bf0f618770c3f596e97ab538215a9d2f1ec50bde9a59c3e1e6c17043e8280ca92d6a978fde82acc3d2609930bbf85bfc183e3bef1cc49d3d469a22216aa4bc363c2c9e0d4f0f278213cde2e16b9204b85d84c0b24334a04bc3054a0a64ce706275bc5e191e75bd3ac585d843f1e1f6d0627830043f7a08bd3fba9794c85fa0c031ce087e74191a4e53372c88c1c7312171305898256c3df615fb063182b8c13160a7b06bd984cc3fb60cc70bd387d9c3e4e0a8f1eef8578c10da1ecd0ff9830343e7a1f4104ea85ce43c896c178bde87ef4c5ce72e704c58236c2d7608fd0fc18363c2c9e0d4f0f278213c189e0c8f3ade9d62c2ec21f8f3fba90bf41ada17d106018e704101a4e53372c9899c73127afb0b8982c4c88921efb0afd9480c15c64c670fb9829ec1af60a8f1eef82e1c198e0897353e87c9c41fa15d50f6687914151a17ad065c8274ca59172e784ad828ecf9cd62e78b5c8363cb9cd7ce7ba7382ef2b9cf78e729335b39ea0a64ce7aa198e622e9cf0cb30b8982c4c19e66c66bc73c5ef412b60b5b0bad8262c3f16084b046d82a6c127608fd05898250c3dc61e4f0b2794d9af6cf50530b3856d9ea0a65433247a8e624547d536786a78213c189e0a8f060a950ccfda6539524a09414c818a176105265659e2ed2787ab4b3c20042f7a56a7048c834642b9e0b2f045785abc2cfa0d7d05179ba9cd0ce16b9312a8586494cf1e2f3933d414c73115267ba2482ef2c4cf6e590aee85c4c16266c67b3649319e196616b30b05951243b7944678b2487f241262787ab433c2d3ceb7a1db90bb0827943dca0ccf0b6785e54ef4d4fa78f2e98fb2ef4f0ab30b0c85f44b34e1e2f1cc487bec13f61dfb053d879ec16f61e47044b85d1c144e1f79107e8781418ea08e3297a5669e160a0cb3372c88c1c1626095b2a248262c2d665870b753c2b94102a1db905a755a9ed90e6f830bb08285415da6e590b8982c4c10c60ae32c45997ecf14e161d24815329e2ee61f3d041e821b43c9a09acbc53c30043f7a0b8d3ac588c1c12b60d5b04c582e2c11960c2b0b958236c2d761f4b05959480c8d0e46c732939589c16ea1f750f1f831bc1a7e0b6d0be885b142c327afab293c30043f7a1f19064c8795c179e1f2f0b1785d3c125e08cf0be885b1413626c7d13b55589e18021e492a1387e44116e1eb7051b878dc2eae0d5705b685b142c320d710f7d9014caa0154278f2487ef415665ac70fb7859bc16de0d6f0fd7879bc2b5e17d105b6858643d8a09b106b8927f43df61dfb053d82dec2d0e0cc7044b8265c144e20fd28e3822a413aa1e45063a82954cf0e177304e98570c938f0b0b3e68963c2a38f16490654831543f920c750f1e8795415aa08e90f0482eba8d8f0801045082cc2b58f0c010fde82acc117a16c5062e9151c3d260d930f39825cc2ce6177f0b7f8307cbca616190be882db4731209b10f7d827ec2bf60a7b0f3d835ec2f4e1f670bfd8271c3c4e0da70b0398e542d3e554733be87cf42cb246ab043687d0412c21788aaa3c59243cd24046a2a3d451c9c8e1ddf066f85b7cbc8e0aeea8a3c27fc12fe08ff0bf79791ea0a6161929ca5391e908e50533810999ece08e167f0af79c14cf9a6213f24a0828cc126609d5067382b9c2dce0a7b0f3d835ec3f8e0d97054b99e1c18e948478b0c98aaae08f50533810999ecb30d404784ea87f24c70e1ddd0b4a857c41182787cb3c3c792415661f35062a82954115217730b9e8322ac70f0c01063d8331c3e8216390f225361e168e1747053d879ec19ce08471d825661e3c9217d11cdf8e6243bde0cb13e6985ac492821f2304548339c711a0c552b9a51a1e18021e49057885bc43bee17f70b3b858643d8a53952e43dcec42f116c87860087924ba0e7a070fc88214418a21f81061482854fe0e17613ade98164e5497f0785769b9642e2608630b0c87b1418e209fb0afd879ec1af617fb0ba38581c3c0a0a490bca83022ba0f0c010f248350416820af10b78834a416521e0f0b8782854ac0e08493b03831dceb164bbcaf03db9642e2665fb05895d81e2d8a636aab03c5d84eb7a605931525e81ea00e51fb0f97822fc13fe))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x485f8ef187b4ccf0d505f865982acc18ea5e6b0f2a85a64bb3e1f7904f7878142db208e30edc8edac2ee609ab0b9a87fcc13161e95126f5767e18021e490559827542baa08a90bb9820f411c617f30b348294c8515519f8f2482acc117a39c12a5994f4cb1ae429f04548315418ea5e6b3db785fe43ef209b10bc285754994d429f8fde82acc3d62609f0f9a829542ee6173d04f485a24151a1ecd0436820343bc60c02b04fc31d4f6de09d50fbc57c7e3b6a08b50b5a87f9417ca0a150f2785a3c3d1e178f06a794dbc109e636f0f7d827ec2bf60a7b0f3d835ec18f61e4706638339c1b0e17470f93983dc3f1e54c10fb68e704189e0801047c85f44f6de1f790582826c4d7de16950af887774c83e74ef37be8236c1316174b069582ea419820cd0b20fc2004196609ab06d582eac13160b8b0fc585aec3e960b2b052d8586c1752173506688770416aa0a1d0fc987ecad7df61ef37be85924196609ab05d58262c3f160c2b05758236c2d761fc92877835543c121e3d0632944dc19a61fb2b0f7c5924d5de74ef04d58262c11960c2b0b9591b1c3f920d550f049baaad5df1649066d82b6c17161f8b0b1587f241aaa1e090f1e95dbae9df17bd0fde943bc3b72169905cc8341411fa1f632d7e543be2f7a1fbd056c877643c8a08fd05f18280c1805576f866587cac8d8e08e8bdb7c30043f7a1e05060287d8cb4dd536f8b369afaac6df6d6f0fc79e54c2ec262eab6b7c7db47526081106889530418f60c4f053d945bc92df098705a394d4aa2df1e4704a3829ec1af61efb04bd953046901766f8408967f2acdf172d0fd6599be1a3e169f2fbe85c7ab4df0cd9060182c8490a5726fb654826aaa4df1dd119c6835c284df0c010fde85d043e320899064c82a64176e1dcf0fe785cbc195e1eaf04d78210418821efd0efe96ebc111e1e5d0617879b4c1ee0d3523758c7aab75f542f2c1792ebee35e0ae5069a827943dca088f056787b3cc36e43b73e3b9dedc14f60c07048b83124994a7a2eb8d7c7924111e0a150f62824bcd95e61b7369799abcfa5e71b6b357c5e54d55e71b72d57c2db455256aaf84fd857ec3cf60d7b0bfd8581c14920aed06045b2be63d60c2b0b15824ac13161f8b0525828ec15b61dbb2e9798cbc2c5e722f0be89f4bc4ed61795043185c4c3cda0c2f06488ea4c8d526bb504fd94eac1811632f8b369e2dc7e5d7d2fb91797adaba5f1e493697c20a415661dd12e1783154671a0ab5060282d1c2e8e0a7b0f3d8341c178e0a07068b87ccc2e16630f38298312412ca0bd4bd17c7924156663370b8493302e45f1e4905a39b1f414f61eb13da0570be18aa437d05a39bec42e8d542f85769e0bc142a088ebc17da0bcb05f161904475a0be8cee502f04475c0be13627ab6a817dac3cc61e528f33a7877a4186a1e3518f5830ac1456162b0f158262c17161f8b0425826ac14d608eb0665825ac2f16176b056d831acb39e1ec5062a947dab39f46cf0fe29f6dcdaae0b79053d87b14ef6e774f0f678233c2db217b927ab832128d9f08010bde82acc10260acf2e3b87b3c829e16d90aec87764119e0b81047e82b142f326e81061785e54ee9e0a7b0f7d82d1c3d8e08171d4982814154a09f306715dd3e3c920d07147e59d3ec1ee0c2f29279a93c86ae0a6d0b36824bc2c5e1ec53b3b9ba3c154a0ca50b19831d43f8e0c270513829ec1af60b7b06838581c3bf667c8a0a7c30ac1456162b04c582e2c3f1609ab0b7585e2c2ed615c533fb5a93e3c9208290f6294bdaa49f0c950f5a856d418aa43570536859b4125e162f374787f14b8ee08550f6794e3c14f61efb06038245c65260c4905248233c14121f250b6c82554166617350ba98306c63720c64a9c7c792415660d070b438331c112e08a9235b85dcc3d6208cf0b9e85b6412aa09e90b9a828241836098b05b582bace6a56e8f8f249b55c14f60d07045487ac412e209fb0f3d91aa42ff60c08a947c5fa412da75bd1a7d87a2c2f160c4b04c587e2c14960a3b04dd87b6c1626171305718218ca406736b0467858bc118a0c450663829ec17f60c0705a3905ec14916b0f8f2a87cd4196a590f3187c5d84861f0c9130db830bc63d61e6d0615858ac13161f8b0bc590e4ab21f08010bde82ec4f5ee1e3518f5830ac1456162b0f15824ac13160b8b0fc58212c149609ab0535823ac12d616eb0bc585dac15b60c6b0edd947dce7ee1fc53ddb857143d9e67f70aec85b643bb20b810467823f413aa179933709ba04185e3293049759fde100217b921e082e94c7120ca124ab5cfde3c920cb305679b55cfb6e0a7b05bc8341c82ee08a90fb985b5413aa1fb30f678233c2db22126a8fbc7924102608290ee890df4671a174706b8879ec3fce7cf704d15ebde3c9260f70617973dc105252f78ee88ce341ae27cf78bb6824bab9ef1e4921ab829b4125e50f736ab829ec1a0e08a90f5882ba4760e0970a87bdeedc81ed60f78f369d62a81ef1e49061790d5c14da092f3b3b83294154a1e530419905dc14f61efb0603825c465260c4906748a304160e17070f3d835ec100e17c70f338599c3d120bd50676822341a7a179ca0bbc792415660d07044b95b24115176778f2487b1cbf9209c6a33bc34d413ca1ee5044782b3c3d9e61b721db971dcf8ef1f353ddb571de3c920ab33bdb829ec180e1ec7062485c2411520b070443879ec3ef61dc70b4b85d94106609d3347a82a92ef6f1e4906838571c8eae08a8bddbc79242daa617d04548794c1a0e7729055250ede3fe24e56bedbc20043d321db93d6087ee417020ac106609a35c3df21dc50b6c85de2e36f162f0b3690d5ac36f176106489e54c185d5eb78be883012dd6f09e30faa85cd41a165e81060d51ade136245b4bd5bc79242fa253950f7d8ce3414f60829173c50ade138a4656be5bc236c15b6098b0fc58256c2c5609bb379b512deba6e0cb2bc5bdcdac2e2558b78b24832cc3c2a0915068a82c542e920ac904d98abf2de6f1649065993354f2495737b1ab87eb2ce6f1e6d069185ebc2ede) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x95778e0c2244a0a5b1c1f7608262c17960bf10fe2b3d042f12160706bd857ecb55e1636f760c236c2d765203143882d5c2ec216372e43ac203cd8317bd051d878ec13161f8b046d82a6c11fa0b0d0b1b829342ec217890f629cec4b55d92c1d160ad1041475a2c18f24832cc156608bd0b898218c11e61ec50be8b910413160bcb062d82fc417da1fc5047ab3d042c6e0b6d1cc487bec13f61dfb053d879ec16f61e47044b85d1c1b4e17670513883f42ee609ad061e829a460d60c750aea87de39e8366550f0885f84bb2a0c7b04bd99d7c2c6da7418b24879242f7a1fbd0659822f4177a6beb04ad8356c16b6175b0fad912a47176098b05c587e2c10960a4b0bb087fac11b60a5b05d5824ec123608fd0b8982c4c3f0608630579823cc15c61ee30b9a87fb417da1e550f78823d4872e1f37055b83324186e0b570b1b83354118a7f750be882db413620c030b389b1f43df609fb053d879ec1a0e0cc7067d8369c2ece369b0f229995c135a3d91061e829a412ae74ef240187d5ba48308010b24832cc2ee21f71067887b243c020d4960c0b6e042d6615dd7c20b51056883098b72207510618b67cc1290d791062f7a165b046d89f241339f8418bde8258c7176457d04ca85c4c177a0a3b0b1d941042fd2098b05c587e4c3f56165b046d8276c3e960cab0b358296c11fa17ed3e60bb20411a215f90efc85de410b209d9046185e342f71db818bde832cd3b020a3b049d8262c109608db0b5d87eec2eb6a381847e87ecc2dc6163d5ec0c76f4186a0d0acec0c32cc16269581203887ecc3d760b8b0f2dbb2032b0317bd06598582c2dc608fd066d82e2c3cb61e9cccc0c5ef41966089b054d8262c3f1608db0b5d878ec11fa77fd0fd9706063dea92810659a5a042e260b131faf8598ca436098b0b2d85aece8361fb2cb40c32cc1476163b049d8262c1716084b0b2d85aec3f760a5b0bad87ecc2fda741b6c409ae13250315dd0bc98318c3fda17131ec28296b79030cb30f1a85bcc1779ec81b4c285ef35903089b054d8262c3f161e3b0b2d8236c3fb616bb220d712062f7a0c650eec87d0ca1add881861a82af41a15e8818b1e8342b510356a70bc78223c2b6e6d96d840c57a4a729d08184058790c80e1e08184c587e2c3d166952c040c27157e01ff01b1c4959337e0316b931aa8205455f9ef0186d198aab5e030cb30b598582c42d1f701853cadc063f0e0847053d879ecee9e1747062a90df3f603177b3bab6ec061ae209710ee89d1d3d6030c010f2487e4410a20c51045b85d5c15220c710f7d827ec14f61e7b06638339c2e8e2e292a80822d42d6a0845043c83013aa0347531b4d6540611b61edb04c58292c18964392fc80d9dd48001b90184d2b4803b20359a32f1166406138a4aa2f480c2acc192e6632e480c28eca4360b1325c297ca3a2031ea304e66440613620b6d2b9b96abb82030b7105db82ddc19ee080f0b078343c3dee4c3f05fb638063cc60bdd2be46d8062c9259670fe46580616c6587d336482f6c2dc65556fd00c20042c92099106c885ec3d40316cb0ae5b28061316084b0b5d85d6cd709d2018b24832cc1a2a0b1506bbbf0030403098b19cf7f0062e920ac904d995a4c2f5dec01b5f5ab007a80231eae600c57743bbaf4018fd9823543f91d4018615858ac1256098b0fc58292c14760adb0edd98cbb30030b8b043d7a00618021e4923ba8b8a42cfe0ce70b7387b9c14f60d7b0fbd87bec2e0e177b04b8835c415621eb11afe59ffe1802341d0fde5effe1476098b0b5d9ae1297ff09370ffb8eb8412b60b5b0fad8262c3f160a4b0f45857ac12364b5331e25e7fe17e20a1cacffc792415664eff045487fc417a21f951e35831d4107a52f4a77fc2acc3d6217090b6a827a418ea173d347a5abfe18021e490559822a42e1216d5263485e2418ea0c090ef982fcc1a4209aca27fc5924196649411035825e4990a7db50b4c82b64f81a09ef05cf82c7c12aa0a9522a08306c1436091b04c582e2c14960c2b057585aec19d61f5b2cbf87f242be21ddd0592826f43f266074acbfc32cc3c121e3d0632905141379617f847c87b14e17e0a6f203f82794163e467f29b7876fa8cff5e530be89fdd473120b6d0f7d827ec2bf61dfb24fe829ec3cf60d7b05bd8791c2d8e1de7044b85d1c138e16070513883f4e37e5724a03fd5d5c14da166d24fe876fc507e5e530be89fdd43df609fb0afd877ec14f61e7b06bd82dec3c8e16c70ef38225c2e8e09c70b038289c41fa78bf38df902fc163d71bf860087ef415661795063a979ac2eb21f590fa08300c3d1a4cbf289f87fc42f8a16a50bc48794c3c660c330f3085dcc3e160bc2a65fc79241152417704ea8238cdc6178bfaf7a95c94173e543f058f5c2fe91ea505329b78a0fa817f1e490b5c958fc173e57570536859b493fa1dbf141f85f443df609fb0efd829ec3cf60b7b0f2385b1c112e1747051382f1441fa513f045485b542e120c75052a931a2a27f0ab3062a831d415aa1ed50fbc85dcc11c6306aab1fc2694a6de60f7211f82efc2cfe16ff311f9cd7c85f9623f8f2e8313a847f543f0bbf876fcd87f084f261fc32443cba7bfcaa1fc7ef419660ab305b69837c3d26099304fe829fca2de17d106a79cd7cee161e5d23548e624ccea09fb0afd829ec3cf60d7b06638361c2e8e1607058b9692c18920b33050482ad42b6a0c05068287de410c60b0504d89237c15c60913051d878ec1276098b0fc58212c11960c2b0b9585aec17561e1b37be91b1ca9be17d506aa82d54510e1fb30fc994102a9bf16490b9a85a543d2a1fc9157d823a291bf0c010f2287984b1e160dfbeaf9cd7c3f1e5d950bf08784418f6097b33afc29ec1af61efb04c382d1c128e5352b9afd530419220c7b17ae98dbafabf7f751cc487bec13f615fb0efd829ec3cf60d7b05bd87fec1a0e16870f2385e9c3ece089704cb82a1c1b0e174706d387a5c3e4e0a27107e87924156617d128cf87e3ca0be1f35052a831542ee608a90f5885cf4f9a2485f3f4485f8cb1e1) (ReplayFast.packedGroup 6 0x1e0d0be894fd3daa344a90b268226c13160c2b4f086d546100216490bde87a441b220b9105cb8295c2dae1dd7069b87cdc156e16010580ab9442ec2164d054d87a6c3f160a4b0f1d85eac2e261f030fdc9995412adae518b0ea1245b2221ec50659a81441476163b0f1d8262c17161f8b0f3585aec3f7617bb054d9ae143f1a15e90f1a834343f2e1637050aa11443f66163d0f5e82774186e398905b687bec3bf60a7b05bd85e9c3ece08970513883f5f0a184518aee905e3f0a30ab3045e87fcc2c7a293f0bb9af60416ae0ae304d8821b43e7a09d52670681462f7a171305898fd7c10c60c63058187c0c15c60c370be8858dc19660b6d2f29ad64411360c9b0f4d8262c17160a4b0b2d8236c2d760ceb0bd597ca43f6652030af4878d43fe6163d05ab87e5c3d7ad711050a919fc1a1a1f57054e87bb41649b5918600832cc3f1a164d0686baa4413620ab10f5882d5c3e825a330fd985aec3d7609bb04c582e2c3f160d4b0475825ac2ed6b69105de87b755d2216190fcb6ba4618025aaf29fa82c84cef9b6918af4830d43c6a5aaf0af083214cefa16d90bac877142c4a1f56f548c30043c9216710f7d827ec2bf60a7b0f3d835ec1a0e17a70f138369c2c0e369b0436828f43d7a1edd04d687e5c3c1a0a15059083484cefa16e90bc4612462f7a0cb304ad82d6c2eb67a6b04c587e2c10961637061b85aec17560a9b049d87e342e260b1306868318c3e066b97057187ecc16ae1ff30462b5c463f7a08bd05b69fdd42fa209b10601859c43df60a7b066385e9c3ece086d0f9e827543c8a0ad90f1c876e412adc3118400859242f7aae114cc0be44413ba7a6b150f833d5d8021ebd04c885e44c2ae1e2d04a19555c10b5f911d088ac445d221d9118bf4ba805f401e9118bde832cc11b616bb0fdda8e036223098b051d85c4c11f29600d088ce2eca891c111bf699d3d4bca6756adf08c2714158a15aecf08cc7ac460dee11a5608c7ab5c230cb30b5987dcc2bbaaea178708817cbab2171305898218c12c60ae37a08a7f85f822aaa16508cc7ac2b6e162b0495828543f160a4b056d876eca4064686fe08c5d84c0b231eb0adb858ac11221f8b2d75831dbe8230c010fde87c6419321e570fdb82f3c3e5e162f0f6285f444ed60b47053d8341c6d36a0110bb08223c1122430f0ba7680462fa2276b0ba3879ec13f65aaf049767f86100217bd4470857a4186a31eb0615828ac2c56092b04c582e2c3f160a4b0455823ac1136095b0b7585e2c2ed60adb34a9876ec50e21ebd047e9480cbf261761051e858741a3a1e1d0fc18350c3f1a0c65047a827d42bda1dc505c0976043e42c6e17f70bdb843bbe083f3c3a87ebc15de16df066f8e2342d8a17d12829826c49b0e3a46ff70c30043f7a17750fba878fc3dde0d3f0462a4403edc38ae10bff835bc2c9e44750b629451b8dc30c010f2487e4414a20a370bab878dc118a0b6d3d7d62b87ce421ec57e708353c3ede0c1f0b4f8597d05c30a1534207f38719c284e10f8f8313c3bde1f9f7270879bb19c3179f0af785c7c2cde084f7270c2f94cffe0a39100661386b55e0b6d0f7d9fa2414f609b1049385e9ccd5588e1b8de90e5be1c308010b2485ef43d22099105c885e44172e0a570b6b8775c1a6e1f37055b8580416028e01061bae5841476163b0f1d824ec13160b8b0fc58212c16d60aeb046d833ac16960a9b0bad823f4177a1ebd068e878742bd217e9061a858dc149a1f8d0fcbb12042ec215e10af6828543b8a35f321c082d5c3eae08c5233f6e5861966171305898218c15e608f304b182b8d50c2098b06a5826ac11d6089b04ad9cb9c3d7a15e90bf4830d43f2e0a150f6285f4584c20cdb0b6d82e2c109616eb0fb5834743c3a1637052687e342ec215e10af6919fc3eae0b2521c087ae418ca1dc4e130c79242f7a08bd047e8a1c412860d430bb0857842c6e1f8d0edc96abc16da08f50b4c827eccefa1e7b04148369c2ece0c3d04d66a1863c9217bd05598236c2d7608fd290182c343f060b570b1b823151b4215e9584087e5c3df609fb0afd877ec142a17d104d882db414f61e7b06bd82dec18f60d070b4385b1c112e0997353e85fec1b4e160705139765441fa15d5233f9414c18ea0bc5062a99e1c11526aff24e3636863c9208bd05de95ca41ab60b5b0bb082e2c3f160ceb054d85f4413620b6d3fba87e34d8fa1671047a857b413f61e7b06d385d9c135a0c3d05349200c1a0a76b50fab6ba87ad420b97052b85b5c3baecaa0eb50c32cc40be5d590b8982c4c11e6096379508262c185631eb5550dc6f55101caa18f48834dd4941f2a184008226c18b672e705f68c7ac13ea0a2b0b15824ac17161f8b05258796c1076178b056d876ec1702287106509106b4943a7410af4877a417d20c357390b7484156e3f2f18f58817c18560a2b0b15824ac13160b8b0fc58292c1136095b04158796c1076178b056d876ec50e21ebd220d96034b545e7218fde82acc1b461f3756008fcbc63d6205f0615858ac1256171304c587e2c1496089b056d876ec3d8a2871290185d84c555dd218400859242f7a882174108c7ac132217910fcba3804142a0c375c108262c11b616bb047e87e0c2c6e0b6d5b10858ec3c76093b05c587e2c10960a5b054d85d6c3fda1ebd0fc987d5dc882089d052687b142ec2467edb10c79242f7a0cb30b8982c4c69d6086304799480c12861fed05ab87b142fa25395052d826c43df609fb0afd82e2c14f61e7b06bd8326c1ab60c7b353e8369c2c0e1f8d722087af4bb2a15d5047a82824147a17893955972d370430a3b290d8258c2e25e82186158bbac1316d440c410c20043de2c7c11f978c7ac40be0c2b0515858ac1256098b05c587e2c1496089b0f2d820ec2f160adb0edd8a1c488360ac1168b71f06100216490bde826442f221601058087e5d1c020a15061ba4b041412e6c10b8982c4c3d8ab1c1044d8326c3d36098b05c58292c3f960aeb046d85aec2f9617ab0684823f4a4060bf106a182d5c2c6e17a529ca820943b72))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fbd0b0cb26257d1285898f8c8226419321f2f0b178233ce05e092ee4c4c2acc117e0abf0adf878fc3dde0d3f7f7097d5c2fc668c90f7d6fa263f7a0ab34378b3a25de02f888e744c7ef415661e9306c985dfc183e16ff2fab827ec3cf609c731ca85a7d35132307040085ef412b60d5b05adb6c2413160b8b0fc587a2c16d60aeb046d832ac19d60a9b047e97e4c161a1f8d0f6087e4c17021625065082a843b8a0ad306327e22691ea50536444859fc2bdea88984d8a642391135aaf1cdf877bc19627cd324a087c8c19ce0ae715028e23414f61e7b04998dfe4401a1fc70403828e46c39b7098f278593c2f1e0d4f05478223c109e0c1560888313bb61317bd04ad82d6c13161f8b046d82a6c590208fce984c2244189e084f0f278593c2f1e0d4f05478223cf72a0c15063d950ccb7798d0985ee8798c798e0bbcea84c20042c92bdf15bf8b9824136e900904c885e45ec1199098f249414ce0a60c7104548274413aa81090fc398b6414f617e331c36042618027a4124a087c8c15461ee7321987dec2c726ca4fb04c277419ea248d1663878b3cc130a157d048295c176e9008fd04ec02564128a090448a48243bae0cf748046282612ae087748046c8263d221797480464826180216194e04a40241a6e1f37055bbd02416ad9c0986008203c2c1e0d0f053bbd026f9a670212829925043e460aa3067387b9c14f61f7b047d8321c3f0e08670bbd99d4c5f0e6432d804c5b5c16ee90098bdea7fc43b7a792505ad823f43f160b0d1d0f67fc61966243f0b1e85f743f6646d305de6dfc618021e4906a082d0415e216f10f0785c3c2cee0c77060a856dc112216190bc48301c3c0e0a7b05bd8339c148e4941103587964e501bdf1fc78ad7c41476093b04c58212c2eb6e910faf8c22442b6db5f1840085ef419669af1203887ecccd9216bb0f098262c12860d4b044d8256d85e21f8d052682ef43b7a1ec10eeeb5bc383e30bcf05af8777c107e16df066f87ebc15de0c1505b685f4413627b66eb78c20042bc21701121f69bc616da7596e378c368c908d86f18bff9451c1addbaf1860a91a1c2b6d9af1f9788262c12b61ddb5780876f3e5e317bd046d87eec11fa16e3744068bc7e3825394e178c7a44172e0a570b6b8775c1a6e1f37055b82d5c12ae0c370b1b830541362c1112a199c82453227b94fc78c32cda962d0f10f0982d8ccd920bdb060582e2c1ab61dbce878c32cc1476093b04c58212c2d76175b0fd98302c3b799f718400859242f7a0cb3561885d4dcb620c810f48826441b220b910bc882e5c14ae16d70eeb834dc3e6e0ab70b0082c041692bc717a5885ef4196616b30fb9a3804186e91710b8982c4c19e609630f21823f411b60cdb04c582e2c1a96089b04ad9cb9c12d6083b045d87af42fd20c350b6987c74149a8fb10af1645c62f7a0ab3051d878ec1276098b0fc58212c3cd608db054d85d6c11fa1e4305a185d0c149a16850b1b85d8416ae15dd0f5e82ef4147a15e905b682b1415a63481066b87bec15aa0a7b044b883f42ee617e329646f1c62f7a087d52388318c2e26163b049d82e2c109617bb0badaf20508a1a4718bde832cd6f621713058985c0c10161fb30b5d87aec13160b8b06a58226c12b6096b041d822ec3f1a164d0b6987c743b7a15e30bf4830d51f630c850b6c857836f6317bd0659828ec2c761e3b049d8262c17161f8b042582aac3cd616bb0be58296c16960bab054d85d6c3f660c0b149f876f42fd21ef50fc685934163a0cd30af0830e43b72088305cc82fc41039e5b184008592419669e3105b885dc43ee208f1067885e5c176e0b77067b8203c2c1e0d0f0f0085c041a9208c96698857a42fd20c350f1a826dc142ad8b16658aeac4f4d63f5f051d8262c2d761fb306058e343756315f75558878ec462a92b0d558c32cc2e260b130b318202c8a92701ac958c58ec17160a5b0f7a85934103a17610429879dc3d8a467f05fb732c62f7a0cb37a58f52c5c9620b12ea58c5ef5a1020cb2f258c28ec131608db0b5d823f43ea61fb2ec58c32cc2d66ac815198828ec2c761e3b04c582e2c3f1608cb0fd5879ac11b61f4b0655859ac19d60a5b05a582ead6e620bdd3e606dcc611a292810bde832cc11fa1e4305a185d0c3f1a0a4d0af08577487021fed0edc823ccda4215f927ab826142ef1a3318bde85c4c16261e6306318790c11fa08db04c5ae0839a6317bd0659ac4c42e260b133e948202c3c86993106318258c11fa2d153973664c619661fb3203885aec2cc6098b380d6c4c619660a3b049d8262c109616bb0bad82ef43b7a0c0b15c3678c79462e631051d824ec40be098b0425952a4b5523faaf318c5ef42e260b133e948790d554238bb0b318258cc2ae1dbce518c5ef419661de918f58fcbc2c56092b04058790c3f160a4b169f82b6c3b7636fb0b896b0c6100217bd0576b49058622087d050187bd56aa2ec0176a885d8529a2171305898218c18c60b030b3187c0c15c6aaa10af4830d463d60c2b0515858acaa66098b05c587e2dfdc2089b062d85aac2dd6178b34a987e342d420b810fec82b04103a171d0632b284573a2bdd132938777c107e78750fd782bbc2dbe0cdf04e29414cbeadbdd18f2482acd73a2eed1066e85b743e5e08ff04bfa23842fa20b6d0f62857a42d5a5b892d576e74618021e490f20825043f220851052887e04146e1e37447082db43d8a16710af4827ecf5f61e7b0f1387833dda3f4110400a23842bd20c350f1a8c7ac18560a2b0b15954cc13160b8b0fc5bfb8411d6089b062d8256c2d5616eb0bc59a54c3f1abe110b5082e043fb20ac1040e82c942e3a0c655268877bc3e3e1f9f0627a0b843cdd94d1851dbb844dcb1a4d1840085ef41966171305898218c18c60b030f8188c1c2bd20c350f1a8c7ac18560a2b0b15954cc13160b8b0fc5823ac11360c5b0b5585bac1076178b34a987e342bc616a10b0582e043fb21ebd046082b043dba081d059285c7418cac3510bcf857bc2e3e166f41708213b86a3398904fd879ec3c4e) (ReplayFast.packedGroup 6 0xe4190bb0bf065f7d2db090b8982c4c177a0cf36df47f0662f7a0cb327d6876f42c7a7bff0b8985c0c18c6164d0fd991ac41135e419cc0c8255c13ca1f970fab858ddb0331619600c660662d8a50532673858db903308010b24aafa42ee21f710678827242b928018e00cc7b148cfd8019a25bb5fa5f7d20b130bde98c1411fa1e4372208262c12b6c900ebf4fefa42e26166306319486c8d626e1afdf4c28ed9402093aedf4c5ef4d75a99811d506afa62c920cb340b4bb7a42eba1f5d1d7095e4c12b6175b04c58212c2cb6093b2fc182c4bdbd316490bde832cdc2d217616eb4858541a2a0b150f6b85ddc3b9e095f0f6f8577c2fbe17490564826cc131eaee925a9827843d160c4b75b48262c14960a3b0f6d85c4c11fa0b0d3b606bba62f7a17af5eb49bbd43d160c4b04c58292c14761edb0b89823f4161a76c1046f85ef41566098f75b482784ddea08e10bd787a2c1b160c4b04c582e2c149616cb060d8226c12b61ddb051d8332c10561e5b0f6d82ef42e260b130b62823f43dba0adf043182d8c15c609430f7187e0ced461f8d0677919ec1a12d901047a859448a82161f63b4858e43b622abf2fea825e410e61e53042a8211c3cf6e900e3b4c3004cffe298106bc87d04a8820846f5b4ef5a42f5e4b530f70826e43d16098b0ba5829ac3bb60a3b04688ab242e25bd698b0ca0203bad308010bde832cd20d229071c5d82ef43b7a6e590b8982c4cfa520cf30b05924a4128699810fd987e342d761ec104c582e0419421ded0b76b2403c2d316490659ad9a4c0b181698bde821f594d24fad1d7082ef43b7a16490659999a56cd31615068a82c543dae17770ee78257c3dbe15df0bef85d24159209b32951729a6196617616e348585413bebc6955509f4a4f4d63c9f106f8cb7b78d316632899771a62c920cb378348598c2e260a3b049d8262c10961e8b0bad92d4c75c28869372c83454162a1ed70bbb8773c3dbebba8c434c257ceeb1f069f0348257c3e7e9069b7abaaa83c0d38ba9051d824ec1316084b0f4585d6c96a63ae105de876f5cf521ed70bbb8773c3dbea7a8f3d4d1f4d5541a7a98b24832cc1a2a0b155dd4c577c2fbe17490564826cd320217aec5d4c5ef42e260b131faf8218c18c6170374d4bd6a555420d5d060785cbd935215e50f728279497fdf5a98bbb8773c3dbe15df0bef8237d935209e504c78587c2c321ec569147a6a63dae0b375550726a6100216490659b6aa555420d15058a8577c2fbe1749056485ebc11be16c5255187a2c13160bcb044d8256c3f1a1dbd6c80878757202521b0f4f82b04b235daa98b24832cc16ba175d0fae8eb8412b60d5b04c582e2c2cb608db052d9fe0b0553164906598774d5e520d5d05ae85d743eba0b37060785cbc13be1f3f0f7f877fc3d7a095b06ad85d6c13160b8b04258596c11b60a5b049d9810c128a0d450ba282fbc12de0c152a19923d43efea88904488293b5e5316490659a60a42c2a1e15048a83454162a0ad70f6b835dc2eee1dcf04af87b7c2bbe17df0ba482b24136608f9719474ca62bd217e9404078ca6131e17bd050abb0a42bd217e9059a87b15010217af5114be8a50252d12958948237de4521ef50bb099d242c9a3d690b8987a6c13161f03052587a2c2f566e80d894d08a47ebdd1298bdea98a411fa42296f1482c4b02531edb4a808292cbb25de298bde82c341a862a1f044d87a6c13160a4b0f4585eacc71217b8d314c2d8dd452da290b897e8a63bb6e0810bed768a6147655933ca47a8a62f7a08fd2c3e994cc11b5f229c9148587da453467f056f648a6173208530b12688a611d60ceb04c582e2c3d160dab064dbfc03d853d4290f62858657e0217af0ba29b64ba8531f450b9a8306c2c36098b0fc587a2c11b60a9b3cc9660a62f7a9f7104a283514168a17450fa282cd4106a163558a4821f5f79216d704eb82ddc3eee0bcf05af8777c107e1faf05778305549920d8f066f85b7c2c32a2f0fde4e772412ae0877063782dbc3ede0d5706b7831dc2e9ea4c90647859bc142a16190f37a91248cfe8ac90ed767727ce920a157864858741122161962e4a872416e20b97526491a1b8b930c010fde82dd43eea1dd7067b87bbd49921e3f069fb262416da5f570be88238cc9f5a1c9cba4b3b243d220d370f9b82adc16ae70215444858db9d93a4c953c487ef4156686f14a64be2243d260d930bbf85bfc731209fb0f3d8271cc72a169f4564c7bd41002630511838214c12b60d5b05ad8262c17161f8b0f45833ac15367e230fc685a847cca16c1056082c9329931fbd637882acb49930af505318f27dbe92834905de76326460e09dd04ad8356c13160b8b7ba47c32618021fbd0f8c8226419321e570fdb87cbc119e08917b8077d2612b60d5b1aaf8262c171617dd7ba4c266c10b60bcd0b1665d262f2e9c08f3a4c223c2f1e15b77ea482bd43f2e1e4f0b278353c151e09b7042b83054a86648f50627aa2242ec25ed70b2660d2617ba2f5efea4c30543c921e4f0b278353c151e08570427950cc91ead30928298e6fd4a9385490b589a9230a930c010f24832c42d6208a944a485964735a8108c4a4d361dc292437cd8a4f54243ee6c649772478526170a0d85053c8311cc5b20d7b05458309cf891ee49db24a39243f5ed248c724c22441b1ed248db24f492413ae1f7760f879926180285890fde719262f7a0bdd190f82ef412b60b5b04c587e2c11b60a9b047e8250c543dd2498bde85875c712f44905ee82ef412b60b5b04c587e2c11b60a9b047e82c34543df449c824a9125ebe2d30904488215b48930c6f06ab831dc2e9e166f0647856bc3cde5d950be88586413620b6d25fe831eb2093b3894bc4831bc16de1f6f06ab835bc18ee174f0b378323c3cde0a150b0c919fd35121daecbc4e9e2575e2bd88d3c4c30043c921e4104a087e4410a20a51045b87adc146e1e37060aa9bc367130b710bcbaf62410ede389840085924132217914684b0bc37b13b709050ab5624176e0cf704078583c1a1e667b4e04756261802)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dbef2bcf65e5dcf2c579e53c87e3df2f3165d062e9a013b2f317bd653c87e3c3dee161904eea5345d80217c33e69827bdbcf231eb1cbf830ac10868200ef3cc8c1dd2726f32f73cd8dad94f21f8f0f7b85864678a0c493bf585f0d9071a679f93c859b41ac6ca790f7b9d89529a2536f749cbe4e394f3de190be1beee3e4f3bc797e3cb09e413de1dbf608882efb84f31e6d7ddca51e3f8f317c34e3c6f1e7c8f2cc794e3ce51e43b7e6d3305df731e728f2f879743c87d5413c693b8ca3cc79b5bc31e4798be1b61e414dafbb97c3cc76fc16da0bbeec3cf9ee50f72e879865987e3c3b7e0bbf0f7b85864fda6b1b92f298e62482a67db5058f82e7c2dca44ff18f5830ac1256098b052582eec3b76ce590fd979ee63eaa09e349dca1ee63cdafbb9b9608236c19b60adb04c582e2c3f161f9b062d825ac2c56f718c9dcc76fc177e1ef73f69ac6e4bca641533eda82c7c173e163d054a85b9419a6f6b90685a62e463d5e5b985c6be2e414da166d535c8b8a4cb2616e706bd85c1d1371c9b98f0487f23137309c51b4dba00363731f870623829ec1af60c7b0683857ed6cb1feb98600b6ae43f79deb98fde83234151a0c035b5c8beac19cdf6b98b1e9badb6d730c010fde83034101a3f0cd35cc5b141522b4b91c3f8befc547ddab9bf699794ce9eab2b904bc83034101a2622d95cc30043f7a7ed32f299d3d41af29cb90f6683234151a3646ce5cc7c9ca8ea0d7b050c857ecceadf4b98afd9235b6973387f17df8fd3daa02c4b8d25cc320c2fe9c4b986b887ac47c7df8b98f51a89651172a438cc5ce60041455e8b984cd8216c179ae738c45cc32ccd7d6b639749c9b96413ba0bbd04ad85d6c1316084b0f4587f2c1856165b046d85aec3f7615cb0fd9b38e58e71e7398bde8580d5c71c7398b2485ef53fe2f93906b18298c2d8a08fd0fc19ef4defb240f905aa87f2414120d092d519ecd43e420a9123a9bd4e43cba0a8f1eef93214785df539ca9c90d04d11a0c48ca9cc2a3c3d1e0c4f3200b54046525f9398bde982d41a26f63924947a4e62f7a0cb30b5982f743cc632df05de982d412b60d5b04c582e2c133608db042d82f3411faae398481858b39c736f3304f19874bec7309036c646d8e6100216490bb887dc419e278410659826dc3cbaec3934ca9dd9413ba1e7705dea10e412b64e370ff68262c3bea1f930b2d85aecfe021fb30b1e903e3d8732111051187f0c11b6098b04ad82ef43b7a0bdd2f99690e75072d6590afb610e618b60a5b04c582e2c2d760d5b35c26a0e78072a038e41cc30041af209790b2c879643cc264810fa0680e6b72eaaa0e01ce39642d228fd8ffecc301c3c0e0a7b05bd831ec19ce0a47386063f6615da97d8fbecc2354e789b7d98b24955843f9197d98b24832cd29a289592dbc88444932ab4d90b6288c1c12b60d5b04c582e2c3d1608cb061585cac16d6165b0fed85aec3f760b2b067582c6c14b60bdb0bddb2b65b3b21e3d0b1e87f243f6616950af8a59643f266218ececc59242f7af6d90f4a87e4c73be7f0106218290d83b21fc90af89886383b308013a1d903a481f20b810f04877c43b8a0a1d0fe083493edb308010b2485ef419661fb32d428580d2cb28659068987f243be2080b0f0599b6b95b316490bde832cc3bba15dd0fe48abec3f666f332d4282354e78a47530b0190d041a266c056d2c98dac5a09b4d98400859242f7a0cb372acb356412b60d5b05ad85d6c3eb6098b05c587e2c10960a4b0f458232c18560aab05b582bac2cb61fbb0fa582cac19d617eb058d8296c17b617bb0af58572c12369d590fe49119d6c02787b3fbc858c416d20b81348dbf5647b7615dd0fd996a14e78a160306818780cdc6e4a7afeacc20043d821dc10438675663bba96592fbc96a139ab31dbd05de97ca43bba15dd114f8bbfbcab316bb0edd8262c1496174b0b658256c12561dbd05de877756c018959bd1988c1c12b60d5b1ffd8262c17164995061582dac11b61fbb0595859ac19d6a658e72cc5775ecb18e59eb2c8213becb31f9328596d9666d3648d6eb2cc5b14986596598eee857c50cb1a659ac3299894f04986598bde8240c3c060a1ced2cc32cc2bc61e0b0405823a481d20b30f92cc2c9c194e0a7b0fbd831ecf0ada2598b24857a43bd20be90548b61643f920c2b04c58256c1476945904e2b916550b19459aa92b916613ba1ebd121f8798cc16a339edc2cc214c1649d85984db82714cd420bf6d42cfe404109dc85991839c6f4d7d638bb5440741662c920cb30b0a87854122a0d15058a87b5c1aee09cf0ee78797c2bbe0bdf0bef85d24159209b34acc827155732166d0f369664c11be175f060a930cb57330c1569cc85f0c3d46de190baf74e673b3215e904c798d5501021e5d19e2825e4171a5062cecce3664171ade19326ab3c631b33175f054882b7ccd42098ecaccc5fa412da0c1574ccae6642d22098edcccc5d7cc9aade18ccccc248dbc31e999eb4c85d7c3d46098f0f2e9a654eeca161f0b62ae404c6d61e9f062485b9414121735060d8262c15d60ba50fd282b64c301d699840082e35bc3217c304919cb042c463587046d8336c3db60a31060a8262c17160a4b0b658306c11360c5b04ad82cec2dd60c4b0b9a876f57c326ef5056f859442d8ab9010f4f85b94131e161f0629afc6417021f210f50878c41b4209a10532833bc109a1753047ab1da43c720be3155f825e43ca654b4df8cc200413ea09c10426878741039cf19ac5b85864131df719840085924c60a15e90ef482fa4186ac119488ca74643f920b710bb8833c42f2e0bb705bb8203c2c1e0d0f04db83054138a08912160857dce4ce0bf6ce8cc20042c921e9104c8836441722179105cb8295c2dae0d370f9b82adcb482665504e2858dd12320c3704ee9ba831233c1113a7a82d5cfdaa0978c88cc59243bae0cf70fe4704662c920957043b87f237c336ef50438778662c9282a90572824d41a6a1fd5051ab20643d221dc905e482e5c14ae16d70eeb834dc3e6e0ab70659912dc186e) (ReplayFast.packedGroup 6 0x16193bacb3494460e095b06ad8262c1716099b0fa58216d5a4a0cf505e696f4b5a4b4a670517734962c92094911838256c16b6098b0fc58232c3cd60b4b05d582a6c2bc2e1250b89859343c5efc25309987d3d82220cf50517784962f861e2f0698b3894145e0cf56c648304c2d0a7cd30fa773897822274f52f299fdd43e9e7db5386b832134c4b1e4904a2835143e9e5053247a950cd5112a5496512c204c117a097106388e6fc13a208ed3180a0423844b7f7524a092c13f84bf37906596f097dc0a082eee12c29b42cda1e6d0f17828bc105ef425854899dd4182a8b78ca12c5ae42e8ae8250f36820bdb04a0c910f8776097f18a0a150f877a0963e1e99c50572828d42bca1ee504f285b3c199e4fa704178348cf2a671bd59bc827842c920cb33e229dd641626171372e28256c1ab6098b05c587f2c1336165b0b5d87d2c10b60a5b0b9d87ecc18a6160b040582f353b8a6d9704ee833d43c5a0a1d055496f4b3b8b1649252287be412921ddd055483424143a178d06ce797162c921dbd05de949b53fe274e704d487be3338b8b85050a8348c105eb4c50bb09e74c8c6e0baac8e2c293c191e168f252087a3c131e09b705c787e5c2e8af6c505d893c2cbe3df6c58b24825b4be3e0c230f118e5ac2c2608db066d82b6c13160b8b0fc58256c17761f2b0f8d8796c2c56c2c50eeeb26e53989c2c584de858f480e21e950fc987bcb398b16490eee857743f924071066993b53698bbe057c628323c987e1e6ed262e72e4bca67f752fbe7e3162e8af0c56c62f23143cba094ef462c5d6c90427f78e462c253cf7fa0afef862fd61411f2c94561a2b65154e8abf450fcb9eff42c6dbf45f7a282e3cf7fa093ef7a2edd15ee8a31eb3459ab003ee8bc10104db6dd17ce8a430b22fd857dbce8b567b042769d163cba4905388282e3ce4aa94d10b15824ac3d8a1f8b052582b6c3b76396b23cb8313de70a084ee1a2f65157a8a4905208d6f516100295450b4098c1472d61ec535f5830dc3edab3850b1b655171b0a093f261f82e3b8a8bdef958fc8e5abf28b1e5d278590d5bb28b098f0f2e9eff415bda945be5b8e5ab928b08010bde8360412320d190b8c8315c3b6e09cf048087c041afa87857b22827943e1e0ccf0f2ea4e13ec8b1f0f0f2ea4e14199ecb850b24832cdd402230745c29335c12b60d5b05ad8262c17161f8b061582bac2e36165b0b5d87eec3e960ceb05a582eac2b721de17bc285f543d2a1695157d87ecc3f92e045068585e94182616cf0f86adbe4cc220d9d0504825a41092787b0f78b632413da0924f022c5d4c19a636430b6799844ecfa20fd0f998245c14f60d0721a09768bef0b1649065985cd42c4a0a250fc9857c5e80187858bf4834d463d60c2b04c58352c13566d80e5c2c5f0d170b71bd0edc7ce162edab385bfba8e705b3099385b4ca967b473820ce70b73829ec1af60c070b8395653db0b1e9f04c793e9c2c3d8d85a785b2163eb0b0a6d0b36a0c158b0995858ee685734101adeb8e2c2ee6159ff2623f2a596e616d87ed985e34282b1413627f754e5c85f44d8fa4e530b38945bc93fa1efb04fd877ec14f61e7b05bd87fec2d0e17a70fb38225c132e0d8706d387a5c144e20fd478271a163c920ab30f6285f44feea5e534e5c9594ca2de398924fe87de43df609fb0efd829ec3cf60b7b0ffd85a1c178e17a70fb38225c132e0d870ba38369c144e20fd584287cd418aa0a550bca822a42ee6519f0f5885cf413d20c89242f9fa23610b0c010f2482acc18ea5e6b265f9edbc1052513f0bac82f543e821f0b0445b9be31e0b0ab36d8287cd42baa0ad5265f85dcca33e083d0f298238c2fe5db058f2482acc18ea0c55052a85e541152177328cf85cf42fc609d3064570c165a2a396ac182ce70419ce16e70f73829ec1af61f7b0f7d85c1c2ef6bbf8da82c352c135608eb6afc9bdf34a0b0c350f1a85af463d60c2b0515858ac13160b8b0fc58352c135608eb068d8316c2dd6178b056d9bdf52bf299f8df02c293c3cba7bfd0fbf7b8162d720c150f51b6fe5acb29604db02f8de41a8a0ceecb02c5b15500a0a6d4202b5014d11aaa057202af5e53009ea0599e2b20e3540b17bd06598224c15260bb30bd9832dc121e0b7f04a7af5e414921ef104ee87fb418b60a5b04c582e2c18560d5b15cf750163cba094f7202c7e5c149e098f43fc610161a8a176d0ef7ad3e4189d980586248a7f59071a8058b24a80142f920ad771bc835148ea68ff90677680172ff21f7f057f8b2ec3f2ed7f906a291d4d1ff20a8ee7fcc59b42cfd8ff9a6429e9044f0abbf8ebfccb2ed0ff197f98f2491d4ca0a6f4f95d8061fe6171e1f0f72dc6efe66d367756edfcc79242c52cbf90f2e8593b97f3164f0576827142c32e3f90bb6823fbc7f30c010fde8d08456421f41063d829ec3f0e0b2736ab8fe0412f215cd0ee199ffbabf31db94afcc20042f7a1eb90550877643bc208fd0560ae16333f367f70edc90f04184a0825557c8287363f308db056d87b6c13161f8b052585b2c2c560c4b39e477be6eb7a60571a7d7bbe62c92cc01065973be6f76a08fcc77cc57346e82deb8db7cc7a74153a16090f8679be6156247fcd37cc5b2c3b96098b05258236c2d760d3b23cb7abe6173279fed57ce92e42f79caf98558822246515f2f9bed887ac41562378b22659eec345f31efb06038d2043b6a0c48de7cc7b14b55ddcf98fde85964106216790682878e4e591f4f985dab540369f308150b0ca1de48ea6a8f917149864c119a1ee7063c87dec6602fb00d47cd3214f4821f870423829ec3cf60c7b0b7d8331c19f644570ba682535def216591b087bde618021f410b1c832c416c2243506389b8045cf20b090bc29d8030ef333c51a2c9e9047ab27e80cdbcdeb55bc31eb798ba482b241366bd68c5bcc2715fd71f3798579acde6bab26d9704b18ae13c6f3095f682c68de63cda9998e1bceb5e51af247850fc76f5e6868277650b838b1349281ad7984e2a99e5eaf18d798f36b29e3eaf3e5790b36879b4b6ce)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb4d57a6aeb2943f19b4d5e82a830fba9ab1e490559b81542d728f554eaa87c54112a0b7718f5830ac2c56092b04c587e2c14960a3b056d876ec3d8a396b56008fcbce2d616df066f82b8c15de09b1250163d563c920ab3066e85b74101e31eb0615858ac1256098b0fc58292c14760adb0edd87b1472d6ac010b899c5ac11fe097f043185fbc16da17d10b5696e24a7299d55e4aa87adc1a1e170f06a78c7ac1856162b04c587e2c13560a3b0bc582b6c72d6ac010b89912ccc712b854e4aac30043c92985518f5830ac2c56092b04c587e2c149609ab051d85e2c15b61dbb1cb5ab0047e5e171338b582b8c10c644b30bb098e24fa6682550fc88214418a208370bab878dc118a32930f7d827ec14f61e7b066385d1c4f0d8255e508ae1543f1e084f062782a3df18a17d10462826c42d6a1fe505f29b1f41a0a168f0f4785a656a09b855a18587975f2f1985585b885e5c2c1e09b7050aa4154171ad0558648be31320abdba50f7b78157af2a0b710bcb82ddc101e160f0687a7e5610ee09b7040a82245cb72ad7951bc87bdbaf2b1e4918f5858ac3f160adb56ca8275c3eee1ddf041f828a43f5e0d8f040a827141122bd950be19cb043ebe1e5d0b6f82bb567c9bd95d6008337c2dbe50535e7c6b6570b2a17370507827fc2ffe164f06b782245dc0aeea50fdf61657dd4aa29523c2830043c921dd3050aafa553d2a0af10b788783c18ee09f70bc487a8c138a1e5d34466fa563d6e87a50fb767a5618021e49534a87e4410a208b70fc0830a4106ef21506ab69a57e52a082d560085f0d952a1e5d554aaf85416ddaa95cb02ad313952b087f61bc829bbe52b7d33494a879758af19295a185bb815d929a295842b856dc1a9e1e4f064787e3c182ae404f64af0de48615ac95860087ef414ea0b750bba85f5c19ee16f705af822fc157e15bf768a857a43c6a0d3518f585e3c1856162b04958262c3f160a4b04d5823ac14760adb0eddb8c5418de0891040abba94147e7a850f51b4404ef4a0b2704538329c14f60b7b0fbd8225c3c0e17170b23883f4149208b3103587bc4172676b4f18ace5ad58020b130b899c5ac15c644b30bb0bfb83da2bb51553b2b6e942f1e0c91051f6d457e82a16b9060abba94147e1ea304e2b8f94f50a161904e682c9c3e4e08a7053d835ec16f60d070afd8781c18920a49146085db41a7dbe15b22b833fbbc2b1fbd055987a4c1326d7a4e70ac245c162e0a7b06bd831ec1a0ef4b8f30ac30043c9209410fc8821443e5208b70f5b87e0418520837042bbc8563cbab21584e28586415da0c7131b587bec13f615fb19808292414f61e7b06bd85fec162e52fcfa0af2165528aeea506ab87dbc18de0b6f063b835bd3349b8158f248275c3eee0b5f0eef820fc1452e7e50fd78363db74af9450faf6805672d6357f046d82b6cf24a21db04c587e2c4ffe174b0b658256c2c5609bb2f9aad803cfcb16b9060abba943ebe1ea305488363c3cba0aed65f26af961ada9584e5f2c5b7c138a161959f2c5db5c7f1d3e584fb828fdf6c9e3e58bc7a6d9347cb0c010fde87c6411320c99054c8795c3f6e0bcf0f97832bc135e084160f2aa7942d72eea506178223c102a16193e7ba67963d461e5d215b6a7962e9e088f0b0c909bc2f860d23061787975528a4baee0f2c5d85ddca174f3ca98223c19220c2ef772c5ae5dd4a4700e772c30043f7a094506a282d142e8a1f45497287c6411320c990f2b87edc179e1f2f046785d3d6e02d2e562d291c03a5cb0c15053c64b9716cad7650bc7bf39385cb1f6d3f3a87b33f9cb1e490559b43950eca1715044a87ddc3bbe083f0fd782bbd8b4a1f5f060a830043d4638ff25199e90419621f87053d831ec3e8216591cfe6c39613eefb64e872c30043c921f910428822dc3d6e0d570babb1694106eeb0105da87a8caa0216710bb6878dbaecb0d8f53b28215d0ec9a7658637b1694698d8765cdb2bcd93f6cb087f053fa4993b6cb0b8d6f0c66d961a9e15b70f278593dbd498b65e2d2b8d93e6cb1f6f05b7831dc1adea5a4f1b2c30048f0aed6504a087adc106e0d570b0cbac03dacb0a1574b2a1595cacab2650fb7829fc3d46dfa4f2b2c22fc18de9965051f615963c920b29063b827dd32cb1ea34e327a5963eee0b5f041f830043c921fbd05598204c142ab2650b8a822543bbe0a730faf87ebc15de1e5d0f51858648bf67a411c7f928cdffb20a490fc38211c19620a7b0f3d9ec0418f60c17067e87d0419c6301ad932f899410fe92658fdfb8e93c4cbfc654e32b8e943d460b6efe32c27fcad6adbf906b76719618021fbd050ab7e9530ca0b750bba828fcf50a1eef04e6858643e4e0d7b0afd8ca4c1a7d986586008792580ca0af10b788783c18ee09f70b0c87974c6d61788e032f8e9410fe1e5d2059833fbbf4b1fbd055987ff41326170f0fb7829fc3cba5900ebd2c2855d74a8d850fb7bba950f4b0a7f0f2e87a8cb8addba585c68348dbc31eba58bb0a4e94f5a675bd053f85f0c3cba7f94c9d2fba94f949e3a5840085ef5bd4aa5a50b3a879d41aea0d010440825f410de174572d2830fde34a0c9105c779697154a0cb2d2d2e16958b4b0b8d4dbc61697334a1745053798cd5e34999a5e0d2bc6951b0a0a6ee4d2f1514720e5e06f8d2ed31415ca0bb50ff282855434b0be548e2706962ec2bea5319a829bb7d4ba9453ade77a962d72cca557527ba96171aca78d752c774c182ae6a505c6be2e5dc0a169105c779a96100217bd0659b0de42cea1e7506ba834041102097d061fa2a97594a4fd3044d82a6c13161f8b0b5d82d6c3c761dbd05de85c4c1626160b19c36b2962f865a36e652c25141a8a0935060ab2295dc0a84a55852b1297f14a09eec252c5bbdf14b48f52a19b6296a0a698a5d444b28954a921e48e452d0d54688e0b8d5852deb550551d0a5840085ef41b021e19048c83464163216570edb85eddde4b15cf0be782cbc115ef7258b57824043e02167d4a1282d3cc4aafb24c392d36046c85fb25860aaf094171aa6250f8782ec4138a) (ReplayFast.packedGroup 6 0xfa8d71f282dc4101e0d0f060abe2e3f51b087779b26ea36106e1ef7587266a36171a928cf546c2cd43f2e178f0f878263c149e088f576a64a37ce1af48d7646a5c3410de0b4f043b8255c2f5ec5a4f646c786414ae1dcf0fe7b2433e91b17450447b5236100217bd597aa823414ea16750f3a835d43efa15d705eb823dc15ee1e5f0b9f87afc1a02088104beb9693411b08010bdeacbd5b74a0919068c82c6418ae16570edb85edc139e17cf6b86c2cbdee49970d8b5cb1c33ce1b0d2f059faefd38e1bb2f504e2a8c3415ae1ed70bbb8257c3dbe17df5b02b4164160a0c155d06950cc5ef9a30d8400acbd5b21a0a810b4087a44172e1dd7069b82addb6caeea5060a85f0c1a8a0b57247a950cd741af90dd97a932153149d90dd97ab4295921a0a75788672437dd4a09b767727c43617ae08f7057b85cfc3d7ecca550ea70437fbea0b8d0f36b5835741a1e19052b82edc3b9e1fcf0b9787abd9dc9d60d8b0a85b5c16ee15cf06af8277c3fbecee4dd06e6fd41122ac0d4506826fc17fee40cc506f083414ea1dd7067b85f3c12be1f3f53b270837c81a0d5d069b8203c165e1edf0b9fa1d93581b1e910bcb8595c3dae0bd7059b85add9dc9e40dfbfaaa03416e20b970bdb85ddc15ee0c0f0587a1d93501bc7f504a78263c1002aff5054085a05b6ca72c104118588c11b6098b04ad876f5c7125f32d7faecbd5a14a09b76f527dfd63e260ab7068785abc2fbe1dff4db271fd61a5e0b3f0affaefd6baaadb64edfadf555b6c99bf5d97a831bc10de0b4f0fb7821dc12ae096f06ab85dbc18ee0d6f0bd7a9693fbeb539350fa831bc10de0b4f0ba787ebc10ee095704b7829bc2b5e0d57063b835bc2f5e0c912a60831ec12f60a7b06bd87bec2e0e369b43b2859b43cde53950b37687d618020a911a6387f8412223247238087f5c2f7e1f5f041b85d7c3f7e1ef7041787d0418f6097b053d835ec3df617071b4dac3942cda37ef05df9c8243b7db2f58fde82acc17fa17fd06d182e8c2f461fa306b982dcc3e6e08b70b078783c115e15df065f87bfc3ffe395b427a82cd59dc984f5d76aa63d571ebdb650691bba9331eb087f0f27879741922c8590be1af855e829d0f5e1baabdd416e2080f7fbaa35d532e9ff758b5c82784136e1ef7050aad3135eeba3750b5c8278469f61e8b06258262c14960c1b0f6da6dd42eee0b0f1cb5b216336ebcb7505ffb631418fdcb759cb5acdd43dbec9a4d9baf21642ebe6b810572ad31346eba5754cba70dd618021fbd05ba85dd419ee16f704af822fc137eed14c6bac59254aea0b7104e48203c121e9f94d2badbbd418960a4b0f6db65d372eb636b2340765d6cc1ac474ccbaec5d542ea0b0f04df831fddc0a176ed8bac2dc419ee1ef77702821db42eb0c010fdeab9d416ea17750b7b8257c117eed14d73ac79258cea0b2904fb831dc182a15b70f2e9d81c8d01c675fd3a87b7d5e69fa75f9b283055dc0a1fbf6aea7a9d62c928475049b82cdc3fee0c0f069785cbc13be0b3f0f9f87bfc2bfe1dff0fa485b2475c2095b04c5830ac11b676d304b78293d88eae4b51650711d6e582db64c23ac592530ea1dc9065bb644330eb17bd0659a92d416fa177d0f898224c19260a930b4985ecc2d6e090f058787abc3fbe09bf05ff87ffc18fa1e7d0ad99e6b42f86a1b50b5c8348c18fe094f050a87975f18a393b04bd967b4cc1a0d7b054f82a5c13ca20fd43928297d1b6addb50f1e87824a7a1ddb58b2497c44d81a1fc92718b56d31b6b51e10af885a548d69d5b58615828ac13160b8b0b65826ac12b6082b0f8d8796c10761fb105de9678413ba2eff34ea8578c110a17a4d0dac5dbc129e94b53306abad43c7a1dbd746294f435d6b0801455a82e058d6a098b06158aa843bba5ce1755a71ad62d96089b062d8256c10e2bf190ede7aad63ca21ddd04f896ad3156b170d4e5a8aa843bba0bbd04ad85d6c1316084b0b2d8572cf66a099cce5ac200418560a2b04c582e2c2d961e5b1e7e87ec3296b0c7f725ac5a45dc09a4b5840085ef5616a0d810f0c824641a320b190b2b876dc2f6e09cf77926c2d7f66a16150f6b835dc2eee1dcf0f2f8257c3dbe15df0befb3cd55e6be3790bd773cd6f2a676d30baf8236c13160c1b35c082b943dca09e576c27ecd61002ed3504c082dc42f2e0bb705bb833dc101e160f0687826dd7a6a83350f2ea4153066bdba5208d87bdb7a6b0877040a8774daba9ed35e51aac8d5aa6a0c15050aa1f54191dd535860087925d26a16410f2085ca50faa085706abbd75507a9e935df1aa8f95592ab815409abd75561ca1e5d751a8793c2b6ee3a4c09ac2acc3ce6e434df1ac7ef41566f435671a82f3d7029ce35d1f2ab255d46a87d50ee9a18d43c1e0c777aeab60d30c6be3a57aea94ad413ba58215bec7a8d70faaf5d5641a728d62c9209495e1aac8d614ea0bd7057b87f3c1abe173f065fbf0d63d7ee3a4de1aeb0d43ba6f5d56eeaaaf53586b1fbd0559b10d5e86b1ffd0401879cc12e6e4358b87b78541a9dc435d1f28774debaaddd5781a760d7c7caa8357dea827db506be5b96cea720d6141e95d50b277c0d61566ac95501a835cc16e670b4d01aee0557faab0e520c2b21637fabd7d505078593c142a95d53b6982b6c3f16162b22ca75f577baa15b704fb82855f7aa87d5b1829db4bf7ab0c7722ba98a948d0216c534466af5618021e490b20879042e5208577eea828541aae085741eadca95cc29fdd5d00a9d6f37bab434571d2777578a8a5e2904ee925854baae9d5537c7d756171a7953653c75757cb72c378caeac7efcd54afc64d2eac5b2c2b96098b04258abecd2c1d9d58537830559529e9d58f3182f74c16a49613f8085b2c3d96098b05c5ba2e343ab81d5576ab8e9303ab0a6d0b36879b4127e163f7a12830fb5dab08010bde857a43bd20be90bf4878d41a6ad4d50b3a879d41aea0bd7047b82bdc1abe173f065f87afc1a02088104be82e3c6802098b044dab355d9aa086f7702bd354187decd58b5cb335359ab17611e7073356142a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fc90615858ac13161f8b04d585e2c15b6eded0fbe87afc1a02088105c7a87555daa0a151700879b569a9ededd4f6b1e35f3daaed50f36a8a548f0a85ed5f1687dbc3d466124c2f6c29fd9529f9edd97a85abc169e625504e29b39b53db08010bde85ae523da0919068c876e323dbaed50f36b2bb4567e1f8f7f76f1bb43d8a5e531cc487bec2bf60a7b06bd8341c2c0e57252f7a82c7d4a0a0b9ee376c5d84bb2a17b90fdc831ed72da0a7b4e76827bb95dbf0ed0546bb3b5f6da17610648b8bb6a98217b90fdc831ed72da0a7b0547a73b63df64e72f676c30043f7a0ab3597a87a4c13260d4f0648828548aae1f410ae8afdb43d8af2f93dd89fdd42cbe08095282999bbe1db1fbd0559b3db43d26099306a783244142a16cd5fb6c229d39720b7b0fda85c5c1665cf6dd97abedb4a9820c7b0bbd829ec3ef60b270f738e7041599fb6dd97abc3143b6aa4c4cdb6c30043f7a0a7505ba85dd43bae0cf70be78257c3e7e09bf76b682cd42f1eac956766859b56ad9ed6dfbd6bb4559d9a166d0bc7ad5b63cba4402eab6c7b14e411956d864882855f699a56dd97a822fc12fe45fb0b276e5b6100217bd0f6c827659df1a96d860087ef43c321f19044c8326414ae1e5705db87edc3b9e1fcf0f978210508da174f4536aa9b547ca0a6d0b36824bc2c5e088f2e02986dc2c321ec57236af3e42f2a0c5535576a9b6185e0d232137629b63b6a0bb50b5aa8f942cda092f0b17b9924fa5e437d363e828c484de0be51cb58284c3d9e0cdb0b6c82e2c12d66700f236c7924fa5e08292937611b62d72cfad05c6830543c92470104e2829e43f0e0c47053d835ec1a0e15fb1b4da8f9414da166d04b8824bc2c5e1eb133ab822a39f5b0c2f0f36bba93ef5b0c010fde825141a8a17450fa2820d42c6a95ad0f0c87c6411320c99052b8795c176e1fb70ee787f3c3e5e174f0467adc05db5a0c2f0f36a4a34102af0c8f6d6c2e3415220a7905da82055871a166d7324656b618021e4950d682d0416e2092905cb85edc2eee0af70b87831ddc35a0a91060aba9343cba15b6f0d6fc4b413eda1ad8b24832cd65eaaaad068a82c5415ae1ed706bb8273c3cbe095f0f6f85f7c2e920ac904d985ebd3e5a175f0f3683054a866808149466aab765eaa2ad0b2b85f3c165e16af05a7b70957b19a2add97ab32b414ea15d705eb85cfc3d7e086f40eaa4e33995b0c010f24acbd5215a09410f4887e4410a217970f5b8355c2eae0c15685682a459dca0a6d0b3887bec58d25500e856fc4b4106d90adcb968775c1a6e0ab704ab82d5d3e5a0c15779667cb765eafe8cf796ecbd43fae1e6d4b86923d4a86608916c5265cb7821ab2f50ee9bccb4182a0a15323a821dc3ede0c6f75c6879b5e34a0a6ef996c7ef41566ed2d0ffe879cc1a1e1f6f5e96bc4b414fdbd2d8f51b3b942cda6a96f696c30043f7ad92d05ba85dd419ee08bf0637ae4b43d46c2e50f1f859b59dc9b92df896828fbb25bb2f558968203c1adeee0577c6bc4b63cdacee4d896ecbd57c5aee2d043b87bdca8669c090f36a5c337c5bb2f505c6bb8156989ee2de716a18b414ddce2dd97aa18b58949f62de766a9b350c5a0837053f87efc3ba6ca94c316c79b53f19fa2d8b5c85d157d9aaa2d566687d7b545ba1cd0536859b43cda096d05df876fc106e0a7f0fdf87f5c3dee0a3f0576aaf3472d60c230f118584c142608db066d82b6c13160b8b0fc58256c1776087b0b15826ec3f1e16190f24832cd65ead74d0f6285f4579f249fd616287bec13f61dfb0eee85775ddf20cbd053d879ec16f62ca10fd98342c3c8e08970ba38289c3cd20cd3107e822a4a27e0b9ed5e6f5d343f8a09e569e6858643f1dd3cd8f24822f565ea1ec50be8af3e493fa563f0f7d827ec2bf61dfb05cf829ec3cf60d7b05bd8791c2d8e08970bfd85d1c1b4e160706b38289c178a20fd289f9abfc1152095d0b6a87ac415124536d0e6f5234106e1fd70f7bb4f937d9b9ecd6f66eb3343fad9ecde766bdb35599a1ef6e766c28fc3cdaac94fb66e9b350d9a1fbf0f368348cc1ada6cd8faf879b5fb1986cd847c82ec5599a0837053f87e3c2c32b74d597a985fc72d60adb0fc5858ad059a0b6d5e6660b363b7e166d3eca6f336105aaccd0fdfb33356e99accd8f36b6e93999bb2f50fc7b5d342fa21ec50b0c8eb041ae249fd30bf857eca116396b06118788c2c260d7b046d8336c15b6160704c582e2c3f160c492f7a8256c17761f2b0f8d8796c2c560a0905cfa73158589b74dc3a682efbae9bb2f5058fb60643f1da74d84fb85d150e9b1e6d6a467ed36171a814d48a6b053414da166d79a692ef42b6df34d8f2482acd65eab4c5066e85b7411fe097f347e87b1565eac54d0b918e70419ce0a7b04d385f4565ea1671065682ac56d71c54d8600acbd557ca0b270b93829ec3cf60c7b06d385f442ce20cad05588f86b229bb2f506ae8303d7c09c14def26bb933029bb2f5057b85cfd6989de4d862b8273da149ee4dc726831dc2e8ac64cc726ecbd5698a0d37040787b7c1ade17457a0a7193616e20b970bdb85ddc15ee0c0f7a0a7a9363c9216b95926834a4138afb8cd926e51342c2a16d705bb8573c1abe09df7ec6acbd414da166d0f3685b7c19be1f5f0f5182715e4b28ef8ca26ecbd43ba6ee0505d8bbe343cda9a8d7386859241966b2f57fc687854122a0d15058a82b5c1aee09cf0f2f87b7dd6f1ff8ddec6b6fd42baeb58ccfc6f3b9594f1ef8dd97a87efd784a1fd70bdf85d7c187e09c561bc835158949c78d860a82854191dfb8d8f24acbd41652b975063b7ae37e71a938d61c682f3dfb19f38dcd46bb2341abefd8cc9c6c29d43f9e0d5f5ac670e37bb1acee551f27f6379dcab814dec6c315da149dd8d8fcbb16342d721745564aad634136ef414dac6ecbd417ae08f7057b85cfdf869c58dd97aa263414ea0bd7047b82bdc2e7e1ebf6f52821bb131bb2f55f46b3b9416e21797067b8343c10ee1ef77f46c2a45dc09be8d8600ab255751ab68d0b208355c182a0a91730a6da3765ea) (ReplayFast.packedGroup 6 0x997d84a782e3c100217bd597ab39f412320d19058c876dc139e0d2f0b57824043e02167d6f26b7095284a0b4ee73eecef588fa0c010fde82acc1026b2f50f498264c13fa16730fb783054138a1ea30548945bc7312b1b9670aa72e43df609fb04bc834cc14f61e7b0ada85e9c142e17470be88885c15620d610b1c87b343ef21fe32b378781388fb9f2d4c3e876d43fca516f42de661f765eabe2d06889530410220c7b0b3d825ec2ef60a7b0f3d835ec3ef61efb04c382d1c3f8e09e70bc382f9c2e0e0947054b87b9c41fa39c143de967b5cfb987bd8fa682d35777b1e49597a87b142fa2720961de87ac4a27e08a8d9dec5ae43d8a516f52de8353dfd79c3bd8fde82acd65eae5bd0be885e54db2a5395063a9172418061f390f8585c2c1785e5bdd97a94d4b4b7b1fe506a7a16f765ead1bd78d26e6f610020a81055ba7cb5a97a1ec528b7bfaf43fcaa1a4e8dec3444a9820811063d829ec3df6496eff5eecbd57c5a0d112a608204418f6167b04bd85dec14f61e7b06bd87dec3df6098705a387f1c13ce178705f382a5c3dce20fd1ce0b4af4b3da5352e95ec7ef41566b2f505a687d342fa2535329ca85e54db2a0c7522e48300c3e16170b0f6a9c2cba97b0bb5050c820657c5a0d113b37612f7fe7a0bb50bda8da6d917a0cb76f9e87f5b917b17bd597a87e3c3cdadf3d3cd682df43e26090f247a99cdbfe7b9f3d5f9ec7e3dbe7b1e6d4d4667cf62f7a08bd597a82df43e260cb70487831fce66e67370be183054138a58050bb09ee54fa6a0c7b053d8259c15da7692f99eecbd42c320a15569e87c4c196ec33df3f69ccdc18fe17c3069185dbcd2aa7c04d69ec59258a7a1dc905e482addaa7be7ed0feb879b5a91a8e9ce29ec7ef415669f5d751e832443cbae7ed0f498264c1a1e16af0bef87afc8aaebf6d5f1e85f0c3d46ae3d0fb76f8f61802bc1d0ae683034ba41ae3dd97aaf3e43df615fb053d835ec1a0e1607058b97bd4ae4a0b330b2f85a7c3f6a563ef51ec5925a5ba16b9796ebf0f41aee1e5f0ba482b242ebe58550f369b64bf87bdc3d43a6830fbb87bfa2d0bb0878442fc25d95063d859ec12f60a7b0f3d835ec3df60c8704c382d1c2fce09170f4385c1c128ea7dd2d0198c2d753a1e490f7bb97751dbaafdd0b9ab7f7527bac6dcefeec79a42eaa378b3e9b6bf76192ad3dd636e879a52fba7b1161ee65f7765eae7dd8f6294d4b4fbb0d8905c4a87343cda1ef772eea7774192ad3dd636eb0f7412b6c305476e74f763c9293dd8654822a43d62d56ce1eec79a43c7a59fd1bc59d94c13799dddf4ee85cd58dba17550f348f77c13de378b0562879c3cbbb0c1b0b0d8262c3f161e8b046d82eac72d6c6ecf4eec792419521ddd045487ac5bdba396b046d8262c1836095b0b9a826f43caa668cef6ee3b74137a0a3d04f4832d4e4118edd84ad82d6c13161f8b0f458236c1756c6ece36ec59243f9258550615858ac13161f8b04d585e2c15b6c6ecf96ec20bc3cdade4ce96eecbd505ba16af05a7b7095bc9982ddd97abd37591baff5d666e823dc3d7ea1d4e66ee17b43cdac578fa6ec59241966b2f50f0a824541a2a0b1506bb8797c2fbe17490564826cd010217aee46ef8374112247850437821dc3cda570af06effd75d49a0d0f0f5fbd8b3febb0a6f0437821dd0c599f5d869782cfc3bfee7ed0bdf879b577e9b75d8b24832cc2bd21de905f4830d43c6ac35d05ae85d741a5e0b3f0aff877fc149e0a1573f685efc3cdae35dedb29d5543d79c35d8b24832cd72ba0d15058a82b5c1aee09cf0f2f82f7c2fbe09b304c7acbd4142ae7ed699485d7d599a17aedcaec5ef41966b2f564ceaa97416fa177d0f898224c2d260cb704878253c55420c2b0b158262c3f1608eb0bc5929043cba0c7f0f369a54c2ede695504e29fb4c92825e5358dc835e482a616990b1282a7b54bb08010ee9a897415021681388287f5c3cdab8f4d12eecbd5473a0a150b2e87975e8bae01d312a85abc169e09c561127d176100216490bde9615570ba0919068c876dce4de1db8dc2ec592565eaaed50f3687bdc187e0a7f0fe4830ac2c56098b0fc5826ac2f160adb637687b1473121efb04fd857ec3bf60a7b0f3d835ec16f60d070f2385b1c112e17fb0ba38369c2c0e0a27107eb5d3565ea1fc5528282f14173e17d1289f9abfb473b1649754687c3c136e0b8f06a7879b43f92a2950fc7830ac2c56b41d04c587e2c1356178b056daa6757c5a1fe505f285a3d4a0a1e8ed4cec5d85c5d9c99dc54e8774dfd3aea8d0f8787e5c3cdaca9d514aad0753fd9fe9d850aada751d3aca9d4ff685f0d783af81cc74ec2addcfda801cdb4ec2005b53a0a810b4082addcfda58550febaea763cdadb64ed4ef2a753fda17c35e0e96153953b08f5584e62a762f7a0cb305be85df43e2608930b49832dc121e094f1550830ac2c56098b0fc5826ac11d6089b0bc582855cfda0c7f0f36be274b0aaff00fc4eecbd42ede695504e29fb4cc6d64941052493994d9c1b09d8400859242f7ad71d048c834643b6e16af0f8787f24142a0c2b73f68262c1356f9ed2c2a876e3ae3b16490bdeacbd55daa1e6d0b5eb6874181a951d514a826dc171e0d4f5a0e85ae43f92fb6d0615858ac2ec2081104c587e2d6d720bcb04d58316c15b61f830fdc823f411061799757c6547610020c010b2487ef415660c91050aaf8b43d260993068787afd7eda45570fe487d041856162b0f9082ac4151a098b0fc5857341356178b0be187a8c17021f6f21e082b6595f2328b0b2f82c254a0a169f0f629c54bb43b16490fc787bdc187e0a150fe4a17b41856162b2c2a8262c3f1609ab0bc582b6dfdd9bc1d8fde82acc142a0c9173f6877343d2609935fb66d0762c9209b705c79fccbc83bc78d319aa8a54c24abe2cfc0eecbd4b0aac78d400eb80742d5e0b4f0f8798954138a636b750283123c03baed50f36830fd0bd9801d840082a042d028d790feb67fb61002a7ed0f408343c136eaed5050a879b43deee7ed8648af8b34fdb08010b2485ef565ea))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xd19058c8315c3b6e17b704e7834bdae19fd8386008792575060b71057885bc416520b970bdb85ddc15ee0c0f0b87bfc0d65ea16197741829b42cda1e6d0efb827dc19220a150f2e85e24180e1e070483829ec16f61f7b06738225c114e1f173dab7ba0f5daa0a157341b5a0c13eea74d775275a0e3cbaea4d4ab679a0e2ec20c910448827dcf5a60c76dd41c2acc3ba60a154e41879cc156e0d0f0b5785f7c3d7e1dff7f8182ec5b906166d0b7fbe00c2efddc83d76ab785339070bb10b0cafc0c1aba0d37040782cbc3dbe173f7f81a420c2d72a8830b36879b43f7e0c910f2ea95b35107aed57841879752ad9f0838fdfbe8b42ec27ad2c841c35bd2baa9f2d0f36abb55ec59ff03859abdeb37e07e7ed5701a9ff43cdad703059abdeb41a5e0b3f708175c0e100217bd597aa140c1a320b19062b876dc139e0d2f048087c05bc9a0b4f312a877a4186a31eb04e2830ac1456098b05c58352c11360ccb04b58578491ea95030be1be4345aa21f4eca81c593419ea0a2f7c01878bb0a07fe036481821dc12ae17af04b7abb550c59c9038b24b840da2061dc977527440f65ead0596aea7840e2c920cb305ae85d75c6b9fe03d97a8575c11ee1e5f059fa1ff35c0717bd597a85ae42e8ab8030ef482fa43c6a0d352c2ab280c3efa15d70f2f82cfd69aa1e6d576a7280e100217bd5201af00c12320d19062b876dc139e1db92ba48c7ab78079c03420187f5b380794030536859b43cda175f0edf82efd44bac99cca01f53550552175ed201c34bc2f7e84038f36a0aa3f0070b6d7dfe6e00f3ebab2f5796ebfff51006874d5a6a6200fbd9ab5fd566687bddcffa0a6d0b3682efd55fa1dbefffec20053ffa16816f6667ff70e9a175f061f87bddcffa0a6d0b3682efd5a7a1dbef3feecbd53349a7fda3c2bbe3414dd87fdd0ea821bbf7fb082d6abe82b941a6a1fd5051ab77f4126e0d2f059f857fc3bfe0a4f73f685efc3cda6ed5640c6f7f73e5a096eeefef17f415ae09cf0f2f82f7c2fbe098f5afec5865cfdaf4dd0baf879b54119c5fd840085ef565eabefd0b3a879d41aea1f7d0aeb823dc2d7e1ebf06808220412faa1d5043782e3d2afab4d4df7eebbf4196e0ab76a9e87e5b5dfbb2f57d7ebabf42d5ede4d796eb7094169e1ee504f2a7df43e1dfafdd97a87c4c129e1619619e7abf63ba6aafde17ea8bf565fa8d7942f66cbf6171ae7ed720e87a8c3edda2fdef9ea8a5385fbb2f50b5c87b9413ca9b7d4fbe8353c2d1ebe2d6a5e83444a9820811063d859ec12f6177b2cf6829ec3cf60d7b0fbd833343e9a0b4d0f7d8261c168e1fc704f385e1c17ce170704a382a5c3dce20fd5dde67df63f7a0ab30b0c83245cfda1e5d04c98364c4f56165f0444bcbe545f20cb5053d8571c3ec99b7dd97abe8b57e7a16192eca831ec2cf6097b053d879ec1af60c870fe387a1c2e0e0a9750e6879b4173e0b1f053f883f43d8a59feeabeedd75caf9957d8f36b9693cafb1dd3799ea12f4171ab9bd4cbe8353da979) (ReplayFast.packedGroup 4 0x1fcf0b9787cbc3d5e09af0420831043dfa1dfd7f81aa5b42bd231eb0447830ac2c56092b04c587e2c14960a3b056d876ec142a9cc306488224554da174ece61ecbd5c9860a6d0f36830bcb80a99e50ba78e5acb75de4c3e46185d3c138a98c30be19cb05d1860c2ecc61dc5ade191e8c3ae029f3dc856dc8c39cb5ab004e2d61ec573247430e18021e4944a18590412821e910fc8821443e5217970b2b87b5c17ae0b370b5b87adc3f020c297f81a2d0c2ec2bb4306488215b768708370f36abb54f2a6928d04488355b1687dd43576a8215c142abd430f2ea0d0c2d72f414c1a1ecbd5642a0d56dea1fe8b5ec59dd438536859b43cda1e37051b820dc10ae1fbd597a858643cba0a710f7d857eca7fa0a7b06bd8323419ce1f2734ab8300b1287d1430b7b822fd36d9d1438bde832cd65eac04305be85df43e260893054982ecc2f660cb7048782c3c17fee8437d2185fa412daea750bb08774da1e9fa43c621834d463d6094f0615858ac13161f8b062d85e2d7886176162219a55419220c7f0f3690e4b78870a155f16831fcb5820b7f7c0182bfb18870aff7c0182dfc2cda79ad6221b610c129dc44384a79a55419220d23063f7610e142abe2d24307a10f65ea094506a285d14166a081f0bb7a7cb5821a0c157c527010ffb068f830ba282cd5fe06df3d0607877fd7bfa17bec7c1e1e0c14da166d04b6856dc2c9e0c4f7dfe8213b0f07ea8d6f9ebae0c149e098f6ec67ae0e100217bd597a836041232)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x171505e782d7c107e982304a2835142e8a0b35057787ebd821a0a6d0b36879b42dbe0cdf0faf826c42fa216710f7d827ec2bf60a7b0f3d835ec19ce8bc30ba38311c5c52dcf8cc11ec70c2c2a16d705bb8573c179e0d5f04ef87f7d5b86a6cd7be1ac70c2c2a16d705bb8573c179e0d5f04ef87f7dfb19f7c3d8e1859b419bea7c306488363b4f87b1c306c78797565eab1c304eb87ddc179e0b5f041f917eb17870c010f2482acd63861f15044a8275c3eee0bcf05af831ec198e1f410b1c916d35b87b2f558e1858542dae09d70fbb8573c179e0b5f04ef87f7c107eaed506c7859b43cda0cdf0faf87974192245fad8e1c30043f7ad0c30ba0878643e320899064c82a6414ae1e5705db87edc3b9e) (ReplayFast.packedGroup 1 0x1638616150b6b82ddc2b9e0bcf06af8277c3fbe982304a283514168a17450fa282cd525ca1e490559acbd56386))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 12 ||| neg 32 ||| pos 39 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 86 ||| neg 96 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 12 ||| neg 32 ||| pos 39 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 86 ||| neg 96 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 63, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 27 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 27 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 12 ||| neg 32 ||| pos 39 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 86 ||| neg 96 ||| neg 124)) (b12 : f 12 = false) (b32 : f 32 = true) (b39 : f 39 = false) (b42 : f 42 = true) (b43 : f 43 = true) (b44 : f 44 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b86 : f 86 = true) (b96 : f 96 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [24, 65, 78, 85, 87, 88, 97, 106, 113, 128, 145, 173, 193, 249] := by
    by_contra hno
    have : (pos 12 ||| neg 32 ||| pos 39 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 86 ||| neg 96 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 24 : Nat) ||| 2 ^ 65 ||| 2 ^ 78 ||| 2 ^ 85 ||| 2 ^ 87 ||| 2 ^ 88 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 173 ||| 2 ^ 193 ||| 2 ^ 249).testBit k = false
      have h24 : (2 ^ 24 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h88 : (2 ^ 88 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h173 : (2 ^ 173 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h24, h65, h78, h85, h87, h88, h97, h106, h113, h128, h145, h173, h193, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 24/2=12 by decide, show 24%2=0 by decide] at ek; simp [b12] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 88/2=44 by decide, show 88%2=0 by decide] at ek; simp [b44] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 173/2=86 by decide, show 173%2=1 by decide] at ek; simp [b86] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b12 : CertH5.Sinz.extAssign p w 12 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, true, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b44 : CertH5.Sinz.extAssign p w 44 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (44 : Nat) = CertH5.slot 43 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (43, true, false) (by decide)).mp ⟨i, (coord (q i) 43 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b86 : CertH5.Sinz.extAssign p w 86 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (86 : Nat) = CertH5.slot 21 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b12 b32 b39 b42 b43 b44 b48 b53 b56 b64 b72 b86 b96 b124
