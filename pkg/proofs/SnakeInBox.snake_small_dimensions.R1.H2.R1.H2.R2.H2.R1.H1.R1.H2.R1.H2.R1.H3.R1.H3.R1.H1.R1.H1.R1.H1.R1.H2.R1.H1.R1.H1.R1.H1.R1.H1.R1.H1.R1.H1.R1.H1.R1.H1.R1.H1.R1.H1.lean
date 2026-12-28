import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 738254851)))) (.fork (.fork (leaf 1275125763) (leaf 4496351235)) (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 10939834499) (leaf 13087318147)))) (.fork (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299))) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011)))) (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 37934023614467) (.fork (leaf 81923079708803) (leaf 90719172731011))))) (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)))) (.fork (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39033669476355) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831))))) (.fork (.fork (.fork (leaf 40133315338247) (leaf 40133852209159)) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245)))) (.fork (.fork (leaf 40133852209157) (.fork (leaf 40133852274697) (leaf 40134926016521))) (.fork (leaf 79791760605869319544422404) (.fork (leaf 92919001325703) (leaf 110511187370119)))))) (.fork (.fork (.fork (.fork (leaf 110512261111943) (leaf 92919001325701)) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241)))) (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (.fork (leaf 1138699) (leaf 14844279480323))))) (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941))) (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42333143965709) (leaf 42334217707533)) (.fork (leaf 86321394720901) (.fork (leaf 112709673787525) (leaf 112710479126669)))) (.fork (.fork (leaf 112710479093893) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 119690002524450360552145028) (leaf 1171471))))) (.fork (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))) (.fork (.fork (leaf 43433863553039) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063))) (.fork (leaf 113809185431687) (.fork (leaf 113810124972175) (leaf 96217938911367)))))) (.fork (.fork (.fork (.fork (leaf 113810124955783) (leaf 113811198697607)) (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 1187857)))) (.fork (.fork (leaf 9346855575561) (leaf 18143082831885)) (.fork (leaf 44531361898505) (.fork (leaf 44531361882121) (leaf 82208726765350394861289480))))) (.fork (.fork (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 120900256599719085723467912)))) (.fork (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 46731190542357)))) (.fork (.fork (leaf 46730922074117) (leaf 46731190509573)) (.fork (leaf 46732801187861) (.fork (leaf 83417800140907063963435012) (leaf 86321931657349))))) (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 47830836387863) (.fork (leaf 47830433718279) (leaf 47830836371463)))))) (.fork (.fork (.fork (.fork (leaf 47832447049751) (leaf 84022336846697872777953286)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 118209782145159) (leaf 1253401))))) (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 119307280507029) (leaf 119307280507017)))) (.fork (.fork (leaf 119307280490633) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259)))) (.fork (.fork (leaf 1946378251) (leaf 2080595987)) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 3959644171))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 12550643867) (.fork (leaf 10403078283) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))))) (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 51129237069845)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797))))) (.fork (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 52229017165851)))) (.fork (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 34636696870927))) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (leaf 35736342749209)) (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817))))) (.fork (.fork (.fork (leaf 35736342700049) (leaf 106113677910169)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 123708011454621)))) (.fork (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1335331))) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))))) (.fork (.fork (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 1351717) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 55528088969221) (leaf 29140078338053))))) (.fork (.fork (.fork (leaf 55528357404677) (leaf 88255274414891845003001860)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 126945623585576176900653188))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 56627600613383)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30239724199943) (leaf 56628540203047)) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))))) (.fork (.fork (.fork (leaf 127005875298439) (leaf 1384489)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 97318121824421)))) (.fork (.fork (leaf 128104447402149) (.fork (leaf 128104984289445) (leaf 128152926073696271925018760))) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 1417261) (leaf 24741897609229)) (.fork (leaf 33538124898317) (.fork (leaf 59926403964941) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301)))) (.fork (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 61026049810471))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34637770743823) (leaf 61027123585067)) (.fork (leaf 61026049810447) (.fork (leaf 61027123585063) (leaf 61027123585039)))) (.fork (.fork (leaf 91276186993368266130636814) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))))) (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670)) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957)))) (.fork (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783081))) (.fork (leaf 106114751766697) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)))))) (.fork (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 1482805) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995749) (leaf 99517816152213))))) (.fork (.fork (.fork (leaf 103915996881045) (leaf 134702322458773)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 1499191))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407757334)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105015642841255) (leaf 100617327796375)) (.fork (leaf 135802505322663) (.fork (leaf 135802505322647) (leaf 135801968320663)))) (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))))) (.fork (.fork (.fork (leaf 1515577) (leaf 66524816023607)) (.fork (leaf 66524816023605) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (leaf 94300641405253634983526424) (.fork (leaf 106115288719541) (leaf 106115288719529))) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703145)))))) (.fork (.fork (.fork (.fork (leaf 106115288703129) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 138001394393243) (leaf 138001528610971))))) (.fork (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (leaf 68723839311901) (.fork (leaf 106115557138605) (leaf 106115557138589))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 1564735)))) (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))))) (.fork (.fork (.fork (leaf 69823350956063) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929)))))) (.fork (.fork (.fork (.fork (leaf 4362575905) (leaf 8657575997)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))) (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575601))))) (.fork (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54431396159491)))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 1613893) (leaf 46734412161093))))) (.fork (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55531042021381)))) (.fork (.fork (leaf 97926681079912863791333380) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (leaf 112713432342661) (.fork (leaf 125907571875973) (leaf 136617030286623793684693124)))))) (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))) (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 98531217785703672605851654) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559))))) (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))) (.fork (.fork (leaf 127007486173319) (.fork (leaf 1646665) (leaf 57729259987013))) (.fork (leaf 40136939708425) (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 128107668906183) (.fork (leaf 128107668971721) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))))) (.fork (.fork (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498)) (.fork (leaf 1679437) (.fork (leaf 100344827939109294114947140) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 121509793849541) (.fork (leaf 112713566560397) (leaf 130305886871693))) (.fork (leaf 121509793800333) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)))))) (.fork (.fork (.fork (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)) (.fork (leaf 139035177109791426989293708) (.fork (leaf 61028197556239) (leaf 100948774286038799349235726)))) (.fork (.fork (leaf 122609573945487) (leaf 122609439695047)) (.fork (leaf 131405532717255) (.fork (leaf 113813078204559) (leaf 131406606491851))))) (.fork (.fork (.fork (leaf 122609439694991) (leaf 131405532684431)) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)))) (.fork (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 1712209))) (.fork (leaf 62127843434569) (.fork (leaf 62127843434513) (leaf 62127843418129))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62127843385361) (leaf 114912858317001)) (.fork (leaf 123709085573325) (.fork (leaf 123709085573321) (leaf 114912858284177)))) (.fork (.fork (leaf 123709085573265) (leaf 123709085556937)) (.fork (leaf 114912724066449) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))))) (.fork (.fork (.fork (leaf 140848787191138354948751506) (leaf 1744981)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164))) (.fork (leaf 121510330671253) (.fork (leaf 134705007206549) (leaf 141453323896930263275028676)))))) (.fork (.fork (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263274913940)) (.fork (leaf 1761367) (.fork (leaf 65427317907539) (leaf 47834326425623)))) (.fork (.fork (leaf 65426781003799) (leaf 103367511432038939215151174)) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))))) (.fork (.fork (.fork (leaf 103367511432038939215052822) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)))) (.fork (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 48934106603593))) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882121))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 123709622509769)))) (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 123709622493385))))) (.fork (.fork (.fork (leaf 123709622493337) (leaf 119311307448473)) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329)))) (.fork (.fork (leaf 136903761928345) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725718556749)))))) (.fork (.fork (.fork (.fork (leaf 68725718556701) (leaf 105181121531399715726917660)) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797)))) (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 139103053717661) (leaf 139103053652125))))) (.fork (.fork (.fork (leaf 1826911) (leaf 69825364418591)) (.fork (leaf 105785658228184424664121374) (.fork (leaf 123710025162959) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375))) (.fork (leaf 140202833862815) (.fork (leaf 140202699579599) (leaf 140202699514015)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 144476007398866557538582686) (leaf 123710025212121)) (.fork (leaf 141302345490653) (.fork (leaf 123710025179345) (leaf 141302345490649)))) (.fork (.fork (leaf 123709890961617) (leaf 141302345474265)) (.fork (leaf 141302345441489) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512))))) (.fork (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98)))) (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851))) (.fork (leaf 7718363235) (.fork (leaf 6913024035) (leaf 7181459523)))))) (.fork (.fork (.fork (.fork (leaf 7181459491) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))) (.fork (.fork (leaf 15772459235) (leaf 16309330147)) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619))))) (.fork (.fork (.fork (leaf 16309346531) (leaf 15504007363)) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133)))) (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))))) (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093)))) (.fork (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))) (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455)))))) (.fork (.fork (.fork (.fork (leaf 61029942616163) (leaf 57731273482279)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))) (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))))) (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))) (.fork (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 62129454243881))) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 136904835670185) (leaf 147498100659037338362216648)) (.fork (leaf 1925227) (.fork (leaf 61030211084387) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613)))))) (.fork (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605)))) (.fork (.fork (leaf 62129722466349) (leaf 139104127590605)) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026732) (leaf 1957999))))) (.fork (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767)))) (.fork (.fork (leaf 62129856700463) (.fork (leaf 110621361574202983892762670) (leaf 140203773452495))) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 1974385))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129856946281) (leaf 62129856946257)) (.fork (leaf 62129856913489) (.fork (leaf 62129722695761) (leaf 70926084153425)))) (.fork (.fork (leaf 111225898279994892218925104) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))))) (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))) (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))))) (.fork (.fork (.fork (.fork (leaf 68727329300565) (leaf 64328208916533)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028021) (leaf 136905641205941)))) (.fork (.fork (leaf 139104664461525) (leaf 139104664461493)) (.fork (leaf 151125025727869210456785108) (.fork (leaf 151125025727869210456785076) (leaf 151125025714356761367576756))))) (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511255)) (.fork (leaf 66528440279127) (.fork (leaf 66528440148023) (leaf 113039213249465437307715638)))) (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204310323415) (leaf 140204310323383)) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988822) (leaf 2039929)))) (.fork (.fork (leaf 66528440393785) (leaf 66528306077753)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))))) (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 250))) (.fork (leaf 8523849851) (.fork (leaf 8523833459) (leaf 8255332411)))))) (.fork (.fork (.fork (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599019)))) (.fork (.fork (leaf 16980598971) (leaf 17114816747)) (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315739))))) (.fork (.fork (.fork (leaf 16846315707) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))) (.fork (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797))) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 114852675792886373586534460))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224768245) (leaf 141304224768237)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757)))) (.fork (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))))) (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 141304358985975) (.fork (leaf 141304358985951) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415))) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))))) (.fork (.fork (.fork (.fork (leaf 2105473) (leaf 70927023743041)) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358969537)))) (.fork (.fork (leaf 141304358772929) (leaf 141304224751809)) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947))))) (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4210959))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4227353))))) (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4325661)))))) (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4325663) (.fork (leaf 4227365) (leaf 4243749)))) (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4227369) (.fork (leaf 4276521) (leaf 4358441))))) (.fork (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4358443) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4309293))) (.fork (leaf 4358445) (.fork (leaf 4210991) (leaf 4260143))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309295) (leaf 4210995)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (leaf 4210999)) (.fork (leaf 4276537) (.fork (leaf 4227393) (leaf 4260161))))) (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015)))) (.fork (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169))) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))))) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4342091) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4342093) (leaf 4260175)) (.fork (leaf 4211027) (.fork (leaf 4227413) (leaf 4243797))))) (.fork (.fork (.fork (leaf 4276565) (leaf 4211031)) (.fork (leaf 4260183) (.fork (leaf 4227421) (leaf 4243805)))) (.fork (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4227429)) (.fork (leaf 4243813) (.fork (leaf 4276581) (leaf 4276585)))) (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))))) (.fork (.fork (.fork (leaf 4309361) (leaf 4358513)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))))) (.fork (.fork (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4292989) (leaf 4325757)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069))) (.fork (leaf 4440453) (.fork (leaf 4505989) (leaf 4407687))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456839) (leaf 4473223)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4407695)))) (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 4424081) (.fork (leaf 4489617) (leaf 4506001))))) (.fork (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4473237) (.fork (leaf 4424089) (leaf 4456857)))) (.fork (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))))) (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629)))) (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4489631) (.fork (leaf 4522399) (leaf 4440485))))) (.fork (.fork (.fork (leaf 4473253) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643))) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489645) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4506031)))) (.fork (.fork (leaf 4473267) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4522421))))) (.fork (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (.fork (leaf 4522423) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))) (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517)))))) (.fork (.fork (.fork (.fork (leaf 4473285) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4538825) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4407759))))) (.fork (.fork (.fork (leaf 4456911) (leaf 4489679)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451)))) (.fork (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301))) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407775) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4440549) (leaf 4407783)) (.fork (leaf 4506087) (.fork (leaf 4424169) (leaf 4473321)))) (.fork (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709))) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333)))))) (.fork (.fork (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))))) (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 4489727) (.fork (leaf 1204235) (leaf 1138707)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))))) (.fork (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 14362001419))) (.fork (leaf 14362435670) (.fork (leaf 1794059) (leaf 1794187)))))) (.fork (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))))) (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (.fork (leaf 11677319187) (leaf 11678146606))) (.fork (leaf 12080021523) (.fork (leaf 483347) (leaf 1531923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 14362001427) (leaf 14362501206))))) (.fork (.fork (.fork (leaf 1794067) (leaf 1794195)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))) (.fork (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))))) (.fork (.fork (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 11677319203) (leaf 11678277678)))) (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))))) (.fork (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 1794083))) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115)))) (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688))))) (.fork (.fork (.fork (leaf 98967723868206) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (leaf 109962840309806) (.fork (leaf 117659421818926) (leaf 14698266670))) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494)))))) (.fork (.fork (.fork (.fork (leaf 11677884462) (leaf 16308879406)) (.fork (leaf 136351119769646) (.fork (leaf 12080078900) (leaf 12550832180)))) (.fork (.fork (leaf 12080144436) (leaf 109963242962996)) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652))))) (.fork (.fork (.fork (leaf 16308928564) (leaf 136351522422836)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))) (.fork (.fork (leaf 1925307) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))))) (.fork (.fork (.fork (leaf 16643981371) (leaf 16644530296)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 14362001475)))) (.fork (.fork (leaf 14362894422) (.fork (leaf 1794115) (leaf 1794243))) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611)))))) (.fork (.fork (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 117661166649416))))) (.fork (.fork (.fork (leaf 14698479688) (leaf 123158724870216)) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952)))) (.fork (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 14698594390))) (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362239062) (leaf 16309207126)) (.fork (leaf 136353804124246) (.fork (leaf 15034179680) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 37716295688)))))) (.fork (.fork (.fork (.fork (leaf 37850546188) (leaf 37984780302)) (.fork (leaf 38119047188) (.fork (leaf 38521847846) (leaf 38656098346)))) (.fork (.fork (leaf 38924746820) (leaf 39058980934)) (.fork (leaf 39193231434) (.fork (leaf 39327498320) (leaf 39730249820))))) (.fork (.fork (.fork (leaf 40133034092) (leaf 4964915)) (.fork (leaf 5046837) (.fork (leaf 41478251061) (leaf 5128759)))) (.fork (.fork (leaf 42149421623) (.fork (leaf 5145195) (leaf 42283655735))) (.fork (leaf 5210739) (.fork (leaf 42820592185) (leaf 5227125))))))) (.fork (.fork (.fork (.fork (.fork (leaf 42954826297) (leaf 5243511)) (.fork (leaf 5292669) (.fork (leaf 5309055) (leaf 5325441)))) (.fork (.fork (leaf 5374599) (leaf 5390985)) (.fork (leaf 5407371) (.fork (leaf 44834103871) (leaf 44968337983))))) (.fork (.fork (.fork (leaf 5489301) (leaf 45102572095)) (.fork (leaf 5554845) (.fork (leaf 5571231) (leaf 45773742657)))) (.fork (.fork (leaf 5587617) (.fork (leaf 5636775) (leaf 5653161))) (.fork (leaf 5669547) (.fork (leaf 46981849669) (leaf 5735091)))))) (.fork (.fork (.fork (.fork (leaf 47116083781) (leaf 5751477)) (.fork (leaf 47787254343) (.fork (leaf 5833407) (leaf 47921488455)))) (.fork (.fork (leaf 5915337) (leaf 48592659017)) (.fork (leaf 5931723) (.fork (leaf 5997267) (leaf 6013653))))) (.fork (.fork (.fork (leaf 5939787) (leaf 6079197)) (.fork (leaf 6095583) (.fork (leaf 6161127) (leaf 6177513)))) (.fork (.fork (leaf 51277341265) (.fork (leaf 6259443) (leaf 6341373))) (.fork (leaf 6423303) (.fork (leaf 6431319) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x24c98bad85d9a7193179b15f84a3264e8209ca9864c7f04150120c98b928e2227e930a930f4d8266c11e60af30bcd8796c3fa60c529ea4c7cb42b2a3d889aa4c9dc41525254984008a784150129498b0682aba62931e9d061a8c2242b5617ab0f41823cc13e6179b0ecd87b0c46e20a929a24c2d6c19b6175b056d8309c11ce30209fc4c5b143cf12f8991f88314a6f130c530f7187e6c15e6169a99c4c79ac15e60a0a9ec4cc6246a423f11056d85b1c3b8e3a8898c4c2eec3f76175b056d8271c2d8e3a8984468213255130a930b9e8266c15e60a1a9644c7ffc121a1e0d06774e22618123cf104444c226186a3d5104914fc263d8625611b84c9f8418a527098f4d82e6c11e61df30b4582a2c5a133b7105784d4263d3a0d3d0f1e8a4261526310995188248a42131ee90f604f8263ef217049704c2a541501360985d185cf24c131e9b1f584e8262b8a08889504c25b41a65320984e982f4c15193c09843c8314c3b4609789204c5e243f021fbb1804c2b6c19b520098ee282d927fe30c090b928569411120c490fe94afc63c860c5299f8c572416c923f1847985e6a7be31f730b79823cc3de61e9b042d8c7c61926173306294fbc618a61df3052d4dbc6124a087904bc4ebc615262af18b1e8597265e308f50fda48bc619c627709e78c7a742d16098b0ec5823cc3de61df30f4d85fac14b639709bb8c2e8c2cb927718ad18314a76e30c090b94834a41111237184e98314a7ae31e3105784b5c610020ca104d082a0272e30a930b2e8268c5fc1217184d18314a7ce31ef30bf54b9c611e61ef30ef585e6c3e363ae09938c26743d7a2eb09e38c20042e420aa10540491c6191609f30bd54a1c616de08d705cf85c3c115e159f063b857bc76620a4e99d8c7a74105a0c350ad585eac11e609f30ef58766c4363165d1f58c2e8c15252eb18ade834ca6d631d99069c87b642cb12ab184018ecc265630b6f046b82e7c2e1e08af0acf831dc46620a4e9858c2f84150120b18f7e857a418b12f3184ce831642efa1d989d98c203446612b318ef58597266631659059c48cc6554223a118308d4c61816090b0479877cc3bd6179b064d8eb825c63165d1b18c23cc3bd5263185b287c9418a52a319f288566a64630ae30b2e488c62b460a929e18c32542cb92c31845485684101a0ad09c18cc0c413352831847987a6a60630af30fb5480c6133a08fd0fbe82bd26fa30d7d0f8249f4615b61fbb0bc44af462d3a096d1b2848f4615b609ba9ee8c764c16b60cdb0bad82b6c184e08e714488fc427da3099d06be825f43f6526d18ec982eec18f6175b0aed87a1c184e0ae7040a85a74153a096d1b484834614121e2913488205412da0b870b4e8576c124d2351841a8f5463e362d518f7982eaa6aa31ded0494495462cba0c4304914a5462d3209230ba58f9463de61f1a9728ced042f1136518af685b4a4ca30a090ec987eec2b0e162704738fc442f120a9d0f1482fb4102a2051849985b4a7f230adb17c8c561c1029379191c8820524f230835054c8ae463f561df30fa548e46134a16d29ec8c9c4415b63f109ac8c3004133a0915058a835b42d3a37e10fda4ba4611b60b469b48c5ecc2da5269185048764c17da1e290b69820542ece175b0f434924615b615869c48c2b6c2c4d2891854e825b441230bed0b694fc462c4e08e7160085a724e23099d0b938259c17ba1e9306be8564a5a230c0104ce831a42c2e09d7047b82fdc2f721e6111208766415b616fa9508c200418120a8104448208416520ad09208c200418121f6104708234240231ec31ab08248a5fc31ec306294df866ec20b4693f0c5fac3de6085a95f0c7f9458021f1d1ef0c5d9c5bc3175b06134d78618a615ed1cf0c7b4c2da529e18f4e8260c474121e18f4e8260c55412ee184ce87cf42d7a15929d70c7b0c66c12ae18f4e859742eaa38c105f54b38610023401060449386100208a11ba04a3865f8209929870c20042e020d5719b04bd8617d20a989bb0c236c144d2761846d82c1a76c3175b05ad87e0266c31e9d04c18958469820c529ab0c29cc18a525618f4e8260c458129618f4e8348c16ae17b7048782cbc3d3e2aa111d08c1841816090b0479877cc3bd6179b064d8828260c3080106048ba8415020c91045082b4474421f29044448e863d3a1f730b79857cc11e61ef30ef982c6c10b6081b10504ba8618121ea119108e88411112aa18f4e85a2c13161d8b047987bcc3be60b1b0bf58296c41431ec306298d30445813721860487ffc105e08889590c77b42f113321854e85a747a431ded06b685e226a430a09055487aa42f11292185dd87eec2eb60adb0b3385c9c4c432fc10ac94e8861652169105684c8863e521de10b684f0862d7609bb0bad82b6c2ece16271810cb00415392021856882e944e012fc184ce85c0c12060bdc9de0c200418121e9d1d6082a04192208a1056882ca43e520d65049185a0c1586165d0fc98222275831e9d052b8355c45830ac30b2e4f3061812170906294d30614e6084304914e30615e609aa9460c5ac43f0130c18536828342d393f418f5085a54186937418f5082a024e830af30b8d4ed062eb60bba95a0c597466830a8111a0c206c3be615f296a0c3004133a1f190bbe87e0462830cc1062c485061692169c9f20c340c10b12e418bad82b6c16b609bb1520c7e041ae21ff09120c239c58023b809620c3004137616fb10208202419821d989020c300419b609bb1bc0c7e044f0309710ff84ee062e761fbb0b13827443da20a09054e85a742c521f490bc44c606154a178890c0c7e047d0316bb1740c5d6c16b53681855e876624d030c01066d826ec3fe2080904b88b20615621f809a40c282419f61efb0bad87b6c177615bb0bc4859c43fe127018b5c824e276031e430ee285b6266030c0104ce8336c2df617070b938766418b2177d05ee822f42bf20ab11300c2c643f013a018f4e82b0c2cba0a430b6c4f0063d721f589600c90043b253401940082a024803097305b985b4a500316f30f798262c1111) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xad705bb825dc150a1fa3054987a6c133608f3057985a2c125608890598835e263cb0c09167285c2417ae0d37054287e8c101a0a931172c7a6c5ce2159a9672c83942b9e0d4f1c72c2a144b4928e58558859c42be120e59d988593c179e0a850fd18203474ca0a9299b2c59dc2bae098f0ac78203474ca16710af882ac4111e3e65854287e8c15253665864285b8c19253a658f4d8766c11e609f30fb9877ac2f5624e11bcc4e19614122651056d826ec3fe20a29061489e96153a081504938576c170d23a59798831647e4a15d89ad2c30a4102925a5860487e8c15261e9b04cd8566c11e60af30f7985a2c1856092b0455822246a521ec505988dbc416c928a584ce87cd4744a3f258f9e82f725e4b0a090b5d8309c3be22b25851482a72664b2b910b4c48c963ffe17d50ad5823cc2e160ceb04f58270c3d860aed05a6835342dc60c709d12c2674126a0b7d0f9a488962b9a1ead0bea82dbc2f560a850fd1827cc3b360a929fe2c2f343edd2fc5850482d6c19b6175b056d85aec184e1fbb04048d5e42d3925c5840488f447e2129c58b5d826ec7842175b056d85d9c41f126c58f9a824d416fa2ec89962c28243b260cdb1a2482b6c3dda1fbb04738fc446b5217889fa2c59cc2dc60c930f4d823cc18560d2b0fdc85fe27a8b080311984b51614120cdb056d87eec11ce28f90bc44851610021f210b5082a026c8b2cb9155c499162d7609bb0edd85d6c15b615db069385d9c2c4e0b671e3c4a11610020c090fb985a2c5f0b2a9905404de164732233093c2cba6410013b858f4e8aae42d323299054c824f43cfa165c92c2c311c2c8e1e470bad82b6c3db60d270bb38589c1ace3c789542c2034155d32858b458262c11e61ef305a585fac557216989442c200415022ce1153c87dca5e0b16d10ff08a9624e0b085b13f44ec163dee08831e824cc162bb61f2717e04f4161802099d0634829a43dee1f9905568841619f616fb0f7d85d6c15b61edb0bb38589c7e220d6712bc4b0162d221f509a02c7a7418fa0a189c02c302c3c1608f304f985e6c195627e905b249fe614862b309dfcc7dcc2de615f3047987bcc3be60b1b042d8206c4fd2255098fcc7a741816329904798310c566126f984ce8276c72f215db05818780c3e4e0bdc9a7cc802418a524f98fb9823cc17e528f98ec98d12441f337e91f884fde610e2088897bcc282416b60cdb0bad82b6c2d761fbb1f88820246af30b490bc4495e67ed20a9c9cbcc2d6c19b634490bad82b6c2cce08e71fb48fc4274f3175b06234a9e611e61fe11c8c489e63fc208889e3cc2674155a169d054e8fda450f31e03058182f7240f31ead0558820225f73168b04c5823cc3de60b4b0b7982a6410021e9d0bf48bd842cba2bc905404c6e62d1a098d0ae9831b25d730cf1057882ec447d13ab985218597255731e9d0efe898624573081b0b2e4f2e646822398965cc77cc103534b98ef585fac11e61ef3058d8216c3d862f3995f8880426e730d69054049ce63d3a239913f4830d4106a09230f1e8ce626a730bdd0b8c87e6272731db904c74a4e610021fff0bf082d0412820c6d0ec6498e614ae1d9712088302c2c1608f30f79877ac175623991bcc4a0e610020c35041a8de64152a095519a049f6610021e9d04548b36411e60c0b0ad58b0c42da20c35041a8208416820a811670857cc3d221df3040d8de64192a167d15704b36618121e9d0fb985a2c3bd608891eac8582c65321ef305d58ed66186a08350f1e88d662cfa165c9eacc200418122c310b688224413920a8105a082504186a247104784996646623a599f8c88e6254b30ad10b688e88419220be116704d166181221e104448e8841816329904798790c6d5137998f4e830d4106a0c9519ccc79542cb923998f4e85ff42bfa165c9accc20043bd6081b0479877cc181615f3174cc2b442da20c9118584ea666a320a0a954cc22441111329986058242c11e61df30bcd8326c7431389986008267418d20a690ecc4fc663bd617eb040d823cc3de61df306058262c2be63060968ccd9441139351985798272a4a3308f31c8cc302c2da1291986688c46611e60c0a908cc2b6c2e4d3e198f86833325c3316ed044e4d86649920c46930cc7ff42cb93a1993f48248a54330adb04734c8662ece16d2910cc22c41012301913b087aea483308e70b698589c6991301986008267418d21e69057c4dfa616da365093f4c31cc6ac13be9842c8afa62eb60cfa99f4c78641a7123e98bd8824c459c12de98b2a82a026bd30cfb0b538e7a61906085894f4c314c3c8615a31fa44fba615b616469774c7bb42da536e9840487fc475d308b118d44aba6184e0ae71174caf4415393ce9858d85c6c11e60af30bcd8796c18a620e98f218dea27ed31d930ac98264c2c6609b30b694ada63c92088899b4c23cc3de6179b0f8d8314c4ad31e4304914e5a62b360c9294b4c576c3e4d31698fc0828442f113e6986438319c120a0b050b8c8584a54d3089904ea8348244d30d6306a1834ca58d30a090fdd82dec6aa217889434c5a942da530698ec983324193a16251b284dea63b261ed30ad1877142da61fd30af685eb4193935a985b685b4a4b530ab10fe2857c4635316710bc4486a62e7a0c1b1754c23cc6d53179b17f049aa62c3616d90f798572a65530c0104ce87f0c19b609bb0b7d85c1c3d4e1f810f7482ac418b22f310ecc857c419060c05045e827e27a53175b0fa34b4a6128609229a94c30243e520b2904444a4a614122681056d87eec2c4e08e70bc48b00454531ded054e4c8a6188a2d109114c300469021ff10ecc85aec3dd23b609414cf08417e130298696880a62dda0b7117e4cf0843fe137c98ef5895824f9309830f4e4ef261746098c95e4c5da42d3133c98b4c87bcc2e953dc9849187c6c3de6159b1f584e7262c1a15ce94e4c5c9c17b931c991a88248a43930c5917988bb263e060bdc9b64c7b6c3c4d26c9858c827a43b312ac985368f5226593169d1ef085b4a79930d0305ee4b32613da17889a64c57b41539) (ReplayFast.packedGroup 6 0x2fe10bcd823cc3c5626811efe4b20e3b161df31241c296c5fc1388385c98ec0c12ee37030458835b44b893703932889c0e15b626809d81c3024150a1da304e2879e43c56092b047982bcc2d160d2b054d8266c11120a930b8987e244ca20adb04dd87fc42b623803049282fe270070bcd0f714a00e181221fd193e82c6c11e6168b0bcd822243d860c5305e28eef27bfb0977054287b142cf125fd8be282ba4660129fd8f9d8db242d3921fd8b928fbf62d2209390be587f2c11e60af3058d87e6c61f93cfd8b458762c11e61df3058d8296c61fb09230f618afc27efb1ff117bec79c46efb0bcd04fb49df6105a16f69dbec7c4419a12b7d960085d9c11ce175b056d85aec19b6317d173e8905262fb0d2d0b5682c7458392e7d860087fc410120a7116404a9f6158a3bbc993ec248c44fb1ec31e3ec30243c860c530bcd8296c11e61df30f658762c11121fe10ae287d62777b0c09058d85c6c11e60af30b458272c11121fe11e004a6f6133a1d93119e878642ce22cbd0bad8221c10ce1f050f5987df42c252cbd8b5d833ec3d0e15f10ecc823e4102920bd8f4e8263416260c95191849cf63d3a0ce304618abc41625233d8f0c8a4f27a7b16c504bc4b4f63e36319d0f798338c72d1293d954e8caa415b61dfb0b038561c16723a9d040a4a8f63d3a300d1c4e8314c2b4634c105898e0f614fa165c941ec7a7419260a930b99829f42b46163d1ace4ef7610021e9b0acd8766c11e61ef304f98b7524bbb0801058d87c6c193608f30f79877cc3ee6168b05d58242c53a932dd8f4e87ffc12462f9d05c98230c19661733064987a6c1336159b0ecd823cc15e61ef304f98252c18560d2b0ef582c2c12561f6b0f758582c2f560a190b2e83344192a163d049e8310c10ca17d5063687634151a17310f26879e43ff2087897cec7a74719208f30f4d8324c15260ae30ad182e8c6b3b0c5313f085972733b1df30b328d7b2633b0b1b0f8d823cc3de6179b0acd8d522753b17c50b2c4aa7614e209190fc8824a41172177b0f6d8781a713b179b042d823cc3de615ab0b798efd26e3b0b1b0f8d823cc3de61f7305d58efd27a3b352905684b4763d3a1f730af9823cc3be615ab058d8206c2faa09230f1e85972743b1d930ac38589c102a0933064e4b07618021d93043982dcc19ca1de50bf2825cc1a3a1e1d15fa856e44bda16ef0b57827bc3dee2ccc9af6c242c19a125ed8400830043d3a1d9304068edb4182a0a150b0a87854146e0af70437879bc1a020b6f0f5785b4c10061f67047388c9411b60adb1b0685a3a76db0c010f4e8764c4b5a1efd0401857f42ffa176f046b82e7c2e1e1f0f063b822bc2b3e1d9f0bcf859742da61deb0bf58206c2ece08e7047987bcc3be6175b056d8302c131615f3067d8336c60c208590fc082464149d25ad86008764c655a176f0f878767c2f3e32b10b6987d9c7c1a08e69956c30043b2628ad0ed4833dc181e090f16664a2b610021d931c16828042c021ea11cc68f4b41a1e096f04cf8e5327a5b362d0fb38236c1af6212d0507831bc6919212d991687c442ce209289b16c764c2da60a8319268b532645b3b0d11068599415a2160b16a88a0e2705b0c010ec982034779a0c17054b8595c16ae2ccc9de6c200418021e9d0ec989b34699a0d23059185c8c1a1e096f04cf82c4c2da624cd0f4d49b3618021d930b6b858dc136e17b71666c92342da534cd93e48dd32499b08e7047982b6c3ee60cdb0540827043f01374d9cc688534529a2d4d12a687ddc7a8a1e7696a6c58bc7a8a1f8e92a6c764c729b348d0b694a5362d9e3d450f47485363b26324d0b6985d9c2eb60cfb1c4c8fe32649b099d0ec987f0c3b06178304ae87d743c320b3916468301a7f1b099d0ec987f0c2da617671a4685d6c16ba0cdd067d85a9c3c3239e89cc6c26743b261fc3065185a8c1aba08dd14b0859c4189e0b050f0c8221c591b175b1af44d2361802248d8fb38239c11b60adb06bd8336c3f020a710428824a2761b0c010ec98307c3fde09af05e7857dc2da63d450fb38239c2b1e3e0d846d82b6c6c1b0d7b066d87e0414e21f910494488363d3a3a65064982a4c15c60ba30b2e8c0363bd6081b0479877cc2b5615f31dfac938450712bf5860085a043d0208411fba82a0c2cae09b70607858bc10de099f0ecf85bbc1006080d0adc8f5143f1e16711c1a87d3c156215f10b5d85d6c12f632349fbac764c56aa2c750f7e8e5d4100609ef0b6985d9c2eb60cfb12bac786410b1397584ce8764c2f3e16d30bb38239c2eb60adb067d85c9c10b220b1068c82f7258eb1d93183a8a1d42f3e2d34943ac96d44d693075840087a743b260a150b0a879bc155e16d3040685d9c444a175b1b5a8253a4b6b1d93040b8243c482a16d30bb385d6c6d6b16bb147249ad610021e9d119a82c8c2e460d5705db87bbc103e0b13040687a6c3b3608f304f987dcc2f560a81127082554106923358ec98db545a6b16d30bb387d9c11ce175b046d82b6c2d760c8706338241c51ca0c79111a4c8d614a20928911ac26742ce20b050482833f42c25383585428c0d2506b24e1139c4c0d610021fa3054987a6c2b361d9b1d32823cc3de609f305e78b7563ee6168b0b0585eac53ab0a8112708d4a4106a082105684db56133a1d93065185a8c16ae17b70f4f8307c13de080d1d32859c4160a08870bad85aec2be20ab11f328233a56ab15b9172a8348c16ae17b7048782cbc3cde1e9f0bcf827bc55620c4e972ac30043b261fc30b6985d9c2eb616bb067d8351c134e28e51dca87bf418b21f410b6085ba42bd227958ba1829d2772b08010f4e8a1c4532a0a150b0a82abc129e080d11124a656181220950f848345c3c2e0997054287e8c101a0a930f4d8566c11e61ef30ef585e6c3e361ec3187048256482a3b150f5b82edc63ca15d69d8acb454682a08530ba78e3942f1d2d158f4e82c8c2e461d9d042787bbc1626080d0f4d8566c11e61ef30fb985a2c3bd6160b0f8d8ef02682b2ce519b24905610020c090f4e82ea410d2))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2c010564859c467360d2d04fb8b4f41246285b113e859da50b71ea505288b1a240b7168b16418be6e11e6379b858d87a6c124609d305494ce6e141a3dd091cdc300414121df517958aaac3f020b5b066d85d6c15b60c270fdd8239c2f122c011ec18a8a245370a09064487e244a3617e5160085d9c11ce175b056d85aec19b6231b1d8dc300418c217a10fc048c6e57660b1d0f5c8d46e7f662bc2928dc30245fd60ab9150d8a06c3bea3d830ec98bde4538a2bb2950dc300470361df517958aaac3f023d8316a24e06e1812281b8edc859dc43fa2faa9ff5c2c6c12452feb8600828246f5616770b5c8af0c164220eb069685ab413ee16f7169e82034629209230b8a87e0c18c217a10506835b43f020b5b0bad87a1c1a8e0a750ba48c1ac102920eb86008764c52d61df517958aaac3f020cdb19558d12415b617b312b5c239c72d735a91f884a5ae18020a090ec9831842f421f8105ad8336c2eb60adb0f438309c11ce306b040a823242c4a2d189835c30243c4a3efd17d5cf3f4111137ab91558d6ac194a38730af8826ec15b615871b554d6ae194a0c01063085e843f020b5b0bad87a1c6d573163040a87f1412ed2aab8fd08b60a655734ab050448aae12e2242b0f788dcaa69570b5b066d85d6c15b61e871f888fcae119208149795c29845b05372b8600831843f020b5b0fad8336c2eb608db056d87a1c184e0a070efd8239c194a0a090ec9820541192162506128fb2a4457092305498324c2e6623709215cc0ac3d72330b1fd94c0ae55960a090ec983294102a0d49046485894184a08090b5d826ec2eb60adb0afd8301c2ece16271f65c59642da6089d0ed98eb2e3c320b389565c7a1c2b0e175b056d82d6c13762bb29265c7e0c3d460d329465c272c4e8209229065c28243b2608c90b128bba411393b4b85048aa2c5496097710a587fc42d76175b05dd85e241592241490a5c28242ce2178905dd85d6c2d7639629525c30041412378b04b8859c42f120bbb0fdd85d6c15b616bb066d8b2041011378b85048764c3fe216bb04dd85d6c15b60bbb0bb38561c2f120ac90f5282054104a16d305998a9f478fa09229545c2824150a09770f0c8b104194a3481056d87eec3bf616070ac385e24102a16711b5887e444451330b8504834b42d5a0b1d0b0e824746ee6240b0542825dc3c320ca511058b2f42eb60bbb14de85e2244170a0904b8859c44fa232a89205c7d0c194a200b1269825da40170a090ec98bdcc2f120bbb0bdd87eec10f60c7b0bad8236c15b61edb0aed87a1c140e1de705fd82b9c102a24f30be282094672616590b6982ce43c0a1fb29279c3004102a17c50b2c87ce414420b3897b9c7a94537937739c398a5cc72e615f104dd82b6c2b0e316304bb87f1454c5397384b88f9ca52e70a8504bb87f1460a53e7386008934c12ee1fc50652820543d0e3b6104c38236c2cf6247384888332270e70a310458825dc150a2b229fd9ca2cc4d663d8310218c64c47652bb386008cece50661ff091d9c30044ca20adb066d826ec3fe2080904b887e041562097705428964a4d6715cd19598c64c7bc532b38504832245ef2293304dd82b6c1ada3f109459c28243b262b9306448d8cc2b9a2f79149985aec1376175b056d85d9c2b0e3f1116008e74a52670c010ff8820243e6233630fc04d8ce18022dd3160085d9c11ce175b056d85aec19b637d310198a0ce101230338f988a18a40670d2d0b56822b447a537d38af887fc419620d2d0b5688f4e13ee3ba30b7b4b74e7ea6097705428934a73a708c905b68de4263a70c010ec9834b4658a1f810f98820244b8a16bb1e1082db42eb61eed190c4934e3f460a9304cd82bcc12563f889fa9c22c43f8a30530652820543d0e09870ac385d6c11b60adb05ad857ec180e167b0ffd87e1c168e09bb0404834b42d5a08ad04fb8b4f412461f430fc1835b46a45285386288348260a70ca5040a8561c15b609bb134085ab47f852b9398c98d24a67270c01066d826ec3f020ab10af84964e4ca20adb04dd8e58a63270a09160085d9c15ce175b0aed85aec18f6178905648adf42b9a3f7c9a49cf38c7bc62113120a8dc4c4ca20adb04dd89e026e270d2d0b568a84c15b609bb0b7d82a1c12320ca504b8824143b321f790af84844e7fc60d2d0b568905454263a13856d8caa254270a090ec987eec2b0e08e70bc487a94537a0bed1809c2054402708250b694ff8e18022651056d8336c13761f81040482ac448293de38600826742b9a2651056d8336c137616470b9387fc4101233630fc082b04105a26c50b7b4f38e14120ac90bc482eec3f76175b056d85aec19f61e87066d8b58c2b9a23630ff84cd8e1ae2377c91b1c2f3416e209f696b1c898c12ee0a8518b14e58e10120a3115914c58e3f460a9304cd82bcc12561e791d31c2b1454c70ca5040a4c98e15e6099a9131c30043c321d99065287ba4597a286384b887e0260c70c550bea856ac11e637a38bcd85b0c18a53ba38504833943dca2c01068e85d9c3ece08e7067382b9c2eb608db056d87b6c2bb616bb053d85fec2f0e0d4705038336c17f60c7b04068fc8c2f120ac918be4fc8e7f862d3d049187d0c3f0635229591c7e8c15260d791e91c266c15e6092a9a91c300474460cc90af88244416221f810b2c8588418420d389d11c30041412099d04a487cc414ea1f810fca82ef418a20bd90b2c87ce27f870a8504bb822c4655209710af84af0e2cee28030efa8990c58021767057385d6c2bb616bb063d8f60c3fe2080905188bd0c2d162c8310a1823cc11621e2b1dc1825da71870c010f6882744184217410fc04bd0e181221430fc4822c4111209770b9285a44150a1fa3049c835e42f9608f30f154850e1412178905648bdf456f9264385048764c47060ac91ec18810c5887178905dd831ec2eb615db15744c10e3f460d789021c35b44b8a3f110f9889e0e15b620409dc1c2a143b4609c50f3c48e0e6b063d838b568b60e101a16f69ac1c302471062c83044487e244ca20adb04dd820241462) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f730b79823cc3de60a7d046187a6c10b621669887cf75c12460b1b0b8d87c6c11e60af30f79877ac2f360a1b05d58566c656d240f9a938330c4bee3ff7168e893827fef0c550b618efdc49c127f798f38af9a77ef1f730b798f75c11e61ef31f5b8d7de10b60c5292fbc5b0c7dee0c551d7b8d3dc7bad3ef78f4e8c724106a301711734ebde10021655062a82a0469ee0a9518444d3de59ce3e7706428af9a51ef1e9d04c18ccda41ef08011a9489774168216d093bbc230c57e13b77980b8adde7cee327699bbc7a742cfa0a7d0461820d418a617ab04e9827cc3b360b129f3bc5e6c10b608f30f79856ac2fd63c66993bc7a7440ee08350ad585eac11e609f30ef58766c696d20778f4e859f410021e9d0b2e877ac103608f30ef98302c2b561e9b0af9830d4152a0a81041089ada7d6f0b931bcd8321459cd26b7941e8599415a12ab785068c0a2656f1e9d105b85f54192a34b78b2e8230c14fa0c530ad182c4a416f08010f4e82f542f820a810b208d82446b13337840087a7461ae159d064a89b5c186a17d50be08290c7bae0a81062085904486e179b047987b2c16360923063285b62486f27e9049182c6c2e3608f305798232c13960a1b0b9e8218c7f7636a9052c4f75e3ee616f31aebc23cc3de60b1b1b6b4a75e49c21ea10b79897743de636d793828248a4daf15ab05d5823cc3de6179b0f8d89fa477ce0922926bc30242c9208490ec64c35e3d3a2b17132b859743bd617eb040d823cc3de61df30605856ac131615f3170b8200449c20c35054a82a0410423d1c932bc7a742cfa2256952bc2a5449c20c34912bc20043d3a2897041a856ac3b560bab047982bcc3de608c3053e8330c3ee6168b05b5833ac13d6179b0fb58582c18a609d305e98d4a415a216d11d4b82a5468f53a978400830243ffe284505408582410921fc105768f1ea512f24e10b7987bcc1186085b15f84dc5e10b61ef30b7989382562f1e9d1b0b89fa42f36085b047987bcc2b5616f30bf5859742cfa2e179270820d26c2f1e9d049182c6c11e61f730ef58597449c2341784008c72461120d5517044c05e3d3a08430f1e858f446ce0c3493f3c570415013be793fc87a7257cf1e9d06298de6c11e61deb1bdd8597415262a311a604c79e3d3a179b042d823cc3de60b1b0f4d85fac75e209229173c59746c6215aa9673c7a744ece165d05f585fac15e61ef30b4d8216c3dc6216693b3c7a741086163d1bc482c4a46cf15ab0bd5823cc13e6179b0ecd8314c2e660b1290b3c8dc416253e678f4e856741086163d0baa8314c19c60b129133c7f2411113c679dac87a7258cf0801061a8de9c168225190ef54c19e2cba206784618314a7f4f17c505748d8ea6f4f1e9d041a8fd0446b12ba7939387a844b4e08f30b458d4a4634d25a78ad58de6c7e8221fa98d3c7a743bd62ca7061a85eac13e61d9b064982a4c2e660a7d1bdd4b29e10021e9d1a8482d042cba16d10b0587bcc1756167d041a49c9e3d3a3bdd12ee82a4c124609d30b1e887ea6a4f1e9b0acd8e49e11e61ef30ef585e6c3e363bc69713c79dc40813627860087fc4125216bb04288ed82444f099d0ec98760c2f061f8f052887ce2504f0bdd0ef48bcc2404f08c30b2e4ff1e180208bb067d8c50413613bc78f4e85b0c19860c531a60859725b8f0a09186385e2417760c7b0bad8576c184e0ae70b4e8ab1c15393ac78fa187eca558f31070ec94cb1e15b616fb1c4c4f31e3c421ef49663c2674768e1d929263c28242cce334717284c31e18020cdb04dd87fc410120a7114604ed1e11460ca30f494cd1e1412096705b382b6c2bb616270edd82a7414521ff090a3c30044ca20adb055d826ec2df617270404826c4198228469623c7a4c132608bd0fb14e11e740e0c529423cbf0418b13047850485fec3ff6175b046d82eec3d7609870bc48d6943fe13d878504830945d0e1dd90ffd8236c3d760a271f43c850410112e878504825243e9208090b4e8e24413752287856087ed2790f0a0904ce85b743dba1d9f0bb987ab477020adb066d826ec3fe208091c618d81c16761f3b0bad87b6c17761e27159285e22620f166d0bc685b4c13661e929b03c282412923f7a9d03c590c12452a07850a858542fa922078b398c67412452c078400830242db208d90fb082962600f1e9d13fd82a4c192617a3191849fee3d3a0bfd04fe8597267f7175b067d8e2627bf70a59056c4b7ee2b2a0a6d0bda497ee184e169c9cfdc57b42f8609f498fdc58945d7521fb8f4e8b3ec18a6179b042d823cc3de61e9b0bf58f3ee707a0c92967dc7a74118617330b2e8a5ec192530fb85498f48c12f13f7b85a48a7f413a1377b8fd887f224ef70c01062c821643e82260091bdc26743f860bdd06418349c2eb616a694bdca0c43bd5317b860482d1410f13e7b860487ffc15da1ec90be482d9254f715a304c64c9ee181216c919f84f1ee119a170d0f464d1ee12821d8c923dc7a7415161df3053e82e6c19253fbb8521833625f77158505eb4deee3d3a1deb0bcd8faea57771f8505eb4ceee18da1e8c91ddc2a745bc20bba96ddc7a741346383c92ddc764c2ece15e715ed4c6ee658a09ed1a244faee42e2165c975dc2db41a6536bb8f4d89aee2e660c929d5dcb9443d0d2abb8b458762c11e61df30f4d8296c63e124bb8be98774c521128bb850489b442f121ea5106889e926e771e19068249cee17761fbb043d85d6c15b61edb067d85fec2e4e0bfb0f2c8d0ec1339213b86be82f727c7709231464823626c7708150ac382b6c2df61e190ecc488ee133a16fb0b938872268770ae911d2490ee2d161d8b0479877cc3d360a5b054988bc4192527db844487f843ea12bdb8fd985b4a67b70bbb063d85d6c2bb60c2705738e76e45d21d9294edc7dc44536355b18c987ae471b61df505048764c101a16f70b568b10c2ce21ded17e44e36e7eb61db913ad887f42ced3f5b95e18ae4c66163b4a93adc30243b721677102d822242b8a3bbd193e4d56e141215b911cd8ec6c19b60adb0fdd8239c2f12) (ReplayFast.packedGroup 6 0x8891a9487a4419a15e2184f38a822dc430a090ef685834153a0c270b1385d6c15b61f4704dd827d410521ff0b110c30243c860923058d85c6c11e60af30b458796c1112086d0fe95608616b60bbb173e85e22e043464123605408618020a090f438261c2b0e175b046d82b6c16b60bbb0bd3826ec12ce08090ff887a4cce821f81053885e2411620cb10fb153706608e15d8bae0c7fc45a7e16ccb2e0cb0042ece08e7057385d6c15b615db0b5d9870618f641c1840493b043fe15ec1973e822c42f114ec1850493504408156c1857485f142df146c18f4e829f4a5821e9cb560c5b4c67f61766b960c7f14443152c18b2e877ac11e60b1b049185ccc57e14cc1b860857bae9830b6d0b068fc42c98315e90fc05130618020a09066087cc44fa2223ab860c57545bdd50c18ec98561c2c4e08e7040a8da4411394f4184049f5043fe1574184818264ace8316b1055887d8af68324e1163356d06133a16bb0edd85d6c2bb60d2705b397802fa830c010504835c49f014d418f988c6a2ea831d930fa185ccc3f6639e10629565063b7661410aed8780c16ce0992b0a0c26742d761dbb0bad8576c1a4e0b6705ee82c0c132546418f4e8216c3de617eb1c1e52906133a0b5b04ed85d6c2bb616670f938a1e413254c4184b3984043c060992b220c300414121767047382b9c2eb60adb0aed85aec19b60c7b040487fc49f031f810f3887cc42f11678186008599c1ace0b670bad87b6c2bb60b5b069387bec3b761f811423833041011758190a282a62ab030a0905ad8336c2eb60adb0b5d87eec10121ff10658879c42f117e8185f087d62bd030801060487ffc3ba20bd10be887f442dae08b7055b826dc2f6e0d0918bf834dc2d5a4881044287a7489020a7d174f9e202890358813c40c291418ed58819f4f8c424192548818fff908042ee62c01063b85d9c11ce0ae70bad82b6c2bb616bb063d87fc48a022e9f10fd964041726379b0649823cc6a4e0ceb04f582bb42c1a174d187f51406150a268105eb5640615c60b710b9b5240615c60ce313fb5440611061734b080c26742e4e09672f00c2f74132608bd0f495d806133a1f550b76824d42e6a0a9d065e8309c17ba175b06935880619aa1f80a100c7a74b0020923058d823cc19d61deb0b2e859f414fa2bfeac00c7a7476fe3dff11ff87e6c10b60af30f7982bac2fd6165d0b3e8affe3e9a160d177f48ffe4dfe0c529effc7a74118608b30b2e82fac2c1a0af3057585d345dff17371b7fc5bb44a7d26ff86868dd7c3d3a176b0479833ac3bd6165d0b3e87d3467b630ff909f85cda41ff0c010aca85ac4126a1e210fc04edfe3d3a0a7d0b99859743bd617eb047987bcc2ed6085b17af4c5fe3d3a3b5f063b85dcc757e165d0ef582fac2fd608f3057987bcc2ed60b1b05758216c12460a4515df89afc5ebe08b30ba68e4fa577f092d0b9b8dd7c18a61733045985d324b7f099d0b7d85c9c12ce2a3f17e082f746d7f17e304c949afe2e662f5e9d5fc7ef4148a1e9d121f8248c163608f30675859f414fa1f4d0b9b824b4527d2f3f842a879542e6e16ed0ff182dc4467f09cd0ff88b4fe178e175b0b5d494fe4776213e9c9fc5cdc527f0a0d19ed884fe141216ed17e4835c43ce231d30bc44a8fe133a284717e0876f42b252c3f8ad0822a411e1243f8f218a0fa707f1fff19dd4a0fe3d3a099d0fa182b0c1186167d053e8575c18a61f9b057982bac3e9a17370b76824b4194a1fe305b887fc42d761dbb0bad8576c1a4e25bb05b382f7414c61e929a6fc7a6c133608f3057985e6c3ed608c317afc314c6ebf0bd304e987a3276bf249f1f4f8b17c5abe27ef10fd4b57e52be1e9b047985e6c4eed295f912f8274c122620670f4e87e6c15e60aeb0b3e87d347c3d225f8f4e829f416252c5f8f4e859743bd60beb0bf5823cc15e61ef30bb587a6c15d6085b16278967c16261733062982f4c3d19259f84e98244c18a608b30ba68f87a7d3f0885134f4ba7e4fee0b9310fd49a7e43f624bb04e982a4c13360af30495825e45775249f8f4e8248c1636171b0f8d823cc15e61ef30ef585e6c3ed6159b0b2e8a47c110a0a9310fd8768c5f75291f908f8568c40cd211f905e8f87e556e1736970fc290c1246171b057987dac192a3bc8910fc7a6c3b3635270479827cc3d560ceb0bd585f547fdf08b30b9985d342ea927ef84e982f4c1526099b057987dac3d192def850487a743b263c6f0ba287d14118a08f704e7878bc125e1f2f0657820542ce61e870ac385d6c15b60887069385bec66de376f0ace8c5ba6edf27f705c9887ec14863dc899b7c2674150a2a6f0f2782f746552171904b88241262df099d0fde82f7454de21fb05c98790c440d2a6f85428793c4d9232a89e37c200418121e9d147b87d8411c20ce1052b8595c16ae0a010f008242411ae16731f1785674755e09230b8d87c6c15e61ef304e58566c4d5e1fa5056c49abe446221fa9d57ccabc7cee33769957c76842b4230af0b3287e94150a0cd114978282a615f21fb05c98274c6f360a9304798566c3bd6179b0f7987c6c141a3361196e8c0a43b2d292f85798792c1396382e9f17c7a74405e282f0b2e877ac11e6164b0f658b13c3f4a168505428e0be19d21f589417cc05c192a30889017cf73c653209230f8d87bcc2b3623cf0b3283342479f26bb13fb4f73e3d3a1da10ad08db3c2cba1deb04798302c19a2166516274db3e3d3a1e3d0421858f45c9e3d4f0668859944fee0a930f6187a6c2b361d9b047987bcc13e61eab0f8d85eac2faa32dd0baa4f53e1816160b047987bcc3d56179b05d58566c7cce17d49727cd49c60c60a93064285b0c4ecd324f984788a3c471e310e9627cde6c43f5344f840087a743ee60cf30b79857cc5a3a08f3057987bcc3be617c10f4d89a3a471f1e9d1270822843d420cf30b79857cc5a3a3bdd057987bcc3be6268f84d58216c10363e670b2e48a3e76ee3c8f8f4e8248c61120b1b0479877ac7861308f8f4e856744e1e2b771eeb8d05a4e1f310f12708ac3e3d3a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x99d0bca87b04157a0b34a984c30043e820a050ecc5f4262ece64410bad835c4ea1316bb0ff8554261802099d05b887fc42d761ebb0add85d6c11b61edb05ad87f6c158e0bc70ae38791c3f0216d5310482b343e1a0cb10bb694024a4130a1305ee58826133a0a13050282f741a420975049a832f42e696409860085b9c3dce175b046d82d6c3d762a40a804cc9c412c60c4ca004c34647c817ff19452829d2bfe30b9f041687bba9fe308af04168573aafe30c010f438b9042b0d7bf18416833bab7e30c0104ce8764cfe6240b13d5897dc4f1e262f123788294c2bc609930f49822f417ba502105be820542f667ef10fc0835c4467d7ef18fad85b6cab0208db0f6d85f1c3d8e3e18a378c2674eaa254f104c987a4c117a574105ee58bc61802166705b385d6c2bb60b5b0edd8a902a9e3099d05f1969c417b978f1869385c9c3e4e175b056d8576c2d761fbb04ed93d02bee30c010fff82fbcd4e275512b38915c42cce0d6705b385d6c3db615db05ad8791c3b761f810ff8878843b9a0cef0f0197b428ae3099d0fff8773419de1e0304c9823f419fa76712a48827ec2bb609472f685d9c677d20d26ab38c3004133a5a7135e882f72b4e30a632c985a9c61802099d0ec987ffc14a65bb10b338259c1ace0b670bad82b6c3db615db05ad8349c2b0e1efb0edd87e04102a1ff10b10878842b660bb30ee6833bcb6a20bdd058182162b7634eb10fff986c4101208b106588773419de75b105818778c132575b184ce8764c17ba0d270bad87a1c174e08150fb1856cc3d2561b18ec9826ecb6820adb0ad98be429d631fff04f18264c3c061dcd06775eac614120b4925485aac6e96244b13c5890ac4766254b0a158c77343b2d7cb19dfc87a72b9630c010fc099e04c06174b18ee68207aa9631dcd0ac7592c615e6080aa258c7734179d78b18ee685fbab1630aaf0ee687aba91630d370ee685cdaa16340913f98988c281631f3125485fcc6141a7630af98c58343ddd6f3185ad8276c2eb615db067d8599c9fa17b3185b68b862b6630c090b4587aac19d6179b04448314c19da08cd0b6182d529a6309d514295d4c6180216db0f7d87e043e320858ac98dcb445dc20d330b7387b9c13ce175b046d82b6c17761ebb20e05d8c614127521040a9cc8410120b491f8882b6ce46316fb0b939fb42c4631fff0f8f8327c10ae0ab70bfb820bc175e1eb93be89e0c6102a58318f438561c2eb60adb069390742c0630b5b04ed85d6c2bb60cfb27e8c7c9ca92177d186008282495221f3105a49f744d7a30d270f9385d6c2bb616bb04ed8de02fba35551266895b442fc62fc1060094b44132545d18ff8856ec3b761edb0aed93242e3a30c090b058262cc24141d18b7d9fb4612ce5490af68c30342e696ed18b7987bcc2d8635f6ab68c267417ba0a6339688bb841a66278304f35cb46180252d18b3382d9c2eb615db05ad876ec6f014cd18600826743b261fff3aa882ecc2b665d5131a887fc419de4a410fc0858843c425b5105ee82c0c13260d670f6d87bec10b15b518f018264c2dfa16670bad8329ac6a31fff04d29f54646620b8eaea8c76eca12215db05b35d546b4a21d92aaa8c7ffc3bea545134a88203419dd695184ce8764c9ca21e032528856cc11fa16d31b0c85cd29ca3099d0ec982f7416064a510ad9969462da627830473529461802594104c9929043fe20d670fc0878843db61e470b9a551461802099d0ec987ffc14a6080d067799e442dce1ee70bad8236c16b61e670fc092244f3220bdcb3c8c3004133a6d9105ee8780cf3221f8105ad929042eb608fd062385cd2db230b0324488c9c41ace1f3522c8c7b6c3c8d79918600826743daa1e030b9a8311c3c8e175b0f6d87d1c104e15bb06b387fc413260d71061087df4103a15f4a548c2024e52316bb0add876ec2eb61edb0aed8349c99231efb05b395246133a2fc1151f8264c10b20cfd05ee5224614c60b030ac9542463b2615b314705024610020c010f4e826743b261fff21d0820242d761ebb04dd856ec2eb608db056d87b6c16b61f47056382f1c104e0d270bb3859ec160e1ee70ac387bec3c8e08153f70829943f4a7de10542961843e3e0c9f042b82adc2fee082f05d782d3c194a16a505c785b4cf7c234b933f0825a413d21ee905ee87e043f7a171904e08597410b2254905218340c12460cef0b8d8f23c15e60c412bf0c272c2db167e18ecc8201415f17be184ce87ffc101a0cef3ab08332444d23cc913bd5f7862e1e4860aef0c250c124628c9056c5d78610021e9d05d485ea43f520869040b82b5c16ee080f0bce8a5cc57857ee1840087a743ffe7ce105d485ea43f520869040b82b5c16ee17f704078783c2f3a29db0b875f3861802099d0ec987ffc90c258610f8f8327c10ae0ab7041782ebc3d7265610efa8203419de75610664824443f020cd50b9a824d42b2a15b50eca87c3417ba097d06be82bd43dea17b3040e830843d9975618ec987db450d16561860487a743b2616a50b6987b4c43f62abb0ace822244fee1f6d040083004199236bb0af0823cc3ee608cb048887e046a520a4304e08248c65320a810b8d8334411d20af30b488272c14b20cd8ac30c2834e64168619e338248a90c31fff063b822bc173e169f05b79cc843bea1eb90b0693302af430a93064985e8ce0417ba18f4d8566c11e61ef30b45822ac854163a185ca87e0287430c090fff828c43e6208b136508327c10ae0ab70bfb820bc2d3e0b4f054287e8c15261e9b04cd8566c11e60af30f7985a2c1856092b0455822243d7216c504bc821e41a4a42a19a9482d92f9430a931c1882632d9430a0d3c50532861812094505a28593c3f4630fabc50da284180158a1840687dbad143752117e2820543f02732113c050286e98216d2bf90c764c17760c7b0bad8576c184e0ae7054e85a742bda2050b590c7c0c79914b219a949ed02e6431d930b5d826ec7842175b056d85ecc2ece396aba90c28242b0e0b87056d8576c137609271f435248614120d49046489712c243) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc7717e08dafa9273450136ac831daa2730c0104ce8336c2df616470b9382f74744a0d030b9a87b5415fa1f810b6087e6294733b1b391cc336c68920adb0fdd8239ce7b23f10b61cc7c2c11160c8b047987bcc13e61deb0f8d85eacd0c148398efa820341a6e0b6131ec831dc2ce647d9056d8591c8a027f59386c51f663f76162704738fc4497b30a9d39ecc282486b21d92b1ecc2d84cdb143d98bc4829c43f015dd98f6a87e02dbb344d9040487fc419625b18b2ecc28243b261fbb0b138239c7e220a9d0b36879b4bab141d9a26c99b62fdb31fff0fa682d343e660aecbb6cc2b8c3caa1f4cb36cc28244c8a2585306c820243fe20adb0fdd8589c7e220a9d2e6cc2d2414521788a66cc2b542daa54d985ee85e543f0144d9b46c83002f1b30a9d06b68b322d1b31fa1053087e02e1b30ba322ac82a4ac1b3172704b398562feb3099d0b8a8e89417ba775985048764c1a4e17270bad82b6c184e1fbb04738fc44153a435986b6825b4bab320910bc45b5662d1a098d0bd687a8c7b216559908c82f728ab338311de45e5663c860ad8acacc2f742f2a6200a4accf5c45d717159854087fa42cb9615984ce99964988215930b9a87cd411fa15bd05ee5996650f2099ca32cc7a7419260a9305718ddc294b317250fe45c966133a1d930bf18778cf8b30bdd053185b4ad8b30c090ae7834dc132e0888b22cc3004133a1719058c9a166c9820bdca42cc26743dd209e93a9882f7280b31df30af98f1c2bf330a0912638994415b60cdb04dd820245b8e639939cc8b9f4428d739985049fc842f116399840a8e19475757d99860482c6c2e3608f3057985a2c2f162b68a2ccc20043d3a0a150b0a82b3c3f5e0aaf0bea856ac175617ab047987bcc13e6179b0f8d8766c44557a998adc8a95c77b96a9985498324c600e1da3314cc338c6e114299856485e22f9330a0d2b8c572662c8621fab64cc300414121e7106b885e2417761fbb0bad82b6c2d760cdb040487e0414620ab1265057c662e6e678924808324aee33160d2b8cc994415b609bb3a8c5ec66179a2d3cad8cc3004141216b1186387e042f121e2105dd824d42eb60b8d12fd5d46667b641c0aa8cc5d6c4b756519ac10828228a3308010f4e828543c2a1eaf04a787e8c179a7ca0a08cc22bc179e167305e6932829c330c112ef05d86614120c890fc4962a418e60a730b39831943cca096530d49e1a4ecd20c77045782e7c2b3e170f046b82dbc18a6179b042d823cc3de61e2b051585fac93d215ef2df4826ec15b615870b0692484e6420814adf4c30041412099d040487fc43e620b490b068bde47e221f81056d878842c8e17270b9a824d43b2a3cc8a4f4c5754666e61493c789f424c7124ce9040a92ba4199e08b10404826ec15b616272f348764a95d31e9d04ce9e5a43d460c630b2e87ef489d20bdca674c28241a9208c90ba4909a289d31d93040a95da43d7615bb046d87b6c3dce1efb3bb48c7ec2da609a514385dda6cad2099cabb4c30041412099d040487fc43e620b4906b8990243f020b5b066d85d6c15b60cfb28608c7eccad31f3d04de83162f2d3696905189b9a2d2d31d930404826ec15b61627106582054bcd37b3114345b9a612f21df9043c5d9a6141a4468ab34c7da415016669948c85e6a8cd30c09062987e6c14b60af30ef98312c3b162266a134c20243d7609bb046d82b6c2cf6162710658332288d349213b185e1a63ffe1f1f064f8215c156e17f7041782ebc2d3e27e9254887cc4ab520cef2dd49174412e25cb0add4c30041a4e1f270bad8576c2d760cfb04ed87fc43f021621044182162ab531fff2e58966a4f1e271a8acd4d17443ffe0d7138d4c2fbc3b9a389cb0d4c7ffc3bea78a90b4f82034ad520ceebb54c598c2da556a9a5488300414121f3105a483524b06208152aa88349c3e4e175b0aed85aec188e09db0ff887e043c425100bc54d2484a89158a985048764cb292176506a4823243f8a0c250b1285d24101216bb0f5d826ec2b761dbb0bad8236c15b61edb0aed82d6c158e0bc7069385d9c2bce0bdb0fbd82d1c2f4e16270f7d8791c16ce16d30599927243d72099d3314877d4ffe20b950eca8a09acc536a29291487ffcc452082eb514c7ffc193e0d0d2490548a6f85262298b069248284536b490b875f0a61802099d0fff87c7c2fee0baf05a797f24b28209e305ee82c0c2b2615bd0ede82cd43d826200afe4c7a743ffe169f054294f24af4227f70acd856743de621fb0f8d895a2a79369c90bf687d5481120c0104ce83334159a081306b882f74b6121f80ace4c2c3413a169c98fff9ae2293931fff26648832c3e3e0c9f0bfb820bc175e0b4f067787ae4101a62c927a485a7c2bc609932da085fb47da162c98fff97324105a169eae64c578c191a7948a664c7ffcb6921f1f064f85fdc105e0baf05f782d3c19de1eb90406877343ffe4f492a4885a7a9e931e9d054289fdc2b3a22070f21887eab69315ed044e5ad2610021e9d05d485ea43f520869056b8203c2f3a2bc2a6a4c27dc3ede0bcf040f85cdce1817949962382672b29350b12df892e24f712764930a4d7924143e082d0fb7579269c921dcd0af7539263f9a3fc4bb24c2824c4920b49040485aec1376175b056d85d9c2b0e4848b124c5834ea42169d040a8309c2eb6176738245512618021df53a908bde4102a732119d952126102a7049abc4820243e625f88a024c235c179a1d96afc4c764c408216a5056d90282af13160d399059e2618ee0bcd0b9b5ee263ffe169f35c4c2f3417dd4b89bc789f42416e27988b1c4c561cafe20adb0f98826ec10114d898faa83332eb137d4104045562612860c11194c83342f3131d930ff885aec3d7609bb0add85d6c11b60adb0f6d82b1c178e0bdb0f738561c2c4e1efb0f2382054b112748932448764c14a617b3286085b343cda1f0cba44c764c2b666489bd9885b4a8913098f04168293ab1131fff0b4f9efc4fe121f550f6690226191a1f0cbf84c764c2b6616d32a8487cc4a6121f5504ce94824b613) (ReplayFast.packedGroup 6 0x42e505d75ab963ffe27fb11cc85a7cc5cb16ad0af750b9616de08033752573963bca6ce58bf28b0042ece08e73272c5d6c15b60c4728d25639615b61fa704b39cd92e1cb0a090fdd8589cf1b2169cbfb2c591cc1b15f658536856542d3a1f351f748589acecb0d0d3bac91f64e4720adb25b2c591cc4c973658fb18564aa6cb1d9306b9879cc2da57d65853a9d5941a8e24c916005d5962d3a37e1053a59596e47261a4a2b2c302418a6179b052d823cc3be60c0b0ec5889e42da17e6585c290702bccb08453f7c5b996133a0a6d0aca824d4744a1f5505ee82234117a1f8ca532c2674c34a6b213132c3004133a1f350b9a87654172a7465aeec82f72a8cb0a09066d8d12415b61ded0fdd94a94e9821788a832c282489b20cdb1a2482b6c2bda1ded3e525de9615b60cdb30d259e962d162f9b155d5ee9676360cdb056d828348fb173a5a26c8343419b60adb23ec5f6967bc27258aed2c2c6c5a516da585b78200ce28975a58f428200c8b3165a5969e8248a8b4b160d2e5298694c54a49a5856d9c6962c8e51a5ab22888eac34b4ea5060050696128642b8bf52c590c3f5a16b4b752c5ab4155d4ea58430859843f0156a584a1830442da233890f5a56a9615b64204b552c7a4415a231191bd154a9648321d92b152c589c699254a4be52c7eec82095ca5866d8d12415b615ed2a52dafe44ca164a584d4912964df241d8bc52c5d6c15b60bbb04dd95492e14b0801060482b442da217e104088be12de4b29db0f429d7847eb55725843187f4ace4b714513409ec9654322c00ad92c59042db16b2586008282413a21ed10ec8830842f1209490af85b49618027bf904ce5d49618865c98aa92c22b4bd0965258b7682b328a4b0a090ec985d143e8a0814a492c2ba42f8a4dc0a892c2b6c100d61258400856e4ed8a24e12d129ab14c84a0c35041a82254f44b08210540568961aca27e90bcd8296c11e61df30605856ac3b1616d1041a820442fc22a10b212de7146a52168b04c5823cc3de615ab058d85facd0c1402586b289fa42f36085b047987bcc181616f3127082b42f78b16650f329d714f38a0c7705908b87cbd0143c58b399aa14e90a2e9eb6e2c599c3e4e4b44bae2c5994f38a0b210f569f9e2f38b6d85056856716e38a69c5b7688210c7bad71c596b890712a38b15ab1c9382eaa838b0801061a820d42d2a2de8a762c7ab4e52176c59eeb8590c2de67cb10f798230c6bed6ac58f4e856ac175652c5847987bcc3bd6179b0f8d8248c1886164318335531614aa2b40b262c29542cb944c58400830243ffe0b010b8087c042ec21f610470833843e1217e7060b85c5c152e1797042b8595c16ae1eb939a252d165f827e04b9a2c26a4b48a5d4506b2999a44fd15d45a8a29a5142b9a65450b568265aca8b0c450f568f1baf28b0c9b1cce8b4f2d28b0c4532e09c516ec327c98a8a2c76e43c2e61851b54823cc7e120b1b05218248aac8b099d289c87c0c177a1f34ad22c2c84b30a524505b08265aa48b5d8525c28235c2ee60a4512088302c121608f30ef9877ac2f360c9b1d708785c3b723b1b210282d6c13b60adb0bad8576c11ce16670f938bf042b260993250290ac2970b1fcd0ecb8ec6c141a31baa1c2c590cc1f20c52aec2c9044db0b0c0b0b058ca6411e61ef30ef582eac78cd59858ae685ab41a5a263904cb54616e4b20992b0c2c7714f2b21e43146557a16b1f20808b742c5914cdb14e85bb0c9dc62ed0b0c0b0b05823cc3de61deb0ba58ee12d50b1e9d3e428248c61121f1b059e8cf22f90b1e9d0f1e824f4664a0c34ba42c7a742cfa1e7d13c85121697b2169cbc42c5d6c1a8e0874b442c7a742cba630504918790c18121e9d0b2e8230c3cfa0a9905a585d2c11e61ef30bcd822ac18a6094506a282d92c60b0801058d87c6c11e61ef30fb985d2c153216990ff48dce2f20b0a4305b48a542d20b0923052189582e20b0a9d0af6877b4820b6bf90bc45f81613264a050ac95b81615b6162704738e76aac0b09bb04b387fc4132615b1047185d32940b099d0ec98578c17c67c58a102c336c76367230ae02c764cb06208150b1285b4c2ece74f904735e016c00a081505048764c2c4a08c91964580163b261e8705c385d6c2bb61767049385b4c16da169ca3fcd916410b17bf9848c83464d0b16bf992b58764a97f3166705b385d6c2bb60b5b05dd876ec9e816df9be848b0029bf309db14b482f72abf3168b2dbc823cc18863feaacfcc764c3f760c7b056d8576c4e220ae73b545fbe6f1f20808af7cc5dcc58020b6f0bb38239c15ce7d090bad82b6c2bb616bb066d831ec101278f9051891462b9f30c211e635b3e617761fbb3a7cc5d6c15b60cfb0b33943e2f1f35ec10504563e6141230c7065885e22e1f316fb287cc5c9ca92160f984618c7e281f31d9313408a4a411620adb12e28239c6b516779b948945e43fe17b7985068cf6ab6f31e9d04c587bcc2fd62026a9bcc20042da20cd10ae085642baf33181040a5b5e610020c0905d28229411121f61047083342b2f30cdb1d8d5a5e61376164736ec5c5e616da1788a8bcc28242ce227d112df5f9e63d727678af3cc2f743b2a1f34a73cc5834cdb176798f4e82674ef7208730bf285dcc58025e81063b85d9c11ce7d090ace85f742eb60adb0b9b85aec19f60cdb0b939140410120bdd13fb924046a122d41064982164443e0d03069b5dee6d57247b930dc831da8f737ab925dc906e44fd25e80a5dcc7c54141249b92f409d864e5220a7313f487fc42f3608f30bb585bac707e1ea314908c6a293731db90aeb8d2e44ac161b98b3997a0283731e9d0bcd8216c11e61ef30ad585fac2faa2f3f0b2e5eae61a6e160d31ec5aae63d3a159d0bee920e4141a7cb8a15cc30443d697cb984ce928e48fb20adb0b938259ca2720bdd069b922e42ce65938a45cdcce4192a49390bb587dac11e60af30f55833ac3bd6179b0ed585c6c2faa34c11de38ffbc7981733985218248c2e361f1b057987bcc3ed6159b11e7831dc4e221ea3064a82632b273))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbeb0fcd820ac4fd21ec313808314c16b217592b9289582f05b1e9d04c58762c3de61df30bf58296c3d8627e906298790c3b8a7734bbe6c200412a20c912ba694a343b1616410ef98ec04490553cd8400830243ee6168b04259073412a21691064895d341112528d0fc5857142c8209f30ee5828e43eb141cd84008302419a20be10ff093d34150156cd840083024697221e11a949533411e6084b0bcd8eb842e361f1b057987bcc2f1617f330665533610020c0905f982e2c16363ae10fcd82bcc189660cdaba68334417c21fe105d093d3611121dc1252c55d36181209510b48832441112528d0ae29cd361a621e48a9a6dc234d1ea16650f32965341816090b0479877cc3bd60c9b155c9f3d2b29b16d1056898454ad2a779504798aae416365cf4af26c2674b49a09dd0aee87d5c10ee0d0d04d49c6d2b49b160d3526c2004133a1d9328fa85b743dba0a830ac18760c1706165704ab876dc2c5e086f04cf825743ca609a90b2296c341642558d06058282c11e60af30fb985a2c13962145044197d949c2a735539469f234138252d50fc794a342c823b011b54556361002708d044197d949c2a73553e4687e3cefea728d04e094a3417c216410668821946a52168b04c5823cc3de61ecb0bf58e802e51b6055060054a3610020a81127c82e82f91b0c010edc9f0343f020919042c833ec3df6175b0f6d82eec2b765e64b846c85143ee616f30af9823cc3de61df3058d8216c103627e9155c9d3d47bad5b0d850491fd4ea1a44d92986c2d6c19b6175b056d8309c3f763320a686cf4841539750db2868220cdc29650dbd06944342da20ad10af09fe54110677f4a886c3594c21b35292086c5a2c13161d8b047987bcc3be60b1b0bf58296cb9e97a0d8f7e97d94e6aa5a551a948262c3de616f33c065f03616b62fc50bad8cd1c5e4a0cfb0ac9833e418b1780d840083004efea08d105f082a0413821f8105ad8bf142eb616713a845dfd618021f113710991528feb0c0b0b058242c11e61ef30ef985a2c3bd6179b05958326c6a5227e9235a9f3d43dfa2ab905b097d949c2a0a790efc82612a3eb0c0104ce9b3d4122a0d150f4b824dc135247d9056d8591c16c20934ad7ac56c43f916af58fa38231c2eb608db061387d9c73b57cf5adaa913d2b9eb74f504915b3d61352689533da5d3d6b6aa2bf0aa7ac5ce43eca0cb8a27ac302c653208f31c645a3d63d3a767506b28d4a42d161e8b04c58762c650a08f3057987bcc3be60b4b058d8346c2de617eb052d8aae45f7275810491824f4778e1e7d2dbc8570aaaeb0a090ec9856b43b5a1f97065b82fdc3b5e091f058f834342c8a171d061397c542c4d767584d4999d2aceb17272532599d6b8ea50750bb08305c2e2e0a970b2b82d5c898a73a50f7e99d92b8eb0c01050482e042f020831061887a243b6e08770686859144c8a0bf0a83ac300414125bb50ac0876042b1209570fab83434cf6b164505b09eed6dc0a7f64addac3004133a65b5048a83454139e0a6f06b7834348fb24db5856d8591cab6b08830f1a596d6133a1d93235a8577411a60d0d38dac5914598e166704b385d6c15b60b5b0b13913642d3a0d6d126351ad614121e9d0ec99b0d43da60a73339a85d143e8a08f70497834342c8a1e430ee282d84ae2a7f65054782b6c5e0a35990b138282c6532169d057985eb43cb677358fe9820f44ac167358b2285834ba6a160f344a5acd6180e0a070bad8236c184e17bb0fb391212ba6b099d0ec9912943b060b8304ae82d84926a088339aa9b852926b7e350b6882b443e220883362a5f8d63d3a0c0b0505823cc15e61f730b458232c3bd609cb0f2187714a5aa16d9194c82b64147a2561052c5b0d6133a1d93254a87b742b061d8305c185e0c15a6095d0f29834342c8a175f047f9b65416c208830fcf97d9419be6b952d2a8302c121608f30ef987dcc2d16094b0465821ac3bd6179b064d822d44fd20c5305af835fc2cfe0c7f05df93854e6aa5b5523aa9e554a5aa085f0b6f8daa414b244d50f2f830fc3d7e1e3f045f82cfaa5ab08010600830243fc20be1044482a04159209c117e287e0289ab0c0105048577c3bbe1fdf062f858fc1a7e6e5504e087e0416b62fc50bad858a4184e0a9ca3aad425482aa7d54adaac7a74124608c31d5c5cd56172a20790f9a90d568b2215babeaadc154dcaa0d3f0b1f87f7c2bbe16df042f9e5565d0e1711051d858ec2eb608db0f5d9946282ab0c090b488e8248e296e558fc782964680a1e5f0f5f87cfc3c32165ead2ac5b4415a215e10f889b154172a7f950f9a8fba4ec296c5586009c154f22a0ac9322acbf143f020cd50b9a87bd47a520c46b82ac3004138260558fc09b8845f897f95903c82e543d762e91043a5de5610b60a5b0f79877cc2de61d8b284a5ae5617723d8712638564c924a76150fb182b6c3f4d6d95a0ca89fa42f36085b052d823cc3de61df3060585bcc3b1651958b689425415a14195bb4285b4415a25695155c9e414d10956958bf58206c3de61df304c5857cca1294a9585048764cc92a17450fa2823dc2c8a571505478bc145d520c0ab24ada2542c1a7759332c9b052d12b0d0d0b2282d84760950958400830243fc20be117c257c562eb60adb05ad91364fec9571585b0876e4f061471597828302c3c1608f304f985e6c19562630b18ac2004181217eb040d87bcc3be6098b0af98222464420a80bc8ac2f84510959158fff85fdc175e239904d6833bac22b16d1056887f8417c22844b70ad7d949c2b58e53b0ac28243f7616270b4e82a741ada17891263828a42b261ff10fb187aec11b617a6b60ad9594cec94c1584ce826ec2df6172704b3984043fe20bdd0ac9876f4a02b1e050fcc5805676360a0d391c5ff963ffe63e50ed485ddc2fee0c0f048785c3c100616f7068685ab416c20c45337258f963ffe46e534f289fec47321f0f0ecf832bc2d3e179f0af783114edc969e58fff82bdc3d9e0baf0437879bc16de0803062282abcedcb0d0d05b099b96d9ca6764a372c7ffcd5ca) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x408304045a60efd060adb04dd9460e3fe20809204197a0afd0770e52f41dec643fdd6e8385048248ce90616bb04dd85d6c15b60bbb06038589c9906169d054e835b42f121e290b1487ce299070ce51d655d20e3fe20809204187fbc179a5883a4808324c3d3608f32841c77ac2f3674f4a041c30041ae27d410fc082eec172a17413c4259c0e2dda4d88a381c581c75957b03b67293a12b6071deb0bcd8ef1a96070a090ec983114d97a15ad0ed68763c3e3a1db935015d40e15b64202aa81d8454ef2a5695284a823cc7bae0b1b3a7a5c40e2fb26dfca881c343494056103856d9040e2c4e08e72f01cb00473b56e03860482b4474420c91044498c54644227fb12a45a80e934a1626a501dc8e484065203856d9880e2c8e5674a101c239cd5f97c03860082674188e1e4704a385d6c3db615db05ad8349c2b7609fb0fc087fc42c426b21042c5fff61802099d0b9a87cd419aa08d50eca91ff69bf21f80bdfeca5a413b55bfdb3b29c8e458021767047385d6c15b60c470b9398992dbfb095926fec3004133a50ed05909cbb4997a4afd048a834543d2e093704e7876bc14de0d6f0686826a4edfb093506238591c2eb60adb0bb39abf6580247d8a57ed2af42ce6573d2f9e8d4a413524cfcae7ec2eecc9ca1fbaa67ec200418020c0905049a6f4c97a1581057085b8413c215890ec48255c3eae0d0d2d3e8d2e4d20a0b1b0b8d823cc15e609cb26be8334417c21fe112a482224178236a90f69984f29afb0801060487a74133a16910648825441112528d0ae285904148216d93ecc87e0c148617ad0b2e9f5947e221fbd0eca99562b4fb0801060482ff44ff61deb05f58206c11e60af30ef987b2c2e56165b062587f2c2bd615f304e193ef42d220c91044494a342b8a1641051c9fa029f7b0801060483344839a0be10ff0823b41502088905e085c9412721ec305ac85d643e863f091f3d827d41a266af50fe985eb457c169bd86008282410620c310f44826243b6e08770ef883434188a09bb1e108971415b6096d050e94a92957b171f066b829dc3e1e1d9f065785e7ce9d96cbdb91c9e3b2997b21450af98d91453c164bd8b399f1743bca17e505b9825ccae7a5f3d239e8300c47422144af9ec302c6a6208f30ef589feaae7b098b3db6887828e7b160d040083024bdba593d319e9f972a67b0cd50b9a58cf610020c090af08254417c21fe129468222413820bc10b92944f2b27b1d93047b82fdc161e6ac0a89edc0f4c27b1fc31a5c88e8443fa690505ac85d641ab20b1b0b8d823cc15e6084b1b548286c3cb641cd0476895842fba09a30fe985cf42f5a17150f8e8289c11b60b470ad389e52e07b0c010f7e82ff44ff637c905f585fac103608f3057987bcc3be6172b0b2d8312c3f96085b0af9907343d86093904768314c10460b5905b28344c3fa617ad0f8e8309c2c4e175b056d82d6c137616472a8e57b7610020c0904ce8764c3dba158305c1985742bc2095105f087f84a51a088905e085c94ceba0bfd13fd8df2417d617eb047982bcc3de6172b0b2d87f2c10b61ec3049c8314c10460b5905b282a141a26795cb3aecd2e443fa690505ac85d641636171b044d823cc15e609f31b548796c19560b6512b082a141346795d8fa787f4c4d0217ad056d85d1c18e9615d840083024fcbb0cd10b48832441112528d0ae285904d4ba34b925769a412d4bb0bfd13fd877ac11e61ecb1d808fc22f8bb099d0ec99a4743dfa0c0313fd877ac17d617eb040d823cc15e61ef30ef98302c1716172b062587f2c131615f33c8e858349b3a419d0f6e8760c17060ad3384e8311419a20c913bfa82104a5194d9d84ce85774e13a0c45066883244ae9a528d0bd6821042d3a27830b13506761802099d2d4e831a414d208f723ec8311415b616fb0fcc56a7610020c09384e833442d220c91044494a342b8a0a410f2485eb42d3a0c270b1385d6c15b60b5b069392d92e13b0801060083024a12a0be10ff0907341502088904768270417821725054e824e4184e162705ac85d6c15b60b6505ad826ec2c8e08852a8ec7e0410120ac10f9a5e47614126e1d0ec95a476697223a110f08d4c4428a6905058d823cc84396e1d8ad6876b417ee091f058f822741a1a5a1d86138589c2eb60adb05ad8349ce1d9421d840083024133a1d930fe18212c2f363ae10b8d82bcc14361e5b377685784a12a0be10ff0907341502088904768270417820ac91b54887f42c1a1ed30f21877141ab21f4312b082a742fba09a306138289c3fa6173d0bad8236c2f5a17150f1d87d1c2b4e165104fa82e0c2e867564b776c200418120cd10b48832441112528d0ae28590495db0a391dde5cbb615061e570adb8283c3c5e0c6f0f0f87a7ce9db09a906869c8e4188a78edb672963b68fb27759056d9c3b62c8e4a64a876c9f249eda176f066b829dc1352736ca7b6d6db43e5235291a2c8262cf6db3e7113fd56db65e0a359913fd8d4c2e6db6d6d17828d6646a6227fb0f7e9a5b2dadb1f291a948d16413161efd0f7985fac4ff6696d8b8f98f9292db0a090ec98784c2ee655752f26879142e8a1f450b8b8225c186e08f70f678273c3c5e092f0b9787cbc1a1a09a90b2294d3416c257153fb282a3c15b616270b4e82a742f5a08ed24569c6b42d220c9121d687ca46a520d511a2c85a2c131608f30f7987b2c2fd64bad8f4e8958414720a3d1fdd50eb618122f05235a9e454510a0c0b050587e9411e60af30b4585e2ce69a0888b8d6c7a74b55a08d106058282c6a6208f3057985a2c3bd609cb1a949f4b495295aad85f087f8468b2752d0400830245e0a46b506058769411e616ed0fb985a2c109617cf05408ddec111148ad840083024da5a0c0b05058d4c411e60af30b458212c3bd6178b04e58d4a4ae9a632d05f087f849e9a528cb196c7a746d527d2d9d80828f44ac16d2dab669e4b4ea5b35290b45823cc2cb6782cbc96c2004181253cd047982e2c3d96165b3be68334417c21fe12946877041782782d044485c943f920c4b052582bcc13e6) (ReplayFast.packedGroup 6 0x1ea719808caa490b209e9322c825c46fa20c82a259c7c6417b978b3866d962ce2df617272059522ce132670b3b92c8564aa1671edb0673582cea6ca0814a059c2164da4a0c58af99c329467d16f33ba8189a029e67164505f85dcce17e2610304dd59cce3be60cc3115c5eccea61a0a08ad99cb31c2f3d6b33841a90714c9897333840087a7417ea51c523e996714a98a0834a699c8dec18b175338f568235aaa671ead063b594ce10020c090f4e8774417a21fd10684831dc1a5a17372369988cc3d36099b047982bcc19d609eb0ef587dacedb27ed90b2e82f547791623385498324c8cb215a3314c5b0ce3ee615f30479877cc3d36081b064982a4c5b763df0a419c7a742b3a350919d8580ce133a0d27065396f4abfa71dc53cac5bf4e65e20c9ca7e9c2e6c436177d38f0c832941a0967d38b8c82f728fa70bf528e29bb4ab7a716fd05ee5af4e11060a4504c95cf4e12421734a9e9c349c17b963d38b7687d5415997dd3b32c98992bba7093113849fc8a9ba71deb0bf5823cc3de61f0b04c58b422b3a70a090b4e8cf6c9a1971d3866d85bec2e4e284717e09b49410b16ed385fa85954106976d3840082b641a8208d8a369d6b4cfe457ad3a89282762b5a70bf51a935ab4e1802099d05348c8a2a5a70c090b629ee841a4a0b2504448314c10da29e8aa69c30242dc63665049287a6c7e8a7ba1047983064103215c50ee28fde4b6616f53842293a1458021767057385d6c2bb616bb063d9799296a715a30ee28fd22a6a715f704d790d4ebc4658a0bea9c7ffcc2920bcd0afb826bc3e6e0b9705f787fbc3bde0c1f0be7826a482a644d92f115054e19b60adb04738b004a8c94e53863d8cf6c2bb60ae716005194e3ffe44c538299894cc2920bcd0b0682fbac4a71fff3f9187a6c3b3608f304f987dcc2f567853050682adaf0a70a0d0fff83034f5320ceeb829c7ffc80a67b4305f75014e10020c090f4e9024c1642699305e887f44120267892f8c85cdc3d361d9b1a939ec64920208f304f987aac19d61deb0bcd85eac3e9a27390b3e82d52d327719305b098522e3270c093f9197c8ccf4a1e9b04cd8566c3b36352711729bf8c6a5208f3057987bcc13e61f730ff985aac3ed61eeb0b05822ac3e3617ab056885b4412467a992b21858243b92284505b285f4c52714093b78993c4cf6861f36b789ded0c172d4f13ba8988b9491467f232f8c98524179a082d0afb826bc3fde1def060f85f3c135271030bdc97f8aea2765133da1826baca2779133da1857daf2277613388982f343b72158eb889dfc8c3d36159b047987bcc3bd6179b0f8d973d2ec2709a939095584e14121d930fdd8589c6a4215ad0ed685c72e4274c130feb85f3c179a67a5110693b0c3b9d4c13a3a19e04ae8270c010f9a85cd4172a6200bc09dff8c116e1def05e699694441a75252171823baffc763e32bf157f8e188a7b02b7f1c7a743d3652c50acd55f8e84060adb04dd9af8c188a7144b5f1c779458020ae70aed98702c7c709b70ff782f34cb4a220d0b779d49485c555e38600826743e6a4cd90b9a5678eb5c671e30f2290b8ae3c75ee3388190b8c151e1db9277157b8e85c617b92771c28243b2617450fa2831147f2251a4ad71d0b8c3c8a78a2a571c24d43b2a0bdd06be99c0a85c71eb9207182f942fca09e50edc85ee4f23a6cbd0fc78595c136e0c0f0b17821bc133e7462a071c26743b266d230ec185e0c19a6165704db8303c2c5e086f04cf9198c110a09a9050496a8c3c261e85054287d3c4d020adb0b9d87eec2c0e5163388187e3c194a3acaa8b1c3004141259c90f68878442c2217890b388764443021ff0a331d218c17ca17e504f2876e42f72791d365e87e3c2cae09b70607821bce8c729e11a98887846a522f051e38925b4e20548638ec99b48c15060cd30b2b826dc181e086f04d487614f74557a394f08d4c443c268a2bdd1dc68c10e6167306b289fa43b3e56a30bcd8216c110608f30f799f28c3e1616f3056d9c3943fde3c710be692562e34746a32b518784c3ca27103208687e3c6a524fc3231155a8e3b3e3c8724b651a8e141270a32d51c767c2ee608833951df28c15b61fbb0b138cc82f9470c01066d85bec2c8e08590b9a87cd4124263a0bc51c28b4cf4a50a2b451cf1c4dc0548a385169fc8ae147410d2851cedc4c1470a2d27919fc8e15265f238ad182e8c43f54f238f4d8566cc64608f30f79824c43c621f730b058a11478e20ad0b191c7a6c4e1208f30fb98f1c2da470a090ec99848c2b5a1dad24919e4743e3a1de535015248e3fca15e5350185c72c2475e230af2973f46a415e23ba6182672dc4709a9062287fc2ec47782326119370c8c47099d0ec992c0c3b720c450ac18760c17061783066987fc47d026f82a611c26743b260ca30551831149e85782384ce8764cdf860ca3055185a8c3ea60c4f06229250cce856fc3a6e193f0e133a1d932581876e4188a1d830bc18334ceb860b5b0fad85d6c11b60c2705039320ce4854dc38fc792c0aeb87099d0ec992c0c2b061d8305c185e0cdf0549c3847b82fdc2c1e0b0f0f3b9080c188a1db9196353b0ed986092f0f978311495861ff105b89ed0c2f9d4ac38b5d856ec2eb61edb05ad8349c3c8e4a64b661d630c163e4242ba61d080cb7fa0adb068187c0c539158c384ce8764c84860ca3055185a8c189e0c4524a199d0c9e871ff13da19350c183d6743b6a191d0e183e7b43bd8c82f34b1060922a5a1d73e418017343850485eec168e17893ea1c35b412920c74b6a1d950c9a8716bb0bad82f1cce05654384049f5042f7608db0be399c0a92870b5b0fad85d6c11b616bb06138321c3fe2724306728dceaac870c090f4e82224a6f21de1126b878f413297243850482a7414522fc4a121c26743b26352925818560c3b060b830bc18334c3f1e0c450edc9be0c3eb608db05038eb2c19ca1ea517e25be0edd060c9b0ef98242cd3060ce528c1830042d761ebb0bad8236c180e0b470f9c82ce43e220a21066887e042bc20b95043a5e60e3fe2))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6a1b06b289fa42f360a5b0479877cc18161d8b38525a86ec5163529390dc5a2c3b1655f90479877cc16360a5b1c235306e19a2171b0ae085a4415e6528d28b582222d0375e4d255e5206e12860cd8b80dcac3c689d501babf59806ecd16401bb6c2990948bd635292a8185b42efd74deb0f4e55fae1aca27e90bcd8216c11e61ef30b79957aae7d715b9251c98baac7d70c0b0485823cc3be60c9b2d81537ae66ee30170b2e557ae181615ab2575517ae10021e9d0b4587a2c13161d8b047982bcc3de61df30ad582c6c135617eb052d820d49d1627390b3e820842ea94aeb861a9412c106952eba5398ec6ac5d70c453e55973aaf9d7606b0404573aecad617d7051782ad4eeb24203056d826ec11f616fb0b238259c10121ff1051893daceed616732db553daed6d65b6abbb5dedac2b9e6e852cf1822baf6d7736b2db5d81ac115d6b6b854289a042c9d736ba6508883411626c9905e75f5ae2e560cab0479827cc3bd6089b3482595aefd56696b0577965ae156a42e2b4b5ddeac156a4a6ab8b5c28e415b1516b8b2085714afc1416bafcc85d9451755e6b8fb985bcc2be63dd7047987bcc3be60b1b042d8206ce9e94a6bbbac9080c15b609bb047d85bec12ce08092331981ac88d616730af7511ae8cc6606b38a2857bc3b72098f11729fc8ac0d72fc10ac98264cdb964c150f31936aaef57099d2ad59dd6484062fc1056d88414982a09bb047d8259c3cba080904c99b72c9b5709e32cfc97992ab57500b0af782a141a9e63f313405a6ae7e220a9d247982822a3576f3306a7586aec51676c510a25faae10020c0913e4992acb15650ab38a28ecc4ea0609bb0404876e4149e2e27054282ac4111d7cab850482d6c5f8a34490bad828a4ea1164ab840083024e15658ab8ee882f443fa25e8ab855d1caca1577759210182b6c137608fb0b7d8259c10126dcb3dbc979928e5771453595876e465616b2b8b398ae9a96571df53c7982b6c19b609bb0b2385c9caa556d2bb3819578c1afa7600aa95c2034b316592b0b6b958aab257512b2b15858dc89b20d36a895dc5ccf316562aa095daa64f742172512d25b8ae114a0ced0fe45d8aeab6a16aeab15c3114b456462b8b5782d84e2e55a2b85049472c141e1ef72729990acd12a1f0f05b082a1410121ff11d74835dac85768953415510ae2ce20aa50482560ae162261cab415c7c3c2ce60b610504820243fe20a310efc859c4405217893960835dcbd961fa30f4d8266c11e60af30615824ac10f23d3cbee5c90eca9a55dcb84588c602db970c0104ce9c3e417722fc1260a8264c3cba0cfd0fcc833043bd151cb9d8d9fb2ac3970d6d061283322fd977b793f3257b2ed5325352b765c7a74164617230f9187e4c176e0d0f04b782e742f2615b93865822142cca1e653265877d4101a1eef39d29b2f2c99750cb23c582c4c173e60cb2465d4ecc763570cba7a59432e164260cbbdbc8283484060adb04dd9f9929e970c452ac59be2cc69635290b458262c11e61ef30ad585bcc9895634b84009f12c3ee60cf3047982bcc181615ab0f4d826ac15d615eb0b6882b44186a0835044982d0410420b9f3b2587a445109764b860487ffc2eaa0a0d2101929cceeb20adb1d8d8bf04ac0a0bc905765f12eff161ef305d59312e186a0835040082a5415020955040f82834f6663b1b1b7f5412e100216d12c0582b42ff17160b2fc5c262ca3296f8b8f7782d8497166b8b044991e2e3d36159b04799ddcad7174e7905cf52e2e1aca0ba504328d4a4f742168b0449823cc173e5da52f265562e3bea080d340587bbaf3174a65069b5662e3eee16cf25328573ae317176f0f87857bcc34a6d22bf45c3434bc455e8b848087824fcf14e8bb59987a72ed172e810f4355a2e41ee3088b345c7dcc2be608f30ef9856ac1636081b343054a2e1a1a1ef6b145ddb14f11608f3060582c6ce14a09230ec5957e42c863ef0bc45c5a2c2f366772b445c58343ded488b8af99a714ce65508b9a9485a2c13161d8b047987bcc3be60b1b0bf58296c778d470b849485e22f6171f1b064d87bcc3be6088b04859d42ac617166706b385d6c3db66d0b869387bec8165750b867882bc4100216d10568825046191690ba8859242e15b60cdb3c055442e2b0e16271f8882a7414121d932a52899442f663f2ab305c20041812080d32128ecc4db0a6c3913ec85b442c12322104249cccc587e1fc1054085644c9620cf2bc05d8694e349580b85a09e892d017775927d99b052e017352938525402ef1e60adb0b2385c9cafe6513927d985e543e6957f386008336c2df616470b93959143f024fb339e987e62c7e70adb3c7950fcef00a1788bef9c302411121de1191087d442fea1590b2f9c20043bd617eb040d9374c11e61ef30ef98302c3e16098b0af9833c4ade60a80bb79d5194b1d956f38604876c481e60888bd79c7a74a5e60a8b123d877cc9fa552f3860487a7415e20cf10f18876c41112168b047987a6c4c123cfabc79c28243f7616273882523cea54a1ded38bc543ce2e4e09671310503ce10020c090424858c461921f50bbb9c7bcc2c166114b3b9dc294870a3298bdb9c200418120c0b0f8585b4415a20af106788212412821fc104e48b382eae70b1b064d823cc3be6090b308a565ce2fea09911a9882b42e2e70c0104ce824541a2a09350b57579ce84060adb0b938259c5f8209930ac99f694b3a55a738f9a9a1cc2e694a7384ed8cc1472f152738be182ce2c4e7210505cc509ce6a622f04be39c76e4be655c738f9a85cd4c8e616c105de9d192c8e70c01383985e6412421f80b439c3004ef66099cb839c26749f661f350b9a85e642f2a6fb3857e82f729f676b2104ce5dece11aa5958abd9c336c15b654a513288269465556bb3b2ec82b6c19b66978a9d9c2d6c19b609db0bad82b6c2bb61667047387c9c5f8248b2a2d9c2364eda60ce8acd9c300416321f81055882be4180a15f0a0d9c3004133a09e90f7491ff29d67099d0fe1820543d0e15870ec385d6c15b61edb05ad8221c1a4e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16452fe3833bc884e08833d135e49e3d3a1fdd051e85b62924f0c0104ce826c43f020cf90f31912cc3f316e2786008251cf80615db0660827ec18b17a2786069fd94baf60adb3a098239c188e1e470bad87b6c1a4e0d6738599af4aa84f7d6b05b25909e11b60b26a213d4d942ece08e7057385d6c15b615db0b5d831ecfcc97fc786069d04abf8f61872e6391f1ca6ca08e7056d9f31a8f8f1fff0edc9ca44de626cf90ff882024fa820bef0ee68c0346e3a389d13f4973d2ab8f0a090ec99431c2b5a1dad05d69271e18020a0d0f8e8309c144e16270bad8236c15b60b5b0fa382d1c13761ff1040494b1c3f021741114354b1e18020c210f1085bd2f98f1db938e95731e47321deb0bf58206c11e61ef30ef98302c131615f31a949c31e49c25efaa863ddd1c3dfa1db905069dcec82060adb2c595dd1ece766ebb0edc9c5128e8f1d930fff8348c3ea61e9f054f9351c2f3e167304019d3ec105a324ea6a3c5dcc598e0a0d2dbd5951ee28e0d230bdb879bc3d3e265906275c51e10021e9d0fff9ee1c142a16150f0a856bc175e1faf0b3785a3ca48e1efd040182dbc2ee66906a923d811c2ee65d072c5885f542b561dab05d5823cc15e61ef30f6185e6c3ed61f1b06298c8244021604785b7820b42faa15ab05d5823cc3de61ec30bcd87c6c5e717b87b0c39261cfb0e7587045b831dcc70f0803041699ceafb0f0a4f0ec78200c8912673abac3c7a747e3209831bc28347c173e71873f7d5261e2ee64e86b8c3dbaecce0e5ff0b0c3c7ffc3e3e0c9f055b89964171d4e878400830243ffe67070ee882f443fa208b7055b87adc176e09010f048575ce90e7e792e83922c2e90f1efd0bfe88e64d80e1deb05f5922c411e60af30bb585bac15d615eb2a0387c542d1a098d0ae98fc22ce0f4d070fff9cc1c860e1f1f064f9f542e60f1e1f068f88cc43b1d4307b39d9aac4ba0f6c073c788bf029a0f1fff0f7e9641c3e3e0c9f1d2c82e3ab20f4e073483c283482064a73108296deceeb20adb04dd823ecf9d54e0785048764c2b5a1dad05d682274141a0c270b1385d6c15b61f4704b39305440620992b603df424f1e24bf93f025501e2bae09c32c035101e49c2352928ca5601e10020c090fff8774417a21fd10f04834242e6e48b13f6c87754637157fb8400830242e021f610470833843e120a570b2b8355c11ae23990bb9877ac11e60c0b0f658334410ca71fb0edc8785cf2b23f08b8fdd0814a3f70adb05069442a83f71f733f5d5fbee1006673aaf7dc5b44ad2a0ad0a77dc26743b26158305c182b4c5bf60d473c5285d1a95f70b6125619b88c101216b13e0187cd441fe7bfd27d95d3eede3624e12b8d593ee14ae0d5722625e3ee2df208ceac7dc302414121e9d0bc497eec15920a290420822243e3a1ec50bd682de43b1a0ab5059e82652b6f70a0904b382d9c498e0adb0aed8589c3b763e86aebdc267416b609db252085d6c2bb60c470f93999643e6a17350eca823f417b9617b8b5d856ecfcf7175b0f6d8349c3c8e7dd2bb3dc30043f020b95049a8311c3c8e175b0f6d82eec2b767588b13dc7fc4d8f615bb0aca95eead8f7099d0ff885aec2b76175b0f6d82d6c158e0bc70f239578c3e1a09350f66832f442755fbb86008282416b60bbb21ec55eee8b220934b3ddc2d6c17760d2727d9902cc3df61edb0add87fc410127d412329576ee5e624d32b6ddc77d4dd7675bb84069e3cc15b67759391c826ec11f616fb04b383114ad767ceb0af75faee131635293fc55baee2ee644bb30a45daee69726904ab5dcdbfc7f8966bba9398804a8d7776c510a29f86ab577160d2cb583114ee766ce535d99e2ec179a4352ae5dd1fe418b16cbb8b7d85c9c44764fb323fc592ee428a700aa25dc7794dbf178bb84ce85bb4153a0c270b1385d6c15b60ac705e38349c2c8e1f0d36955dcee19b67b253e5559cee9cb608730ef285f94580217730bb387d9c11ce0ae70bad8236c15b615db0b5d833ec188e08c7066d85c9c18f67c3b0efa82034cc7671731c4c90702bc770c010faa994942ee263a1049a598ee8c563b1b3d1dc2d843ded5a3bb0d282bbad47708012ee982a04cbe67af2b11dc2d8c2bf1423bbeed82672f8771e9d2fed82c8c2e461f9305db8343c12de0b9f058987a6c11e6168b0adc8d4a48f160b2120e057f6e10020c0931ed8774417a21fd10b8485b5c2c6e1eb704808782476367e78b1edc9f243d725ddabeedc22f416c55ddb8f289c76c3eee16cf04578ec6c10127d092f329adac14624118b8edd756cfc36575b206d9d36cedb60a0d2ccd8ec6aedb76d85321299a2c8bd635292af592bac11e60bab0ef585e6c3de61f1b04919dfac3e1e6014ba6dc22a4b1b61f0f30d29982c2bdd58db8f429b0ccf6e67b0b04799420c124540db8600826741a2a0b1529ad828348c55575b860082674c6b60915068a82c549e3616af29adc2834c935635b9c4c9956cc036455aaeadc2c84b2b6795b22ad8e264cab70d0d25325156e3dee41c0bcadd79ac49c1595b860082674122a0d150bb793c6c2d5e24e114eb8903ce0354e5b8600826743ca21f71376592caca336771b0534859a42dae1f770507856e487360b213dcd98494ed8a214506229a22c10020c091d8287c3c2ce6479b0edc879dc6a6221e104a1830446a524c1b049151e6e658e510abdcdd4e6c3dee528b24b69c40c9385539b9d9898e6e141a49c2a1cddf86c141a6b352ccd8ecc4afd664250f3b87c443e8654f4accdc7bdc92da710305b09270aa3370c0104ce824541a2a0b150b1b85b3c18de15b905069abd4f6f242032ce982b6c184e0a270b2385d6c11b6176705a39a26cc9365f1b0b575926eafd664250f8887d0c3de9689b85909c5cc53ae509b8fc187d0c2f6a73d9057a57c6e16c24f1ab78dd222c3d394f1b86869dbf2ee370a0d39f555c6ec7d6508b040087a74b2e60ad1054887a44c62a491b047982c6c778e0cc30fcd8296c2cba0af30ef99a71410161d8b208d5246e10021f730ff985a2c82377df305405f86eed8a) (ReplayFast.packedGroup 6 0x5426b0c7c7e942d0a7a8f04798232c3bd627fb270c9562414720a58bd47c302c93ae7936b547dc40c189e0c99344782a14119e77d313408221c190e0adb0bad8236c3f7616bb0fad97992d11f76230f7e94ddae11f1df50406827bc8e1e0c1f27879bc3e150a4c0ea787db7dc981e16c50fd190c3a8e1f67030faa85bb42f8e75c1046d835c43eb6767aa187c2934179a6e0f3119890ec110e1e9b04cd85d6c11e60af30b5d830ac2f36092b040494b4c1462317b04bc5b83efaa66233121d87a6c1336159b1a94823cc15e61ef3061585e6c12561e5b04559ad9cefa60c4ea607c233cc81e27030fdd5903e14122681056d82dece01e175b227b5c03e16b608872f3287aec2b7608db0f6d82c1c3c8e7fc725fb87be413f2176504cc8341297ef0a09045882ac42f125fbb0ef682a946c4d6df78fe187bf4c7ca16233e51877ac2fd61feb056d823cc3de609f30fdd877ec2c0e17470b138769c3d961e2b0b958596c13160ccb042d858ac2cb217431a949e3dc119e5cf7b27b85d6c16b65e6521aa9d04ac9ef0a09227bc5aec6dd178f78b629ad9c16ca0c4f052c87894bb6e0ad8a07bce9e42e697f778bb996dec3d256f778b0693dde8e8e09eebbbbc3004133a0915068a876bc14de4f1b0b5752dde2c1a510ab9bbc578419a1537784ac9dcdc4ff67b270ef5823cc18160a0d28bb8263c2dde08ef0b578565c13de61033c59545de1802099d333b824541a2a1e970ed7829bc1ade4f1ab33bc28243b2662773e3b856b43b5a0bad0fcb9271ac4ef091706279370af8ef099d0ec991adc19ca0b7328db9bedc2b061d830bc19f28c15b61fbb0b0385d1c2c4e5db71dbe87ce2df6f099d0fe19235c1aba7ca3056d87eec3bf616070ba38589c3b4e16590ba19f69cbb6f0c090504857843fc20889056485e241ada1f1d063a87dd411ea1f38a8dbc267412ae1f57208182b6c2df616470b9395ade80125e78b35bc765417b946b7b45b8255c3eae4103056d85bec4ae952b7840083024e16e56950ff082f8415a20889054085f043cea16c30be48d3e2d16f0a0906869ca8ae16f080138e8833442da215c50ae094a342c821f58bb9bd30dcf66e496d0bb792af2f66f1e9d06089e4dc18160a0b0b05823cc15e61ef304658272c3c360a59240d821f4147a1602bc9bc200419a216d10ae094a342c821e41351b823cc3d96166b240d9069414b216750b65832d43be60a6ab51bc232c10d60a59240d82f2c3be6096b20d2859d419694c378ec98263c2dde08ef0b578565c13de15ef3c5985dcc15b64ec52c189bcc43bf608e7371198c2c2cb209930ac99cf5c2da61e330b0282052e7af1d9304d287acc8e0543d78bec8e964adae76d73a6b85dccb3ae08f3396b8304493ad59d78b4585e6c82ad49d784008302c3d962f050668832441472528d0b209206aedaf5ad713fd55b5e3d5a16ad2372857bcb5af1deb0bf595cf4bead72d7a4b6823bcdf2e5957340d85bbc2b2e69070af75d35e2bde1d9f0bcf8335c2ede171f346bc583491af6ce534855c35e100215c12946821042c1a77f4afabc23cc3de6172b042d90e5cb92e0b64a3abd055c2f36085b047987bcc18161ecb0b7985fac880e515737cb9655cf2ae08ef0b8f826b492d97957bfcb96a5ab2af1d930fa985e7caf2e09eea8abc3044975a0cd0a0abc26743b26425704ee8228c194617530fa987d5c2f3e16930f5696decc4ae160d04f75895e2baa6546a12bd0e5ca32e0a092e4b82d942e561f2b047982bcc3ee61deb04e59101ca52e6f9733cb87624ff2f0cd72bcb8565adf2f1daf0bb785abcaf2f1ead2f2659e5e14121d9338cb856b43b5a0bad047785c7c135a49c6a1cbc30242b4a17250f928222418a61fe13ccb878e419a17997850582bcc13960c393cac5c65ec32e5197ae4b8e012c32f5c9705b285cac3e5608f3057987dcc3bd609cb220394a5cb52f7fe5214b87ab4bc9a16eea94bc3044f24e2560a14bdff943d5a6906ae4bc77145fc16c978fff8227c153e0c570bd78587c83ce15cd2f8b85fac3de6098b042d8d4a44fd26f16af8bd6454d5c96f178fff99c5c3b7253e705c759c5e3ffe4be705c79e2cc15b61fbb0efd8581ce3ce69170b4f96454135a1deb040d833bcca2f08f30ef98302c2be670c6b48bc7ffc100627fb04fe833bc3bd60beb0bf582cb411e60af30f7982fbc1816172b04058312c13560aeb04c58216c4aea1efb0f6d856ec12b2165927f382d94afce6da70ee2857c418a615b10671833b4dc5608cd044887a4416a94fe78f1287d0c759557e786048dc84178a0a49062985b0ca6f14be78fff85f64a7cf61870677826b42d3e46e505fe95cf4be7a1deb0bf5823cc3de61ecb0b958216cc1cd71e78504832a42d521788a0f3c2824e5ce0be5065485aa42f120bbb0fdd85d6c15b60cfb066d92b9e2e4e5cbab973c7ffcda4e169f0b3989fec17fa1deb0bf5823cc3de60c0b0f6585cac1316085b1a949359c171e60e7a7b38dc842e4a0b650ee28fc229ecf1fe10ae28334416ca08390f929e56418a56b678b6282d943e4a092506298c5ec3c861da31ff8825e29acf17d90edc9c59c101216bb0add85d6c3db60b5b36855c59e14626166a8b3c20b4d655616784ac9ec9c6a521fff2cd387bf44ff61deb0bf587fac103608f30f79827cc3be60c0b0f65878ac2e560ccb042d858ac2be60a593c5982b6c3f761dfb0b0385964db4e0b6535d382d3caf4e1fe11b909b5e41a4a3c08abd3c200419a216d10fac85704acd16ba78504822c42f120ac91b9087f84fb4f0cd12ed3c7c44be656da7850487ffc2d8a15c505a78dc8411624298acd3c300414121fff2f3597c9c854e0b650b6285714169e3721045882ac415921789232982eec3f76175b056d85aec19b62a40a153c7ffcb14e24e1067799eec2eb60cfb3c5393ecc4ae978a7bc789194ab14f0c093ab98248c19661e43227a915943b920ad0af93c5cac195608f304f9877ac2f36089b2e7a5ec9e2d16098b0ec5823cc3de61df3058d85fac14b627fb2e7a5b49e3ffe))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x80d327d913d412467b2714eb95a2accff597931af519fe3b2608e705f385b4c2bda16a51d63549fe101a64fb21df94efcf64e5e6b23df9f0bc12460b1b0b8d87c6c11e60af30f7985e6c3ed6159b06299befc964225dcb7dfc200418121dd10fe88568c417947bf8f218290c18a63e77059097a0449c153bf84008a81c3d3943bf8ad58cda417555dbf85b085ab4e2894dbf85048764c1a6e0997055791e7ca87e0b211d8d85e8416b61f5b066d85d6c11b60adb27b6829ec1a0e0c270ef387eec11ce1df50ffa9442c2b9a0d2d0f78827c43ede1ec3369f87d0c9e7e1ed30ad18dea42da61e5b0af682bcc193a099b06b682c4c2f1208e335af53cfe7e120c5305d185e6c14b608f30ef987a6c3b1662331a94876943f4a0a85256f8353ada7f0c09050487a743f061e4305218314c2f36085b052d823cc3de61df3060587a6c2fd61d8b3119859746a520a850fde82b8c1a9e41b3058987a8ce2be15f90b5287f142f122c69056487c444fb5543fb8a2857341a5a1f6f33ef9a0fec4661e9b047985e6cc07f1ec3201fc314c3c861dc525a982b0c10da20c93dd059f7e2cca1da50fd282a141a9e7a5f0efa98d7c15b61fbb0f3d8589c11ce0be7236787d0c18461ec330ef8fc244ac237a90ef5823cc2cb561df8ec982e8c95be1ed31bd485b4c3cb615ed0b5291b7e15e61fb304cd9ab7e11c60b12a56fc28243d3a1fff062985e6c14b608f30ef987b2c2ed616eb0f4d8762c162608e335af85e243f120d6d04588c1a4d8b20c6d064e857842d2208ed0b6c919a4167a094d05465ad7e3b260aa50ef68e87457b5635f84ce8336c137616fb054385c9c65527e5f2e5d825c416320d7d17988f8242be1715f8ec98239c2da608252f105f97e133a0cdb0b7d85c9c65525cbb05ee82c646d017a5fbd93979aced765f3d1a5c82c6c2e3608f305798212c2f361e5b222f9517e3c86645f85218fc2288bf4f6d0506895843d860ba3062987f4cc44217ad0b489e514839a0be104769cebc4a91679f8b20833a28f3f098f28cf9ec9cfb3e71450ae6834b49a924d1f3da15f67e16423b1b066d8283415b635293ab995ecc124615cd0f218290cd6de21faa8cfc77d4b53e769f1d8d957bcaf661665334f5da7ee28a4d1f334fc57341a5a243b0fb756a7e6a5217f52af79c5142b9a0d2d0fb79347cd86662330f4d8266c2b3608f3057987bcc11960ceb04f5877ac13961e5b04558296410021e9d06119787c43f6165d167d877142b461fd30b3e829f47cf676d304368233415021fb1362c5347e133a0a8535b78353c15b61e191954830ec2df678b30ecc825c4157a4d3111bd5787e3d3a099d0ace85f7417465bef056d8336c2df60a870b939e2ccbb760bdd06be825a4883e0a8506a783294efa6177927595107e10020c013619988cc55121e9b04cd87a5411e60af305408232c139609c1160387e042d8a1ee906a756fbe2b0e6b6f311987a6c2b3608f30f798246c115615c306598e98c16c955ef84ce8764c16423b1b063082d6c3eb60cdb04ed95ecc2eb608db056d8576c2b9a08ad069685e1c1a8e0c270503877ec11ce1f270fb785964d6de62330f4d8266c2b3608f3057987bcc2f361e5b0b0587d0c184637a90629887ec166617dd0b6987e5417ba096d068c953d43e226fd30af087d42d6df0a8506a79cdbe194a1e19386758dbe3dfa080304fe82ff4b55e16ad2172834dc132e1eef05778573c3d7227fb0ef582fac2fd6081b047982bcc3de61df306058592c3d96172b0b2d8312c1ad60d1b04c58332c18d6085b0af98288c8d5e1e511a949f63c116a43af04c790f5c4f0a5c97050682a141a260d4f0411820048b663f09051c87f4c19a241cd0bd682f8411da0a8139d7c327413823a130b1350ebe14121d930bec9e2cc14b20adb0fdd8561c2c4e08e72757828342b860b330b69825b4193a1ded0bc48589454c54eafa95b87e94150a082322d951abe16427aaf9a9497beab55f72af1d8d947ec19b572afbc57877d4be6244aea157c21946a52168b0ac5823cc13e61ecb05658f7ea895f69e538575e2bea216773b056d85bec95cd70afba97856e49a5e27fb0ef585fac11e61ef305f98302c13166b2f259799d942b9d6b2fac9782002965f68d7069b8263c6a5276d7054282834a3556d2f9a949f63a9a5f68d705775d4be2fb278b3056d9442c2c1a712eac97c28043c020ba112085c4be1a6e099705778573c3d727b2704868d4a4a6ed762f860082824156208b112045e8be10b20c590b8c906ca945f422f3917c2b6c11ce6ccf2417508be19b6482ebe17c77ac6bae17eab617c56e458614c2f8f17914942b721db9132c82a3af05f0c010504820c41011482f9d8d9741ae05f082d069b540be76360cdb18dd82b6c11ce2c01297598522ef9f16970f1b98052cf9f0c01050485b843dc21f170f2b8565c101a3d45048b876e4be660c07050385d6c11b60c270fb39780af39f09a905b082674939f4103056d8591c2e4e4fb30b9a87cd411aa66b6a767c2ee415d217c53d69888ea8d9f1ff5390d9f63ab59f5abb339d5ab3e15b656133c795cb3e16d20d6938ac58b3ecaca42cf8ff29de94ac255ccf85a185ed2d99f0b5b04ed85d6c2bb66dc4b267c77ac103608f30ef9857ccabd548cf8bd687922e19f1d930efd8581c2b0e08e70b2c99aec10294f4fbab9973d4f9ea0ad123a7dde542da17b4f84ce85c74184e0a270b1385d6c11b60adb0fa38349c168e096717e08564c1326203105ee8bb842b7a17b4a4a7d053c4731714f856d9453e14121fbb30275053e3bd617eb040d823cc3de61df306058262c2be65194bd27d584c84055a4f868685bbad49f17a50632879944fd23805042d8296c3de61df30b798762ca89f3c7128ca5913e141217730f498599c12ce175b056d82eecc09f16272b098cc82ff1f1f7104ac87ae48f1e179f3fbb877d4deed478f8f09859cc3ca2708f27bb9ec9c2baa352906869aa3afb1f094306089863cab1e0c0330d55563ef51e08f30ef585e6c4ff632993c9b9725c872e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb810f449e73b5b430c01050482675d3420a690f34823dc1aee09a921019cb0415b60a8722159394c2f11e9a1bce7aa68618021e4f2561826a4dc46080904b882ac43f020b5b04ed85d6c2bb60c470f9393eccfff9aea1f3508355c3f6e0d0f0b97b5a873b8242cf283279a8614121d93791085d143e8a08c50b8b87f5c186e08f70f1782a2412a60b5304d487ae416c24ac337118311410128e21651085d6c11760d070f438351c184e09a705d3a12842b2a30c10bf292beb0943b0a10b7687c74153a17e538d282b6c198e1f557690824d361430c010be782f34c46688210f4d8266c2b363529047982bcc3de60c2b0bcd824ac3cb608ab529087c74153a17e538d282b6c198eed21049a8e8943e6a0cd527d982c9c3e4e08db0aed8321c18ce09db0b0987e04efa60ab105479ad9c3c9ded2185ca87654136a7ffd04d882d8ca58e0d0320d985be34a43ae21040a8287562420b950eca9fff413620b63068185be412e241b2d890c30043f8609350f9a835d484761f030bda87ed42e8617412b60826c35c431db9301f82a3b1c430c470bad82d6c1a4e4fb3371385f943b725f6505479e2ec2f9e7d53341f7a8862eb60b5b30d27288616b60d2725327c8863d72c221060b8275c13526ad36ae0708873782bfc10ae8856ddb98215a90bdc9040c15b616470b9393ecc133a1f350b9a8765417ba0afd0ec2821642df60adb0b9d8fc44176a09d0c410c5a2c131608f30f7987a6c2fd60c93054982e8c5b7621fadfe0e770410020b01052bbb70484065bfd056d8591c2d8e1dc70fe385c9cdcca1f0d7ae090125b7838b417a2066f07978217e72167a51039783a3c10adbaf3043fca5613056d8336cb475a3c1fee0857441ac2dcc0fee0d0b3d7981bdc184d49c8e489b19dc1ad67bb70617ca6122d6e0c28b53101cdc18bad8351b1b8309a92f8d7d706133a1f55257175706ce7685c1208182b6c2c8e462ac2e0c30041412099d0ec99c8e484060adb0b638771c3f8e1fa77e60831a42cd216810bae9394d0582a2c10aca829b4be361f5504468ab243f1a0cb10f5885d8c2f120b730f19828cc3bda59d33eb28289c11b6163b0ffd82d1c2e222dfb0aec85dd43ecaa540d160c7c34c7a67d52c160c2dc4faa5fcc1a26c96b3b798365652d677730618020a0905c085e0410620c310b4487a242fce1ed7043baed042b9a0a2d04d4831153181d8c18efa9040b3183b74105f885aec137615bb0bad82b6c3db60d270bb38589c3df61e47160082d849f66af410efa8e76b5e83099d388183434ad6e1dd6dba0c279417e209bb056d876e43bae41030efa9c40b76836c334620831141352b8410bf2b290316830be544a07cd063ffe0c150b4b828dc3c6e0af70f67856bc175e086f0f37826a51a820aaf0416b1e031a8315d54ca085735ca821de547c0795065292680ad2a0c2824113a0c270bad82eec12f6470acca0fd1042fca16ad39d29fa2b128308010604b99042e021f610670993ec101a09974a20878b43b2e62330f4d8266c11e60af304e5876e43c2e5fd31b5479907b482ed81339daa90472721ec35cc07690610021e9d0ed4ab603548316ad339d7290618020a090418830c42fce1ed70f1bbb604166e16ad05f885aec1376175b056d85d9c2c4e9d80c620c22a5d101f4418fb8ae10368830d0d34857510612b2bb00ca20c305c152e64fb0efa9040ce4725202dc20ec1043b520c1704eb82bdddb02673b0b5687bdb6083df810bf382a5cc9f61df504068265c2d5a50652ff177e070f020c150f1bb1e042d5a9780c7c0d7be4580208e71804913632f030c4505b097be4bb7dc7819542916630f031d856dc07ee062d5a0d2d0fb776e0618020a094ac0820c418621ed776c082cdc2d5a0bf10b5d826ec2eb60adb0bb38589c58029d818b068e76bdb03080d35956b606175217a90fd4821a419ee179d7a806560612b2bb01544099cedb50216ad5cc0c30243d3a0d2d0fb7890ecc4667b430f4d8266c2b3617f5047982bcc3de60ceb04f58246c2f361e5b04558314c807e1e430ee28568c3fa615c31f3d821b414fa167d04448c9ec1199da81860082824166616ad0b57834b49b7e0ce50f728b0041a3a17670fb38239c15ce175b046d82b6c2bb60a7b06438319c19b60907333f831ec18f23e69111a825c42de21789123987e0331036c337440cf1c4d475a881840087a743ffe1da905d485ea43f520869040b82b5c19ee1df70bfb8303c2f3a8f010b7b6bc0619b661a5365d63c062d5af501044282a1412ee0b612edf9bd4c19ca09735c806ec0610021e9d0fff85754dffe0b335880876a4175217a90fd4821a4102e0ad7067b877dc2fee0c0f0bce87b0c2ceecd018fb8ad405ea030c4514ed6d406110a0a8504bb8329572023b1b33928cc2c6a35b9018ec982d6c19b6175b056d87a1c11ce2c0118096c40610021e9d0fffba804182a16150f0a82bdc2b5e0baf043782034a77e45990ad582214150a17330459823cc129e0ceb0506835343d5e0d2d3be7903e3d4031fff79008215c156ee000f900f4005c402a2010b1bb8003c403080d327d6880610020c0904069ec9cbcd680010ee882f443fa216d7045b824043c12673b069685cdcf6860885054282f5cccfe0adb0efd8581c2cb27bc50f8897ccc3d8615d6e800c595c136ee00184069ec9cbcd680019a9489384c99e4f4eb7ffc2674e7fe16dd0b2b826dc181e086f3f3f82034bcd647beb9ffd0ffc550a43bf29df50ffe10021e9d0fff9adfc18a6179b0fcd8216c14b608f3057987bcc3be60c0b058d8346c2de61d8b307f876a4175217a90fd4821a4102e0ad7067b877dc2fee179d04068d4a412463c7d10fe8570c2cee1e9135529b0bc16420c451a8d8a76c66160a853392825dac1ff0c093bbf82c242c6e080d23df8248aeeff080d3f3f993ec49c23e76bdbfcfc2414b245b2b5bfc790c3b8a7d7f26bf822dc3bee7e7ebebfc7ffc156e17f73f3f535fe10021e9d2cbf82ea43f52080d1f1d565fe18127e7f0584858dcce760d2d293f85cdafcff) (ReplayFast.packedGroup 6 0x467ec418f00c42f360a5b0479877cc18161d8b75e8700c614121d937de885e243bda0c9d04b6abf462da60b3306298790c2b4637a9233f8796c11c60af304cd82c4bf7a31d9306b68327537a31ec31af07af461412a3d10bc487e241ada08b106649b1642bc22c04d1e8c2b242ce21ded362c824a43fc21f110fa87b74614120a0d5ce882214150a4dbf06a785f14ccfe0adb0fdd879ec2b0ea550dce8e1e042b9a0c4528179c51353a31de50bf28b00411ce0adb066da07450f0215cd1d8d9baeb03a30a851d8d98d7c1a9dded193be9bc94763617a105ad8336c2eb60adb053d87a1c3f76bb010be2a1544102a0aa53b1776b47f6a20d370f7782abd19a215cd49689c514141a502ec968c9fec3bd617eb040d823cc3de61df306058262c2be6636f1a949513b19a3a8d113fd877ac2fd6081b047987bcc3be6098b0af98d4a4c6de1e851e389edcb51a3f4410b3287a14ccfe0adb0fdd877ec100e158726df83024141217c5057482054194a0aa50f2c8263c2f1209d910f08d4c43f1215e1044485a4419a1fb518f4e8200d06a20c5d059185c8c176e8b51aff882c4c3d36159b1dee823cc3de61ea120fd60d473aa2d4410ae69df3ce2899d518504b6544e05e667f056d87eec3cf615875d8085f154aa385512ee5820530aa30a090be2960acbaf1d951f4a88a3db32a3162d3ad27a5462b9a6386d4a8f99443dfa63e50ef59945c1035d1518be28fe9c102a768b1d8d70546804a24e123a77f94615d20b1104ec779463e4e48b2cf28c216457d26032d728c28350421ce518686a7c431ca31fff1d9882034171e0a45792879946bcd624e127a7877ac2fd608f30f798302cbf15ea518fdd8561c11ce71e730597c947c4a215cd2f35893848035e251ce2887f94a6ca08e7056d8336c76365fc6ce28e314417ca71e72d5287eeb18a31db90fffa114417de1dcd1b8e8c034713a5cf4c228dc8bc8409f8518ee682fbb70a31fff6248a41442d3de8518600828243da209d10bc882e4462d1d0518ffa91aeb20a31d855bc8bfe4417ca9d90c028c76e48165ff91cfc887d54f1e2627acfc8c7d54f1e20d713b3d93ecc81ee0b5adbc8c7ffc17dec1916ec882f943ffe4ac30edc82e3da7220b5b04ed85d6c2bb60c470f9393ecd9421d3918fff9880c15b61fbb2f3282d3dfb2316c505e6904abbb23cd914ec8dc69415b61fbb38f37364695861ff10404a46442eb60cfb0623ae6443e4e15db04eda26437323099d27d987cd42e6a08590eca9becb13230c0104b8859c489821f80c8c8c349d94424fb33713706463ffe1efd13fd877ac2fd61feb2561823cc3de609f30f1585cac3d36165b04c58216c2c56a29105a7aca44f9460adb0fdd9c79c3fe208090458a384365230be50ff882025c5230971623068a463ffedc910edc82e3d7923352935b377246f9460adb0fdd9c79c3f460bcd0f8985b142dc6317b04bc828c41011c491e84894d94148a5d7b5f888220cd7a61593392c8349c2eb60c473fe3742462ece08e70bad82b6c188e0cdb0b939f74b7e2316673f3d8359b3e23b211050482e243c8a1e2f0b9782a24135295110f0985dcc2c8a5d7b3fb2985ec15b61ff104048589c2d3a0a6d0600a4844e8260c4705238791c128e175b046d87b6c2bb60d27065d8359c13f66bd30ac99249c19825014ca88c32bc2ce687a113fd87bf43bd617eb0ff583114958608f30f79827cc10121ff10f1585cac2cb6098b042d858ad1c221db905478d4a59c220a8554d073846d6cea9a0c708c3004133a6e27651087cd42e6a175b0aca8788419f63fc7042c8316415fa41b2d508c788cd49dca118f9a82e54fff9f2118b39b21836423e21105f29b48b242308830657788478422791d2f11708462fca6d22c108c26743b261fff05418560c3b060b83066982b4c2cae09b70607858bc10de099f04ae87d743ca60d53044f87ae41352bfe0d408c28b44ff61deb040d823cc3be61f0b0af98f1c415e2093132f97ff8680b2081adff0e0584188a4efb44f0bdf842ee67b3350f07df863b3e0a850fa789a0415b61fbb05bd85d1dcbc21ff10b5d87aec2b76175b046d87b6c16b60887056382f1c10ce0b070bd38791c3e1a0b634af09453c97ee7fc72f1d833942bf2161304cc87c132bc31ee528a77978618020a090b38825c42f12762f06b68202418ea16bb04888ed8313c3a56150f08767df5c2167321aaa5d8343c30c010bb99453cdc420adb04dd87fc41012734320e08236c177608c70bad92d0c1a8e1f8105ca85d0410e9fae186008767c2ce697610b5d87aec1376175b046d82b6c17760c07044387d1c158e0bc7043382c1c168e17a70f8682d8ddec2b8e10fc083004a29e0cd5067287bd4ca4a0a210b0987c1371c30c01050482e54126a08750ba0824443e82178905649453c3eaa0ce50f7285f94faa622270afc896943e9def6186008282496861f8105ca821d412229160cbb0c30043fe208093cc1828c43fde7d533119890ec13360af3049585aac3ed683610fc092d0c14e208c7046d9cd0b06c30c0105ca82ac42e821f310fa7821d43f460d4705a385d6c11b60bbb0513963eb4ac30a0905ad87d6c19b6175b046d82b6c2d760d47046387eec3fe2080960b0a45862f120a290414827d382c37d4305046058618021efd42308767cffca1deb0ff5823cc13e60c450f15858ad68c2bc610b9a9ff1c16b6175b0b5d833ec184e1ff104049c90c3c420a310bf28316412d21df90b388c5ecec5e30430fa76f186148e1e47046d87b6c2b761ff10404859c4e685b461854287d3c4d020adb0fdd973db88c316713b17611862ee61645370a9cd5550c2533d39466a186e29e1646e430c28243b26dfa10ad6876b4196e0bf70ed79687500c31f1d0ff285c737f43ea21061377e87ef420c150f1b82bdc3d9ebdc163d07de870f421da90f6b85ddc19eea7a1b167b1e87db825e22c3d0eae843c8a0b17041b87ddc2d9ed6a0d5d0c3004133ae3a1048a83454126e09cf46e078e875d4208850542af68416c2ada0ded0c30041412)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xed48c5a4f8d2411ca16e57ca4ba9432693494f280d78d279a929d490adc82034c9f617fd3a9995feb3a931ead76a4d8054ab8dad498f7ea49239a931fff0f8f8327c10ae0ab70adc82035329253650473be52615b60cdb1d8d9f31b3293b6490fffbf924da4e172d05f7a59243dfa2399364b877ac10361665328b7f9261642a64911cc877ac2fd608f30f798302c13167aaedb24c7ffc2b9ac648cb24e3944713a27e8d324d5fad1ca1c649c228be1430c931fff0ed48285c3dae1777067b877dc2fee0c0f048785c3c2ee6b448c924c32943d5a9c4929d98264c76361de32e0299de3389316670bad82d6c7636630ac624c300460666778da24c26a4148a1ead7224c2834bce5a449840087a743ffe1e130b398200d47121da905d485ea43f520869040b8285c15ae1ed705bb85ddc19ee1df70bfb8203c181e1e0f048785e7413521f710adc820344efaf501044287e94150a097779c4b7b4419ca09735c80b340476364228f9c4c76e42cee3e3b0f61887f478f9a3898f4eb3624164617230fc98355c176e15b90406a2d439b1327c90fb8a6625f312e5890bcba1623cb131fff64c48215d0b1315b973447e6263ffe1fcf64c4820bb33131fff045b82add9313f00904d4828243b26c2890f2287d14198a1717044b87f5c186e08f704e7b5a242b9a0d2d0be7856e4101af408eb44e9a241572e6898416b80034d1315b904068ecc4a2ce0a8f044282a143e861e4f0f0c82ce4140e1607046d82b6c3eb63b1b134070a263d720c010504bc2253e1215d10418830c42fce08370edb821dc101aa8896c4487f343e6e0a0d0b76831145051d889f6c082834110a7732d444c57341a5af4090f9b7c2262ec21fe70f8b8255c3eae080d6f84857341a5af40905cb77c26141a67cecf84f4825c402f7090b1b85b3df411f709c68485f5c3eee162f0406a1c249fe2673ac384c57341a5a0bcf1b8e8c034441a0885054287d0c2c9ecd095184876e4d20a0c8ed184d99fc15b61dfb0b039a414191e0ca50f0cb45446661cd098bf2b68231a1308010604be8243ba20bd10fe885b5c136e080d381799cec1a5a173705c2b18256c120a8505eba4425b412dad0c884c7a743b7215d711729daec69720b1b0b8d823cc15e60ceb0fb59db646ee220bcdb04d7c64ca6665a524198d37c5d3dc6098b42876848789fa098406820b451edda09bd92999fb34131e9d0ad18790c3fa60b130b2d82b8c5c61d20984ce8764c13ba15dd065185a8c16ae17b7059782035481215cd06968307de8133a651b8e8c034547a273d04916902750120c4514b08313c76361f5b046d8321cefa5a809862293ddb90131de50bf29fe3be0130d3704cb85bbc166e1ef70b57827bc3b9e15970ae7826a43ca215b954e8bb7443eca0ae504f2828358fe215cd281795aeb8fe3dbc1339d859943b4a1fa50b4282a14115a0d2d7dc08e4e41a9e1db905dc91b3d43e250ed3b5d82c85ebe2ddf186138589c2eb60adb05ad826eddce1f5f18504b87c42ece1f67047382b9c2eb608db056d8576c2d760a7b041d8321c19b61727063db69c5d4e2b9710bc4787c63d863ce8d0f8c5fd51de20b212cbc82b6c3f761e7b05bd8589c11ce8830c778c300556620adb066d830ec137616fb0b8382a1c108e17270fd38299ddce2db710476877b4183a15ed4a78857c412e21f810f74966cc3f3215f9211d87b4d61e21767057385d6c2bb60a7b063dba9c329e30a0904ce822c42de2762f0bc482c6417761f050bad8584c14760d470f2eb9dc361e30c010af8856c412e21f81042087b0c10020c530bcd8216c11e61ef3060585bcc15020c91233487f85cae1e771855885bc4ec5e17110fca9bf4c54d1db7185048764c193a0d6d04b6ae5c42f1217bb063d8236c2bb61de7057385b4c1666a571062985e6c18b608f304f98592c3d961e9b05659917d3161e571d13887d434ae315a310748796c3e8646dedcb8c26742ce23393058c821443e0a2a6904948238c17ba0d7b0bee8236c3ece3f090ad1883a4162632630f2d7b9c614120c27051385d6c11b60bbb04bd859edd4e2da710bc4859c41252085119c9769c618020d6d59387a9c618020a090ef6830742f12b271845883324122228630af8689c610020c010604828243d3a099d0ec9a22c42f361f9b042d8316c14b608f3057987bcc13e61df305f982e2c2c961ecb0f4d8596c189617eb05658762dbc6220e96e58823b43bda0c1d0af685e242da60bbb0bdd85d6c11b616e7049d889a417ba1fbd0b8c8597414860ba30b6c82b6416261ec304b485904167a1fd9047187e641742165f0f8282df4138217c10ee085bc41abe16510fc0919a42bf20c5f051987b7c11be0bdf0bff828fc17fe093f0eff85cfc2bfe0abf0f7f856fc15fe1f7f05bf879fc18fe0bbf04df832fc167e1e3f5558829fc12fe177f067f85bfc13fe1f5f06248297c2fbe083f0b1f8277c1a7e0adf0f9f8217c2d7e08c10edf821fc12bdaab1860087efc2f7e1dbf04af85afc11821f3f042f834fc15be163f0fef8277bb9630a090ec9832742f5a096d0b69a12c42f120ac90b389b1642be20a310f24612c62f7608db0ef38308d31637b7f0fa182e8cd5be1fb2c458c7a743b26eb31064e85eb412da16d305998314c3c8615a31bd48596c12b60d5b047987bcc13e61deb04758772c4ac23b010bee82cf412d20b630ec6828c42bf1eb31cde88764b56631fbb0f3d82dec2c4e08e704f3a20c416a217516e98af4c43da62fe0de98ebf443b25dd31850485e6c3f36085b052d823cc15e61ef30ef982fcc17161ecb0bb585bac18960aeb0af585bcc3b16b63105ad85d6c2d76de310bc482b242ce21ded362c857c4193a0a312467778c63f120d6d04589b164193a15f1047696bd36c6308010600828243b261fff6e1885e243f120d6d04588332412220c9d0fc0857b4138216d3054087b4c148216410f20831b42db224cb0ec6770c610020c010ec987ffc159216710ef6824a4193a085104b687e042da60841059982e8415da17c10ee08233411c6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xadb04068336ce315bd19bc7982034f6660adb3101857bb9a33099d0ec9b586415ba16dd0ec182e0df2322ab910a2bc863f2330a450f28b84657c321efd11ccaa8442dde5a4d3852826a416c2b618f08cc77d4101a16ef408cd453cef4a8210df0cda93c1352c1510b778220cb49a0b613f0dad866e1aec9a8eb0cc26743b26a21904ee8228c194609a90b2296ccc2cce175b05ad8ec6c141a7f76f90cc5a6524320a98e90cc28353bd1921984009cb3c3d39a219c10cb0866101ac150c10cc291413520a0d4ef485abc16c27776d60cc3004133a1fff0634829a42c2e09d7047b82fdc3fee160f0587a6064148ab018cc0cc7c3dd5921ef70b569a22c188a9018d80cc7ab4141a9019e7f4821cc2fca1773160087c3c2eceeac90bad87bdc19f69be8e7f4eafa43e1e1673756487bdd0fd2aba10f7ea4fa4f1e587e985f29584c15b616fb4df4eae843dfa0b98d5f4c784c2b72c3e90f7b8220cf49e93e9856d85bec16c21f98e1f4c20344cb21e770edc826a57cd19de98600828259dd21761057085b843dc209e10ff38285c3e2e16970f2b826a593d1b9e98bad87b6c1a4e1efb0f23ae64393d3c1e90acb9abd482060adb0b93943cdf1d24c40e0f4c20344cb209177e74bfda43ece08db05039f1cb9dd3cae92975929ccb6f6e6e94bb48bf03cdd321056d7482b6c2c4e08e712bc8fc43b5d309bb047d85c9cf9d5aae9bdd2b33a395d335212b09831ec15b615db0b938259c15ce292117e094613f9d30c45287982b6c2c4e08e704d48e76b99d31db932a3633a618020a090418830c49e6594e99d8d99c1bc9d30c010504820c4186217f0fc74c26743b26a0e9487482f7414c61d950b5e85b4c10eacdc10bb3643a63b2609b36bb4683a6133a08d50fbe87bd3fed31d93357a8e76c73f60a270b698236c2c660a3305a3831d3aed31eb304fa65da61a4e17270bad82b6c184e1fbb34d56eda62d7615bb0bad87b6c16b60d270f7d93eccb975b3698fff833bd1ca2e3698fff833bdd592169ec1b4c5914c949fd698f4ea9aa43c269969062e829741aaeaca90aea820351692420542289951c15b674b1047399cec3dfae1a8ccb4e1925fcd20c15064b82bdc159e1eb95a2082abc550a7ba50fb8b4ea4e28dfe698f5caf9a61802099d6754aeea4122a0d15058a87774152e16370637b69a43bea510b056d8591c101a762aed34ea1a4ce76b269061685abc2c1a4db528856c9a758d216af6e3485834a2160adb0b239f86c16427172ee34ddddc1a1a096135266b1a64cb20a0d0f479acd4b3a64e53357a8309c144e175b046d857ec2ece0b475164859656951a8698f7e82834a2160adb0b23878d42d5e23990ef585fac103608f30f79877cc1816098b0af98282449c23529056885b443e224e53357a857842dea359115906eea61802099d7224831a414d20c170b6b8283c141a93a8e9d4c5f65845193a9a88582b6c2df6cda976d487bdcc4e61efd061699cebdb53088331396b6a63fea95c8e6d4fd6a416c23898fad4c7bdc101a26590f3bb08a4164262730f7ea66a418e60d656964666a6c21ae650f4d4c2894168615d8e4d4c5e9418ca3805060883343a3530943060890abbc3533b1b05ad8276c2eb615db0b33b7943bd531f1504e1832d4fd4a3f08e754c7ddc2d9e48cb37989ca44dc468c49040469aa77e52c0a9655482b3c2d9e08af75648573c7392690ae554fb2a416de170f046b831dc2ede159f05cf856e48b4a15ef040689965395398c905277b2a62ce6cca8d654d16943dddcca9ec54bc8a4c029f4a98f42aa04369530a090f0c83294be665273052890fcb095308010440bab241a6dd8a98aea83004133a45a5048a834541a1adfa1288587bf415b616470f1a702a615ee1f0f75649e8eb7e53af29057b87c3dd5929028d794e3ca419eee9c8c794e48a5e45215b9659482dbc11ae0c770acf82e7c115e15ef040689964149e1f71621472ca62ce6ba29045487a158c52eac905778265c1a6e1eef0ae7a94a4131e8d29305187bf4a3f678b2c694c77d4f1e60adb729487bf4f165e529b6dd99ceb4a53b6290efa9e3cceeb20adb0b7d9674c3c4e1edb78949d6ecce75f1298f7e89fec18b21deb0bf587fac90b208f30f79827cc1a9e1e2b0b958596c1316085b0b159ad9b6c5357a32f9e95cf4dc06ffe113fd718a62cde2a854ca882abb74539a2936d282abb3453eac9057787bbd93120c037b647c8a6182a16af756485dbb245315d55114788a6ae7a6d2ed114ddddcd1adc2298f4eb10a43f3a085d0507831bc3d3e94290acf9c515d5921efd4f6482bbb28531e135364b8d2415ddc42984ce8764da05209dd0aee8228c19460aa30b5182d5c2f6e090f5d64740a6c736e028c814da22c8f35e029860082675f3920c15048a83454162a0a970b1b833dc3d020b5d0adcb57242d5eeac9040685dbc141a6af53dbc9442cb6f659d3359a82b6c184e0a2704dd823ec2df6175b046d820242bf6176705a3ad325459216595ae4b99443dfa15935964831636b935da72012757262baa7776cae4f414455721deb0bf5a87241035f9c9eb649c5143dfab1c974e4c20041902170f75649a35c2dedb1c9f0e49b6953d920aaef0e4da35d5d91a1c9847987bcc3be60c0b04c5857ccc9759ec9bc5982b6c96edaec9864cbeb242bdef6c98b3998dbb6d93098b1a9475b27cd920a0d20b579b275a927618d364c5834c949c6c98b7ba1b27d5928648fd64fab25d191bac98f37835742ca67f8ef564c57554891aac98ec59c86c3be60a5b13f46cb2619f21de8e964c9fa4804a44f523a768b263b26dcc90be185b4c12da5cceee64c28243dea0af505289cf642f120b110fda6d3261aca35290b458262c11e61ef3058d85fac4732509b049166326188ae8c98fffa2d2418ee08d705cf8567dc192169ec864cafa418b1e0c98adc820341352cb4976a4834b4143eb7491a94a4d24164224e11e5c8f1bb6e93168b04c58762c11e61ef30ef9856ac163616f30bf58296c5069eb49acbc9e2cb56934a392ae372d262b9a) (ReplayFast.packedGroup 6 0xc170b8b82a5c2f2e08570b2b82d5c132e08d7327d85dcc155a1df541b4725e613525c74c4bcc7ffddcf215d10b6b87f5c2c6e08b7055b826dc2f6e0d37063b82ab5a331ee7984ce8764c3ffeac19603cac9e413ba08a3065185d4c3ea60877054f85e7c11060a450bb982ab42d26a33975108599b64f3099d0ec987ffd98f216dd066982b4c3b6e089f0ecf85dcc155a0a0d408c731e63ffec879723c85ebc2ede0aad51cc791e708f284b90657b61e308f31fff0b0fa92e42e3dd8798fffa12e42d3ea879b172ada6390f30c01050487ffc2f0209890b5b829dd40f30aad5c5c701e63ffe0cef0b5785bbc11de0b3704f7a6ee35f730c010504826043b12b7b984abacae3af7308e742ac8339bcf73ebb90b5785bbc11de1ef704cb856e53773deb9432c7aee7d59215b90406993ec7662ac197edc8273c3b5e0a6f6f5c826a4ce75fdb98ec9a36e419a60ad30ecf87ab5b13299a8c6dcc28243b26a9b94cdc856b43b5a0bad0b8f85dcc148a0a0d0f569ed3b33730a0d6f5cbfae353730a0905c4832bc151e17730522b7ae41352a1b98edc930bc49224204ff5cd9cec2bca8998ef5cc57351d7215cf756487ab4115d8eb98f5cb6ae41a6e16af05778265c3ee286b8e35cc27a43f3186b98f56b9a642ce6c988ed5cfab244f9255333a99bcae43d5ae698f95cc7ab5e451b2b98600828243ffe15810ec08562418ae17570faba32e59972eac90f568335b997316ad0acb632e62b72d4b95c5c8565ba973eac9066b828357471a4b98556b8563897316ad70ac612e62baa09ad5c5cc2d854671d8b9f0aca8ce413dde8b98fff8227c153e161f6b1c833bb61731fff0617824bc3e5eced8d05cc5f9417721db9708c87e3dde72496d26fe7bce612860c1104e1b6965fdb21d9f0441b4ce4f51e08f30b45821ac196af33923abbb2643f4a70d706688ea64a52df339a1399c35cab11d33984328d4a514b2d258d19cc26743b261fff6b1c8348c11460ca3055185a8c11a60b570fab85edc10ee090f0597879bc3d3e0d5d0b2982a7c2b72be990b06826a5e2720a453fbb7c4e62f3ec8090ec29fe3d50c20ae528a791c3cf6666f0f056d8307ce8261707054387bf42b326e0f3c7d758e63ffe0c0d6d1c879143e2e0837611c820bb74730a4578cc768e63ffef2390bab87edc2e5ec239064f7c8e63ffefc390f2b856dc3c5e1f1f611cd7394d59eaed8fe1cc7ffdafb208730b3982595a8721717044b830dd9db20c2eea1ce3f65ffb2c039421ca20e42e1d8439c81cba0e590720b6f0522abf63d0731761681c8235b9073f039441cc29153bd1f039866b831dd6d31d0398bc2bf5a3207315e578cc8335dc331c039853b826a5cbb1ffd985f2827951ab29de9066b9dbcb5fb31e374ef482dbb1fb31fff062b85add46b1d7d9fd6c87ae414121fff4dec8562418ae0c4504d4bd76337b31fff5b6ca7764156e16b70bfb830bc175eddd9624887ffc2d3e90510542ba564169dddd98442a2d633bb3bed90ec2b93a42d76b9e90add7d766c20616fb0b2385c9d7321e5d9852282674feca2585056d8589c11ce3f11054e8220c7ed217350f9a884142cce0859062c85d6c15fa0bbd29e97fb675b52d158df6cf3b65233248d70ef2b0a635db30cdb6a6c73b663fae17770f67b85636db31fff0bf385c5c10ae91992e7283115fad1fad9855c82f942fca09e5556c7ab6648763528d56cc7ffc2f720bb90edca0b65d9b215d10ff387f5d85320ab6c16cc7ffc2ec217e70b8b9fa2c10adecd98fffb9364142e1ed70bbbb0a642fedd4d98b2385c9decb1e4d98fffb63642d2e1e370f679fa2c175dd8d9850487ffd1eb216890f4485adc3bae90d93dda829db21b31e137bd089fec2fd61ef304c58d4a5e952782f26fe826ec15b6d8c0c7acc2824133a1fff53ac85624939e0c56d3acc7ffdc2b28b590617b4d6495860a85040487fc5c5220b4ec5acc7ffdc2b20c2f5c2874d663ffec35970aca8d678922169ee1acc300414121fff057085b843dc209e1062bb27a419ad8d59850487ffc3d1216b73c178991414eda5598fdd821ed0ab30adb0f6d85c9c44764fb3242c7a5661412af015db482b6c3f7671e71b7474567c452f398c8ace43241a4de159c32c823bd8cb2160d4f4c8309c2c4e175b056d82d6c1a4e16477b2cd3ecdf1321f3504f295fcc2f2a5138e32cc343563318659c12c8773c16c2ce50ed2cc77ac2fd608f30f79adb2493ad8a598b45823cc3d965296e92ceab24ed8a6a1b3b5d8d4a578b18259df4c8283528b1bc59840085c6c19360af30ef98272c121616d90668859044fcd9459fc2ca2e643d0a08a95408ab703f0b309a928819c8e484060adb04dd85bec2e4e8b991d8d8784d93120c450f7e89fed00a21deb0bf587fac131e08f30f79827cc3c56172b0b2d8262c10b6162b1a94b2e65373217e51600942cde2519b99b5b38cf6cbcca0d4ee5ccc2a14a3558b998622a2663e73309430608b46a4f64e618f2ac768e6614121fff04e7876bc2f5e16af04d482d84188a160d38b98311c2c8e1e470bad82b6c3db60bbb0bb38589c7e2215bb160082a74dc465cd9040462667c532f1998bb9a77a36333bfa14f4c746661a1aa7a0c8ccc5795c3330be52485a3a6383330cdb0b9393eccb165be998b39b6263bd331db90ec767a6614121d930ad6876b500c18e998ff29584bed332e81067d6da662f3e176f0ecfb8a63cd3315ef04d4a2a644fd2085b0f7985bcc2fd62399040689384afd58a998406834b4143eb7491a94aa543c53309a92881a3263853354653c7982b6c2c8e172727d9969cbd9331e9d2b52830f44ac18c998af7b1264101a2659052782834188aab48e24cc2ae42d729ca8fc4cc3005ae32099cec4cc21cc2f4a0c650f32835944fd238050bcd8216c14b608f30f79877cc169616f30bf58762d9a321d9f0bcf85dbda63287190ad4a9c63ae3316fb0b2385c9cb8e5a7198bdc831154d518719b527826a566320c455354876e41772c2191438937f4149db3198f7e9ff93a6331df55e8c82f94ac26))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x94a5b3cf82003c94b1fff5f92be295ee4a089efc52c7ffd964aa3390ae685ab4135a0b2d042b82adc105e0c2f0b4f82fbc2ce609595ae2a8a156e49bf258ec987ffc2ea60b570bdb82cbd658a0a9efb92c5ab55ca1b7258fffa9565af72cb25519c85ab4185eaf015db482b6c2e761dfb0b03acc93964b1797045b87f3dbdf1b3258fffa8ce42b9a16ad04d68215c156e082f0b4f859cc12b2165945e2859952f8a84250f7e89fed924a1deb040d823cc3be60c0b0af987ffc181aee25411282e3b924b0c01050482c642e3241b3062c833ec15f6175b046d82d6c160e59b312d487e03dc4b0859067d82bec2eb608db05ad87f6c17b6e6258511b18934c4b15e10b6c7189610020c01791287e0413820cd504b882a041a420be11dbe7c8961002084105ca82ac41502210906489cddb044b099d0ec987864194a5f3339b7949cc18a20b390b69833d4178608330619b8de5050a0bdcc212c3004133a8ac50f0c83294be660b3977e28216419f609fb0bad8576c16b60d2704a38303418a20bc3067a953641a69efc5868193ecc1a4e175b067d8766418a241b2cbe2eef142c6a4fb30f938576c13b6e850dde2cb225d0a26b2505ad85d6c19f67a2ec5e2ff7143dfa27fb0bf587bcc1316352905119bc5b078b352952627f7163ca28ac560cc82b6c3bf616070b2c87864194ab1c4dae2c7ffc169e0a850fd185b156d8a0b8f60cc82b6c3bf61607047385965a38a623327f39ee83638b1f43059c747163b2627fb0ef585fac11e61ef30f4d8216c3e260ce3062987864194a1ed3293985b4b6d8b9f8513fd877ac2fd61feb047987bcc13e61e2b0b958596c1316085b0b15af243158b1fff6c6282e3b658b16ad6262a5315467215af5c6270b1614463f09041196db43fa645b30bd6828e4193a08ed20e67d3162c4e08e710748fc23298b0a090ec4af913498b0a233b6b713163d2e093706b7a3de3718b0b1f6f7c763161002de450ed285e943e4aa0c506408303c121e86c95b7c85bdb418b08010f4e87ffd068a0c15050a858542d2e1e37057b87b3c2b5e0baf0437b0d1416dea34505578aa15368a0b2104d4b03e3368b1fd50ad582eac11e61ef30b1c830e43c7217cb0b0588083468b15d5503c70d163c26f340c1a2c26743ffeafb9560c8ecc56a8a0add0b6ea35163b6ee245044f6d5163ffed14563bcb111416c21fff66bcb7be5ac7215cd0b5682cb417de62330f4d823cc2f36403ee8a2c26743b261fff04ee87d4c153efa457dbc6f9162d5aa338ef22c26743b261fff0fb8ae91413ba15dd0ba987d4c121e1e6f054fbede47662fa458b56ae2e3748b099d0fffa09142dba1edd04ab876dc181e086f044f8ecc5c48b16ef5122c5ab416c2ae50c122e6be42baab6f94dbcab11415eeac18d622c7ffdc88a0c150f1b87b3c2b5ebaf905d7791163ffe84456222c24dd9ef184458fff82d85bdf2d6390ae685ab42d6e0c2f04d6832b4165a169f05f7859cdc50a0ab54fc282d3c108a0c9977c267e16150afd90f7c2c29e5450aeb8505f09517c158608010f4eabbe43b8ad9f90b2e877ac11e61ecb2d92ac7e3d70b1d930fa187b0c181ac1852a2fb32142fba0ba350c2bdc1419ca17e56bdcabc0415b60d3b0663a1c143da616d30559b661416320cd504b887c153ca20c87321393ecbb30bf1850ec985acc156615f561fc85943e30b099d051a823548366915905ee68616190a7dcae0c2c2ee42f8a0ae9139d897f5af720adb0efd8201c198e1e590aec93b3c18020a090ec983035d352fe510eda834442da617890ff6827d415ea0851051a87e05ed320c58f142c5995d5b1a28585f2a9564e3cd82858f81827a43b2a0d350bde8291c11b608a6e642c20044ac23f091be482fac2fd6081b0ad18771411e60af30f79877cc1a16164b0f6582aac2ed61e9b06258262c2be645b304ca82c4d34120a81051c821b42e623721153d87ec42c9a1fc8fb82c7a742b3a17dd05d187b0c3e86fb054382cbe252009fb05840087b4c3b8ad605047982fcc3d960c1b0f4d8596c16261fd3047185eb410dac90504e082c6419aa0a8105d08b38419e6b1f90b4882bcc2bc20d4b0fe5858644e020d590b9e85c5566f2175b069393eccc065c90586008282533f2c3f9056d9d8bc3f761e7b0bc487f14199215e1048885b643f02096905ad85d6c1a0e0ba7311d7581610020c010504826743b261f730b458212c2f360a8104e08324533f20adb0fdd879ec11ce0be70b6985a95300a0b1304cd82bcc3cb61fd30bd6821b46e420ac90fd885e24ec5e1fc90fe28332411da09110fd987e0418264df8cc02c282411c6754161fc823b42f121f891bbd8dc83200b0801050487ffc1a16176b0b7587a6c16261ec304718314c3f36085b052d82bcc3de61df3062585bcc3b160a8104e08324533f20adb0fddb0fe42f121f891b90831b42e621fb10fe4859343d19c3f9860082674154a16716afc87e04156215f10b5d85d6c110e0d275cfc757e6133a1f5b04ed8236c2bb60c870f93ae7e6cfa61f04ecfcc2f85c3f199f986008336c2e4e1f8127d987ba53ef1b1f9860587b2ce2d61f50f0fcc7a5411d226a91b04607e618020cdb1300bdde3bdf31fff065bb12e42c3daef99f8482e8c11d21e9510d46dbe63ffe1da9050b87b5c2eee0cf70efb85fdd75f3160d0b56bcde335f30801657c832058d91caf98400830243d3a1fff4dbcb1de4182a0a150b0a878543c6e0af70f6782ebc155e2a8504d4b03e416421fd50ad5876ac175608f3057987bcc3d86168b0bcd87dac2c161f1b06298d4a4402216d11d108274c17a6a7790444703e7bef228710f5685914ca8ddf798f099811b3ef3099d0b7d85c9c6a71cf798bd7a3de62d5aa398fbbcc26742df6172727d9b1ae417b9a7798424856338ef3ac191d98b01e3f6f31e6f1d98827bbb6f30a45322766de618020a0904c08762516f31697595c7cde6c59ea338d9bcc7f0c1a8e09a713ca78de618020d270f9385d6c2bb60c4704ed98e841a69ed7984d487ab4ee65cd798fffa25e42fce) (ReplayFast.packedGroup 6 0xa5d50f698fc234bab1d937a6abeb55a3aa16d30bb387d9d0aaa175b046da11543bb6083b73127475618120a0905998304c18a6f7790f2187f4c15b617ad043687eec3cf60889056485a442f1208b10664857843ea294a51d807eb5618120a090ec982c643c0a3393056d87eec3cf608e70b6982ccc18a61e430fe985eb410da0889056485a44ec5e178906648288ce6edf4d58600826743b26895563aa82c642e329f550fc0a07e416b60adb0bad85d1c11ce0be7062382e9c2da60b63059985af43b2a0c53069a8790d372a1fd2cfaac200410820a81064887d0c144627857912907343bb608ed2a8c71d5618020c090504826743b2685550b6982ccc18a61e430fe985eb410dad45504448797413d216bd0eca82b25eef21f99056d833ec3f7617470bad85e2414ea0b5b04438244450c61f04c2aac26742ece08e70bad82b6c174ef7790f2e82d8b12ab0c010ec9a11556caa16d30bb387d9c2eb608db0b5d833ec1a0e0c877b2a87e643e0a1ee914317d9563d3259b2db2ac30041812099d05998314c3c861fd30bd6821b411120ac96a2a8797413d2fc55058c87e04ec5e0a230afcbc8943e0e1edb0bed7f15614121f997bbc82bec15b608db0fdd82c1c2f1208b10afc75157920a0cd5058c825c5af2a1f04c22ac302414121d9305ad8336c2eb60adb053d8341c3f7608e70b6982ccc18a61e430fe985eb410da0889056485e24116215f90664825a54c49f7958fff826b42d3dd79584ce8321c2d0e08db0f6d82c9c154e0bdd0ee185bf3372b17ad0bda835d416ea1fb2c5caf61e42ce692a4d9cac7ae416c2f8a4c9cac7ffc2baaeac971b482915db2a8b4905c785ae50129ed95855ca02535b2bab15718aad6543e5ea314dacac7ab42d5a85950577827bc3d72bee4c2cafab242f3ec499428a766563ffe0a8304378267c113e15b979b287ab42d5a1d9f040185bbb432b099d0ec987ffd962a9c95056e85b743dba0a830ec182e0c19a60ad304ab876dc10de099f044f87dc413521e510adcbcd957d3292950622adf942dde0b61505cb9293252b8315060185bbcb49eae51543c913642ee67b32ce4aeb25417eec314d64afd255992b0af70687af453e92b0c01050487ffd312a17810f44878dc2d6e0877468aae2e4166d98958fffbbc54153e0c57061782ebc2f5e15b90fffa0255d1720b610677602562baaeac904069861c3b7298c8f78ae2de5562a099d0ec9a8c5413ba0d2304518328c11a61e9f0adca6c55d592cda5781c66c5613de0b616c5c6ac563cdea314e58ac7ffc2ec217e7060b8215c2caee31585aba8c562b728514e18ac56e5ba29831584dc8280de6c9bd158507ab063ba2b1fff0fcb832dc2c3e0b1f428a63457d5920a7704d487ab519d209bb056d828348205851585048764d6c2a15ad0ed685e5c116e1df70ad7876bc3c3e0d1f79b2ad295d592171f0bb982914101a09a90f56822742c4e0adb21028e965bd31b6158400b185419021777067bac5938c2b1e9d4e0a831741aae0bb70b97825bdb82a1eef756482e7c2ee609a90f5685915fad2080d0506876e494e694e8ee0ac5755f4899c158400a60543e021717054b8295de6cae4157d228265bc82beac90bfe8235c148a75330406826a4aff5981593e4bbf943fae1ecf04e7826a5c02a1dcf0b56ac2e3c02beac90657831142ee61ead04068996543720a8ef7f2f07942baa83e575f2bcd956fcb23990ef585fac103608f30f79877cc1816098b0af982034880debe5860aafd941352080305b7831142ee61ead7eb49df3c550acce8c1f2c2004110216374254bcd9418ee23990bfe85dcc3bd60beb0bf5823cc15e61ef30522859ac2ed616eb0575857ac18d6553304d4bc665fad21df52517876e42baedea92a03707977dca16377d22834db7dcbaaa5407287bf5a54a0aaf432c87dc43d5a09a90af79ab942ce60bfd0601831143bd60beb0bf58206c11e60af30f79877cc1816164b0f658596c1896098b0af98d4a5f1ca17e5160085d9c11ce0ce70bad82b6c3db60cfb066d85c9cb2f2eb4940e8bc4a4131df8e5ec728283531c9d8e59c9c98dbb31cba4c50fd282a141a260d4f31b787d9415caf4c5056d965e5bbe2c2c4c072fcd95a54a0aaedfb2c2abdb6ca0b6f0b39b0695034a0a85044287694129e09a9668487944101a83510edca09142d1ddb658bb987ab4101a09a90b22aaba5fad1f3658600828243ffeafb90f28ae59410620c310f44826242d6e1db7043ba5594166eeac90506829dc2c8aed78cab2c57541a1a16ad7cb285dcd92f1f965f908829db72cb1fff48b285ddc19ee1df70bfb8303c121eb165c364aebe42ded916584ce8764c3ffea665056e85b7419a60ad30b2b826dc113ee66573dc85bbc2b9a080d5f4ca66a3cccb15d55122699963ffea865054f8215c156e0c2f0bd78587d158aac655932857557171b2658fff833bd66d217a50632879941aca27e91c028216c3de616f3610c6b1962b9aa465603cb8da566d2080d13f48dc5d4c91a4658aea826b43ffe169f60d28221416c21db97c526a19614121d935bd2856b43b5a0bad0bcb822dc3b5e0b1f4fd285735cf7215d55a5267e97c2b2eac90b8f85dcc141a16453da76de961812d3a5058487f5c2c6e17b765d2831dc2ce6eac9425485ab41a1ae3a0e5d2c784c2ee655330506b20e3a74b099d0ec9ba6958b4aa1a50aeabab254b4a8da504518328c11a6cda58506b6de31b4be5a56c4c8273c101a265954dc79696101a99a8d2d2c32bd6d31c5a58b8b82a5c16ae64fb0406b4664132de9a58ae6bc69416ae16ad73dc7c697434a15d57564b9ee43d5a179ed0d2f4a9580f1c1a58b39bfa93034b1e857f52c784d868a099d0fffbab25554af6a5056ea3513ed4b1fff7352833bc11deb2a4f352c7ffdf54a16b70b0fa4a93f54b0a097552826243ca2dcc0f552ed2952549aaa58fff85ebc14dec4c50b576ca963ee2f008e952c2d85658992a58fff82d854672b2c50622b92942f721db905c7b6314be2e17eb0f798262d0789b4a5858fb2c9411dd)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9e350ae885c243fce16d7055b826dc2f6ea314cf1ac7ffd146a1e45041b87ddc159e16cf0fe7820bc2c5e0d2f0597b70542b9eeac9045785dcc3d720a450f56b4863146ba195691a8305d9929d235860082825f86a09810ec485a5d6f71fc35850487ffd286a1e8904c4878dc2d6e1db7043b85ab51a2a0b36ca1ae90d4123ec314d21ac7ffdb06a17af0537835bd4629d8358fffb6655106a0d23518a8327b106b1fff56ca87c7c153e0857061782ebc3ffe0c9949ca833bc188ab395055c82f942fca1f650572876e5e6ca0b8f0f7ea2e542cca1e650fd2bde543c2627fb05fe82a141a261deb05f585fac10360b6105a7823cc15e61ef30ef9832b41816164b0f658596c1896098b042d857cc181a) (ReplayFast.packedGroup 0 0x3ffeb1350ed48285c3dae0b770bfb8303c121ea314d89ac30243ffe))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| neg 61 ||| neg 76 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 102 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| neg 61 ||| neg 76 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 102 ||| neg 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 23, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 54, 48] (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 4 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 3 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 61 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 1 (by decide)), (sz.holeEC 2 (by decide))⟩, ⟨(sz.holeEC 3 (by decide)), ⟨(sz.holeEC 6 (by decide)), (sz.holeEC 7 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 9 (by decide)), (sz.holeEC 10 (by decide))⟩, ⟨(sz.holeEC 11 (by decide)), ⟨(sz.holeEC 12 (by decide)), (sz.holeEC 15 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 18 (by decide)), (sz.scInitC)⟩, ⟨(sz.scStep1C 1 (by decide)), ⟨(sz.scIncC 1 1 (by decide)), (sz.scStep1C 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 2 1 (by decide)), ⟨(sz.scPropC 2 1 (by decide)), (sz.scIncC 2 2 (by decide))⟩⟩, ⟨(sz.scPropC 3 0 (by decide)), ⟨(sz.scIncC 3 1 (by decide)), (sz.scPropC 3 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.scIncC 3 2 (by decide)), (sz.scPropC 3 2 (by decide))⟩, ⟨(sz.scPropC 4 0 (by decide)), ⟨(sz.scPropC 4 1 (by decide)), (sz.scPropC 4 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 5 0 (by decide)), (sz.scPropC 5 1 (by decide))⟩, ⟨(sz.scPropC 5 2 (by decide)), ⟨(sz.scIncC 6 1 (by decide)), (sz.scIncC 6 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 6 2 (by decide)), (sz.scIncC 6 3 (by decide))⟩, ⟨(sz.scPropC 7 1 (by decide)), ⟨(sz.scPropC 7 2 (by decide)), (sz.scIncC 7 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 7 3 (by decide)), ⟨(sz.scPropC 8 1 (by decide)), (sz.scPropC 8 2 (by decide))⟩⟩, ⟨(sz.scPropC 8 3 (by decide)), ⟨(sz.scIncC 9 2 (by decide)), (sz.scPropC 9 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scIncC 9 3 (by decide)), (sz.scPropC 9 3 (by decide))⟩, ⟨(sz.scIncC 10 3 (by decide)), ⟨(sz.scPropC 10 3 (by decide)), (sz.scIncC 10 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 11 3 (by decide)), (sz.scIncC 11 4 (by decide))⟩, ⟨(sz.scPropC 11 4 (by decide)), ⟨(sz.scPropC 12 3 (by decide)), (sz.scPropC 12 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scCapC 12 (by decide)), (sz.scPropC 13 3 (by decide))⟩, ⟨(sz.scPropC 13 4 (by decide)), ⟨(sz.scPropC 14 3 (by decide)), (sz.scPropC 14 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 15 4 (by decide)), ⟨(sz.scPropC 15 4 (by decide)), (sz.scPropC 16 4 (by decide))⟩⟩, ⟨(sz.scPropC 17 4 (by decide)), ⟨(sz.scCapC 18 (by decide)), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| neg 61 ||| neg 76 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 102 ||| neg 103)) (b8 : f 8 = true) (b22 : f 22 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b55 : f 55 = true) (b56 : f 56 = true) (b61 : f 61 = true) (b76 : f 76 = true) (b84 : f 84 = true) (b91 : f 91 = true) (b96 : f 96 = true) (b102 : f 102 = true) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 45, 65, 85, 90, 111, 113, 123, 153, 169, 183, 193, 205, 207] := by
    by_contra hno
    have : (neg 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| neg 61 ||| neg 76 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 102 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 45 ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 111 ||| 2 ^ 113 ||| 2 ^ 123 ||| 2 ^ 153 ||| 2 ^ 169 ||| 2 ^ 183 ||| 2 ^ 193 ||| 2 ^ 205 ||| 2 ^ 207).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h111 : (2 ^ 111 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h183 : (2 ^ 183 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h205 : (2 ^ 205 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h45, h65, h85, h90, h111, h113, h123, h153, h169, h183, h193, h205, h207]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 111/2=55 by decide, show 111%2=1 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 183/2=91 by decide, show 183%2=1 by decide] at ek; simp [b91] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b55 : CertH5.Sinz.extAssign p w 55 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (54, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 54 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b91 : CertH5.Sinz.extAssign p w 91 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (91 : Nat) = CertH5.slot 26 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (26, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 26 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b42 b45 b55 b56 b61 b76 b84 b91 b96 b102 b103
