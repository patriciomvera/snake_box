import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 4496351235) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 13087334531)))))) (.fork (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))) (.fork (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595))))) (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 108311090339971))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927)))) (.fork (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 91818415939715)))) (.fork (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (.fork (leaf 22541666164743) (leaf 22541666164741)))) (.fork (.fork (leaf 79791760605864921497911300) (.fork (leaf 92918464454791) (leaf 110510650499207))) (.fork (leaf 110512261111943) (.fork (leaf 92918464454789) (leaf 110510650499205))))) (.fork (.fork (.fork (leaf 110512261111941) (.fork (leaf 110512261177481) (leaf 1138699))) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 24740957888517)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42333143932933) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676)))) (.fork (.fork (leaf 81000834017453136398098442) (.fork (leaf 86321394720901) (leaf 95117487743109))) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669))))) (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552966797)) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 25840603750407)))) (.fork (.fork (leaf 43432789794823) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526))) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723245044590043146) (leaf 87420906365063)))))) (.fork (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999)))) (.fork (.fork (leaf 113811198828687) (.fork (leaf 79724190736521) (leaf 88520417992845))) (.fork (leaf 88520417992841) (.fork (leaf 120899075936032527735685256) (leaf 120900256599710839184916616))))) (.fork (.fork (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944596496389) (leaf 46731190542357)) (.fork (leaf 46730922074117) (.fork (leaf 46731190509573) (leaf 83418980840616371454885892)))) (.fork (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269))) (.fork (leaf 122109329903209914249134212) (.fork (leaf 1237015) (leaf 17044108140551))))) (.fork (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))) (.fork (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 84023517546408279781031942))) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 118209782145159)))))) (.fork (.fork (.fork (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486)) (.fork (leaf 122713866717087114120544390) (.fork (leaf 13745439023113) (leaf 48929945346069)))) (.fork (.fork (leaf 48932092846101) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 26))))) (.fork (.fork (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378251))) (.fork (leaf 2080595979) (.fork (leaf 3959644179) (leaf 6107127819)))) (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555))) (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 14698127515))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550660251) (leaf 14698143899)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467)))) (.fork (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410))) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429))))) (.fork (.fork (.fork (leaf 51129237069845) (leaf 51131384569883)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 88521223397525) (leaf 86322065875085)))) (.fork (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381))) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))))) (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))) (.fork (leaf 88521357615255) (.fork (leaf 87421577519247) (leaf 105014032031895))))) (.fork (.fork (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 53330676293663) (leaf 53330676293661)))) (.fork (.fork (leaf 53330676293657) (.fork (leaf 106113677910161) (leaf 106113677893777))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 1351717) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (leaf 55528088969221) (.fork (leaf 55528357404677) (leaf 88255274414891845003001860))))) (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125906229436549))) (.fork (leaf 126945623549545180858433668) (.fork (leaf 1368103) (leaf 30239724216359)))))) (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 56628003266567) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))) (.fork (leaf 127550160291368085293949090) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)))) (.fork (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 57727112241161))) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 92919941079177) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)))) (.fork (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))))) (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 33538124898341) (.fork (leaf 33538124898317) (leaf 59927477723149)))) (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 130303739076749)))))) (.fork (.fork (.fork (.fork (leaf 130304812884109) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 1433647) (.fork (leaf 34637770743847) (leaf 91276186993368266130636814))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))))) (.fork (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 131403384938639) (leaf 129966536164050399005032590))) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))) (.fork (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 35737416622125))) (.fork (leaf 35737416622121) (.fork (leaf 35737416605737) (leaf 106114751783057))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132504104607919) (leaf 106114751766673)) (.fork (leaf 132504104607917) (.fork (leaf 106114751733905) (leaf 132504104607913)))) (.fork (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 131177380490088539141456018))) (.fork (leaf 134702322573477) (.fork (leaf 134702859460773) (leaf 131779851142528144019587220))))) (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 1499191) (.fork (leaf 65424767508519) (leaf 65424633159703))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))))) (.fork (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 105015642841255) (.fork (leaf 135802505322675) (leaf 135801968418983)))) (.fork (.fork (leaf 135801968418967) (.fork (leaf 135802505322663) (leaf 135801968320663))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))))) (.fork (.fork (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577))) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541))) (.fork (leaf 106115288719529) (.fork (leaf 136902151184567) (leaf 106115288703145)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 136902151184553)) (.fork (leaf 1531963) (.fork (leaf 138001394393243) (leaf 138001528610971)))) (.fork (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))))) (.fork (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 139101174472877)))) (.fork (.fork (leaf 139101174472861) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))))) (.fork (.fork (.fork (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313))))) (.fork (.fork (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999))) (.fork (leaf 4362575929) (.fork (leaf 8657575997) (leaf 4362543153)))) (.fork (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601))) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295)))) (.fork (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201))) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433))))) (.fork (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54431396159491))) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))))) (.fork (.fork (.fork (.fork (leaf 124808731320451) (leaf 1613893)) (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 97926681079912863791333380)))) (.fork (.fork (leaf 97926681115941660810297348) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))))) (.fork (.fork (.fork (leaf 125907571875973) (.fork (leaf 117111747289221) (leaf 136617030286625992707948676))) (.fork (leaf 1630279) (.fork (leaf 56630687948871) (leaf 56630151012359)))) (.fork (.fork (leaf 56630687883271) (.fork (leaf 98531217821735768226848834) (leaf 98531217785703672605851654))) (.fork (leaf 98531217821732469624815622) (.fork (leaf 118211393167559) (leaf 127007486189767)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127007486173319)))) (.fork (.fork (leaf 119310502125765) (.fork (leaf 128106595147973) (leaf 128107132035271))) (.fork (leaf 119310502125705) (.fork (leaf 128106595147913) (leaf 128107132035269))))) (.fork (.fork (.fork (leaf 128106595131529) (leaf 128107668906121)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)))) (.fork (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722))) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437)))))) (.fork (.fork (.fork (.fork (leaf 59928820162629) (leaf 44535388872717)) (.fork (leaf 59929625501773) (.fork (leaf 51132727140365) (leaf 59928820162573)))) (.fork (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676))) (.fork (leaf 100344827939109294114897932) (.fork (leaf 130305886871749) (leaf 112713566560397))))) (.fork (.fork (.fork (leaf 130306960629963) (.fork (leaf 130306960629957) (leaf 130305886822541))) (.fork (leaf 130306960629901) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)))) (.fork (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708))) (.fork (leaf 1695823) (.fork (leaf 44535523106831) (leaf 61028331806735))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232104534087) (leaf 61029271330891)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 100949364644899552838074382) (leaf 122609439695047)))) (.fork (.fork (leaf 131405532717255) (.fork (leaf 131406606491851) (leaf 122609439694991))) (.fork (leaf 131406606491847) (.fork (leaf 131405532684431) (leaf 131406606491791))))) (.fork (.fork (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803828366) (leaf 1712209)))) (.fork (.fork (leaf 53331750412365) (.fork (leaf 101553901283135817486237712) (leaf 114912858317001))) (.fork (leaf 132505178595533) (.fork (leaf 132505178595529) (leaf 114912858284177)))))) (.fork (.fork (.fork (.fork (leaf 132505178595473) (leaf 132505178579145)) (.fork (leaf 114912724066449) (.fork (leaf 132505178579089) (leaf 132505178546321)))) (.fork (.fork (leaf 102158438020455122562727954) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 51132995625029))))) (.fork (.fork (.fork (leaf 64327672045651) (.fork (leaf 51132995624981) (leaf 46734814781461))) (.fork (leaf 64327135158293) (.fork (leaf 64327403610181) (leaf 48933972254741)))) (.fork (.fork (leaf 64327403610133) (.fork (leaf 64327672045589) (leaf 64327135043605))) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 121510330785989) (.fork (leaf 121510599237781) (leaf 134704738771141)))) (.fork (.fork (leaf 119311307415701) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896928613806145684))))) (.fork (.fork (.fork (leaf 141453323896930263274913940) (leaf 1761367)) (.fork (leaf 65426915254295) (.fork (leaf 65427317907539) (leaf 52232641470487)))) (.fork (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)))))) (.fork (.fork (.fork (.fork (leaf 135804653068499) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)))) (.fork (.fork (leaf 142057860602721072089448598) (.fork (leaf 142057860602720521998090390) (leaf 1777753))) (.fork (leaf 53332287348821) (.fork (leaf 53332287348761) (leaf 66526963769429))))) (.fork (.fork (.fork (leaf 53332287332377) (.fork (leaf 66526963769369) (leaf 119311441764553))) (.fork (leaf 136903762043093) (.fork (leaf 136903762043081) (leaf 136903762026697)))) (.fork (.fork (leaf 142662397308512430458568856) (.fork (leaf 1794139) (leaf 67626206978075))) (.fork (leaf 67626341195803) (.fork (leaf 138003542139035) (leaf 138003676356763))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749)))) (.fork (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301))) (.fork (leaf 68725987057693) (.fork (leaf 105181121517887267174711324) (leaf 139103053717709))))) (.fork (.fork (.fork (leaf 121510330736797) (leaf 139103053717661)) (.fork (leaf 143870437670901272314216604) (.fork (leaf 143871470702081848601378972) (leaf 143871470702081848601313436)))) (.fork (.fork (leaf 1826911) (.fork (leaf 53332690001999) (leaf 69825498701911))) (.fork (leaf 53332690001951) (.fork (leaf 69825498701903) (leaf 53332689936415)))))) (.fork (.fork (.fork (.fork (leaf 69825498701855) (leaf 105785658223678075989245982)) (.fork (leaf 140202699579599) (.fork (leaf 122609976598687) (leaf 140202699579551)))) (.fork (.fork (leaf 144476007398866557538582686) (.fork (leaf 1843297) (leaf 53332690051153))) (.fork (leaf 70925010329693) (.fork (leaf 70925010329681) (leaf 70925010313297))))) (.fork (.fork (.fork (leaf 106390194929471084095537232) (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184))) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))) (.fork (.fork (leaf 98) (.fork (leaf 6913040483) (leaf 7718346851))) (.fork (leaf 6778806339) (.fork (leaf 7181492323) (leaf 7718363235)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6913024067) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))) (.fork (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635))) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531))))) (.fork (.fork (.fork (leaf 15504007363) (leaf 16309379299)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107)))))) (.fork (.fork (.fork (.fork (leaf 57731139264581) (leaf 57731139264549)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (leaf 64328208785445) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))))) (.fork (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455))) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567))))) (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))) (.fork (.fork (leaf 66527500754985) (.fork (leaf 66527500738601) (leaf 108807751488355205487820872))) (.fork (leaf 108807456308923179341512744) (.fork (leaf 108807751488355205487591464) (leaf 108807751488355205353373736)))))) (.fork (.fork (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 132506789404841) (.fork (leaf 136904835915977) (leaf 128108608430249)))) (.fork (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (leaf 136904835899593) (.fork (leaf 128108474212521) (leaf 136905372803273))))) (.fork (.fork (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185))) (.fork (leaf 1925227) (.fork (leaf 138004616012003) (leaf 138004750229731)))) (.fork (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613))) (.fork (leaf 68726792429645) (.fork (leaf 59930162339885) (leaf 68726792233005))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110016824881924623630630988) (leaf 110016824881924623630630956)) (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917)))) (.fork (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (leaf 148706731317236538923385004) (.fork (leaf 148707174039094307952623788) (leaf 1957999))))) (.fork (.fork (.fork (leaf 69826438291535) (leaf 61029808201775)) (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670)))) (.fork (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031))) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423)))))) (.fork (.fork (.fork (.fork (leaf 149311710749391465442230446) (leaf 141303419363565)) (.fork (leaf 141303419363561) (.fork (leaf 141303419347177) (leaf 141303419314385)))) (.fork (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912))) (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))))) (.fork (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603))) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528306045013) (leaf 68727329300565)) (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980)))) (.fork (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 134705544077493)) (.fork (leaf 151125025727869210456785108) (.fork (leaf 2023543) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975162455)))))) (.fork (.fork (.fork (.fork (leaf 69826975031351) (leaf 65427854778423)) (.fork (leaf 113039213253971786519461942) (.fork (leaf 113038991888536552793096246) (leaf 113039213249465437307715638)))) (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))))) (.fork (.fork (.fork (leaf 140204310323415) (.fork (leaf 140204310192311) (leaf 151729562424653919393988822))) (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729562420147570182111414) (leaf 2039929)))) (.fork (.fork (leaf 66528440393833) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8255332459))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))))) (.fork (.fork (.fork (leaf 16980599019) (leaf 16980599003)) (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816747)))) (.fork (.fork (leaf 17114816731) (.fork (leaf 17114816699) (leaf 16846315755))) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))))) (.fork (.fork (.fork (.fork (leaf 16846250171) (leaf 16846119099)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845)))) (.fork (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 141304224768245) (leaf 141304224768221))))) (.fork (.fork (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757))) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149)))) (.fork (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007))) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 141304358985975) (.fork (leaf 140204578889967) (leaf 140204578889951)))) (.fork (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383))) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))))) (.fork (.fork (.fork (leaf 70927023611969) (leaf 70926889394241)) (.fork (leaf 70926620958785) (.fork (leaf 141304358969537) (leaf 141304358904001)))) (.fork (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141303956250817))) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333))) (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4227337))))) (.fork (.fork (.fork (leaf 4276489) (.fork (leaf 4309257) (leaf 4243725))) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879)))) (.fork (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4276501))) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))))) (.fork (.fork (.fork (leaf 4292893) (leaf 4325661)) (.fork (leaf 4342045) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4292895) (.fork (leaf 4227365) (leaf 4243749))) (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4260135)))))) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373))) (.fork (leaf 4243757) (.fork (leaf 4309293) (leaf 4358445))))) (.fork (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683)))) (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535))) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4292925))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211007) (leaf 4292927)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4358465) (.fork (leaf 4227397) (leaf 4243781))) (.fork (leaf 4276549) (.fork (leaf 4211015) (leaf 4260167))))) (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4292941) (.fork (leaf 4309325) (leaf 4342093))) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4292943)))))) (.fork (.fork (.fork (.fork (leaf 4227409) (leaf 4260177)) (.fork (leaf 4292945) (.fork (leaf 4309329) (leaf 4211027)))) (.fork (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413))) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4211031))))) (.fork (.fork (.fork (leaf 4260183) (.fork (leaf 4276567) (leaf 4227421))) (.fork (leaf 4243805) (.fork (leaf 4292957) (leaf 4211039)))) (.fork (.fork (leaf 4260191) (.fork (leaf 4292959) (leaf 4227425))) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342113) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4211047))) (.fork (leaf 4227433) (.fork (leaf 4260201) (leaf 4276585))))) (.fork (.fork (.fork (leaf 4309353) (leaf 4227437)) (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4260207)))) (.fork (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4276597))) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449)))))) (.fork (.fork (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067)))) (.fork (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))))) (.fork (.fork (.fork (leaf 4292989) (.fork (leaf 4325757) (leaf 4358525))) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4456839)))) (.fork (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4424081))) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))))) (.fork (.fork (.fork (leaf 4538769) (leaf 4424085)) (.fork (leaf 4440469) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093)))))) (.fork (.fork (.fork (.fork (leaf 4440477) (leaf 4407711)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4424105))) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))))) (.fork (.fork (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4440491))) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4555181) (leaf 4407727))) (.fork (leaf 4456879) (.fork (leaf 4555183) (leaf 4407731)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440499) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4522421) (.fork (leaf 4407735) (leaf 4456887))) (.fork (leaf 4555191) (.fork (leaf 4407743) (leaf 4456895))))) (.fork (.fork (.fork (leaf 4424129) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4424133) (leaf 4440517)))) (.fork (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755)))))) (.fork (.fork (.fork (.fork (leaf 4440523) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4538829) (.fork (leaf 4407759) (leaf 4456911))) (.fork (leaf 4489679) (.fork (leaf 4538831) (leaf 4407763))))) (.fork (.fork (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4538839)))) (.fork (.fork (leaf 4424153) (.fork (leaf 4473305) (leaf 4522457))) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4440549) (.fork (leaf 4506085) (leaf 4407783))) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791))))) (.fork (.fork (.fork (leaf 4456943) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097)))) (.fork (.fork (leaf 4555249) (.fork (leaf 4424181) (leaf 4440565))) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4424185)))))) (.fork (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4407807))))) (.fork (.fork (.fork (leaf 4456959) (.fork (leaf 1204235) (leaf 1138707))) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880))) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11678081070) (leaf 12214951990)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))) (.fork (leaf 1597579) (.fork (leaf 13690830859) (leaf 13691347020))))) (.fork (.fork (.fork (leaf 14228217940) (leaf 14362435670)) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))) (.fork (.fork (leaf 1794187) (.fork (leaf 1925131) (leaf 1138795))) (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160)))))) (.fork (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416))))) (.fork (.fork (.fork (leaf 11543928876) (.fork (leaf 11678146606) (leaf 12215017526))) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14227767315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14228283476) (leaf 14362001427)) (.fork (leaf 14362501206) (.fork (leaf 745491) (leaf 1794067)))) (.fork (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 876563))) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))))) (.fork (.fork (.fork (leaf 16107044883) (leaf 16107331696)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616))) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11544059948)))))) (.fork (.fork (.fork (.fork (leaf 11678277678) (leaf 12215148598)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13690830883))) (.fork (leaf 13691543628) (.fork (leaf 14227767331) (leaf 14228414548))))) (.fork (.fork (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 745507))) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403))) (.fork (leaf 1925283) (.fork (leaf 16107044899) (leaf 16107462768))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 942115) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347)))) (.fork (.fork (leaf 16644333688) (.fork (leaf 94569274638376) (leaf 11274772520))) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776))))) (.fork (.fork (.fork (leaf 112161460944936) (leaf 116559507521576)) (.fork (leaf 117659019165736) (.fork (leaf 11275034664) (leaf 14698217512)))) (.fork (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816))) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456)))))) (.fork (.fork (.fork (.fork (leaf 95669054717996) (leaf 100067101294636)) (.fork (leaf 12550766636) (.fork (leaf 13087637548) (leaf 14698250284)))) (.fork (.fork (leaf 15771992108) (.fork (leaf 131952938975276) (leaf 16308863020))) (.fork (leaf 136350985551916) (.fork (leaf 12550783022) (leaf 13087653934))))) (.fork (.fork (.fork (leaf 14698266670) (.fork (leaf 15772008494) (leaf 131953073193006))) (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 12550848566)))) (.fork (.fork (leaf 13087719478) (.fork (leaf 14698332214) (leaf 15772074038))) (.fork (leaf 131953610063926) (.fork (leaf 12214755382) (leaf 16308944950))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136351656640566) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13691740236)))) (.fork (.fork (leaf 14228611156) (.fork (leaf 14362828886) (leaf 1794107))) (.fork (leaf 1531995) (.fork (leaf 1925179) (leaf 1532011))))) (.fork (.fork (.fork (leaf 1925307) (leaf 16107044923)) (.fork (leaf 16107659376) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (leaf 13691805772) (.fork (leaf 14228676692) (leaf 14362894422)))))) (.fork (.fork (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931))) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))))) (.fork (.fork (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))) (.fork (leaf 16644595832) (.fork (leaf 116561923440716) (leaf 14698512460)))) (.fork (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 131955086458956))) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117661971955796) (leaf 14227824724)) (.fork (leaf 14698578004) (.fork (leaf 15772319828) (leaf 131955623329876)))) (.fork (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 136353669906516))) (.fork (leaf 14698594390) (.fork (leaf 15772336214) (leaf 131955757547606))))) (.fork (.fork (.fork (leaf 14362239062) (leaf 16309207126)) (.fork (leaf 136353804124246) (.fork (leaf 876635) (leaf 1925211)))) (.fork (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955))) (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747)))))) (.fork (.fork (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16107044971)))) (.fork (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235))) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16107069552))))) (.fork (.fork (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427))) (.fork (leaf 16644989048) (.fork (leaf 37716295688) (leaf 37850546188)))) (.fork (.fork (leaf 37984780302) (.fork (leaf 38387613732) (leaf 38790381618))) (.fork (leaf 38924746820) (.fork (leaf 39058980934) (leaf 39193231434))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39461732434) (leaf 39595999320)) (.fork (leaf 40401535092) (.fork (leaf 4964915) (leaf 5046837)))) (.fork (.fork (leaf 5046879) (.fork (leaf 5128809) (leaf 42149421623))) (.fork (leaf 5210739) (.fork (leaf 5227125) (leaf 5292669))))) (.fork (.fork (.fork (leaf 5309055) (leaf 5374599)) (.fork (leaf 5390985) (.fork (leaf 44297167421) (leaf 5456529)))) (.fork (.fork (leaf 5472915) (.fork (leaf 5489301) (leaf 5538459))) (.fork (leaf 5554845) (.fork (leaf 5571231) (leaf 46176444995)))))) (.fork (.fork (.fork (.fork (leaf 5636775) (leaf 46310679107)) (.fork (leaf 5653161) (.fork (leaf 5718705) (leaf 46981849669)))) (.fork (.fork (leaf 5735091) (.fork (leaf 47653020231) (leaf 47787254343))) (.fork (leaf 5898951) (.fork (leaf 48592659017) (leaf 5980881))))) (.fork (.fork (.fork (leaf 6013653) (.fork (leaf 49800766029) (leaf 6095583))) (.fork (leaf 50606170703) (.fork (leaf 6103631) (leaf 6259443)))) (.fork (.fork (leaf 6341373) (.fork (leaf 6423303) (leaf 6505233))) (.fork (leaf 6587163) (.fork (leaf 6595163) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x155e916640fff2c77212781cee0eab03b901de81df40efe43c0d8b187ff963911d160eba077501e880f620f6707b5a3dbec58c3ffcb1b48502074303ad81dcc0f4b07a701ea51ead62c61ffe58d507d783e6c1f4f62feac2c58cd42fd03a6c1d9c0efb07a783eaac58d63190c300752076b81e081eae0fabb16358bf474b81d901dec07a607cb83e7ec58d55e9093809fa07ff95c84b16088730739039d80e840e96074d03a790ea2574453b357732c3a03ffcb14e0e9f03d501f38b0e4897ab12d06446b0b162850ca0074e02725875ac4fa25eac395626cae880e7b03c3586a87ff962541d3e07aa03e70c982b92c100508f0d57a463b819a8ae88561604e382fc8b0f6843c043d0241c0e9c5580246fa2b5c626aa01706e5a1ba10db806e20390039980e584416aa3457442c3aa3adc0f5057010f495725b0e50fff039e577687ff95d10b0d20f1b478b839ec0f0c0f1a0757a9d987ff95468aaf4866a256315f1c1d3e076903d501f380fa80f8747c7a2cccaf940f7b4477a11e10b788c87432223ffcaa34557a463b819a8ae884b052bf9a26e80a52052205250293809c209bf079523ccd8bb4867206850351c0d520d5f06bb035f81b540a9b2be6a10c87690886603372337d0ce8c938648e233780ce00cea2c02833fc0d2006cc06cf833f80d881e99111f831ed0c7c8c4745c3218b80ca80ca6050702eec0962079e45b9a28fd12fc85ac05af8a5dc0948047c4475a1218117e1655555d838190ca486dc037601bc40e3427ec1217064447ff955e90cd40c561f042f8a4194c0a0e05b9a4c2016be079e661fa31c817ae06524853914987ff95468aaf4866a2ba212e710864086b0437846a9761a0db7436e0372c1bbe57da44df013781e548f3342848112008b084520af6a3da87ff955e90cd457441538023b9117e57cd079521424089015e411ef8458aabd219a80abca8b2aaf48c77033557c2aabd231dc0cd456162be0a2a7e345c1911aa34557a463b819a8ae88577c057395e0809c8578645fb02fdc0bf80bfa076782e380c900f8647bd3313914d4043208d5221ac10de0db746dd21b701b760e26039481bd00dfc0e0b02ae22ad92a4286164224022a8111e05a205eb8291c0a50079444db88f69137c156107992124054e02a53261fa11d91e768c5651f9557a463b819a8a8855d5aaa345744075b81ea00f4884e4adf704786ba20241c0e9c0e8f55fc5580877383bdcaea83bfe0c888fff2a8d155e90cd405cc061b830e81936064e064f03a980ed807d847c52139097388432043903c79958c07c96abd231dc0cd45744057393c4083c43dfaae880ebe53b304016abd212840944094604a381d580efc0f06059901390ae88490b6a8d155e90cd5339e1ffe052c05cd03a280e8c075c03ba01e841e8c07b207b301ed01ed407b643dc03dc8093804e42a8d155e918ee066a2a2182cc8a1728a9f23bf31e7915ae4ac62673d0a3aa8d155e90cd4087298d304004477a3ffc08b408b6045b839cc1d54075a03ae03b1c0ecc0768476b0cab01d5cd6172abd219a811d68cff4340a341919bc0672067501b041b4e0d7e06d307a64a7e71f9eadfe8f4f53b356fd43d129d9ab7da1e994ecd5be51eaea76608f086446abd3592d153e0a6a02b8959ecad288b2b059995a04ad0a8a070282012001934078647a52127013f451274439027fcadb287204723a1b700dc40deb038601b866c6d5b181ffe055e056d21ac10d648cde033901a680d3806d12b57843751316a7e704af0779c1e5cb4491e6f557a463b836dd1b7486dc06dd837ac0e18072906eb81bd01c160e5e086ea2a5d0a800a7f023882e6d18e609ef06030518425e555e918ee066a06f5a1bd90df086dc06dd81b881bac0e0a039701c901c3c0a97489f8150014fe047105cda31cc13de0c06079ba2ee918bc061e18f5557a463b95a045566568543c3221c81534870c470f21b700dc40db7039001be272ed55e918ee066a024e4ee7aabd22fc809380b3204fd01e1aac0411e10c88d57a463b819a809f8049c23eea28180a080a0a14b992b181e948b332b34a40c9224b2476aaf49a182b29a10c823548db74370a1b700dc40df7070301c301c8e487d02a521e490a8209be05cda30180c5240d1185f0a9a51f901c310db80db7194f229583eb6af2615bc049c2b0b9587408f086446a8d155e90cd456226346b428d0b120bf22673a21c8140c0504047f012000c940c9a04ff958b914ac1cbf2af4958a50db86c662a685629436e037ac9489568a16d40e1f0715038fc153c05b426954977aa8d155e90cd40f4726738788aabd213f0ac320f47a267557a43354ac78599557a823c21911aa340b3a059f02cfc0b4005a1032883a580e980ec7076501de81dee0f4b03d883d980f980f9a03e801f4411fe064903e121270aaf48b3204fd01390aaf4866a2ac003ddd8ffac68d456b92b18a146944604391572813fe1cbf2af3a1c810db90d72363286dc06f3838a89a540b9b4537157784fcf569e080286f646f721be11b760dbe0371038cc1b9c0e56070f030b9185e8a9745d901500159c0b0f441521078902c10050a4c0528052b054d0a15a559c2ad121b701b6e0de70715134a817368a6e2ad3a1bd91bdc86f846dd836f80dc40dca0719837381cac0e1e0459a22c9152e844a45670107818568bb2161f040144c5a2629227e1de764fd040143720372c1bd608b3546e898baac8236dd1b7486dc06dd8372c1bd60e2b04592262d9a540451203b118546f5a1bd90df086dc06dd81b881be40e2a037e0387809904d2a05cdb42cc180e134aaa34557a463b819a8153e05719a970fff024e11e488d9a479029a791ad01ffe551a2aa0355501f5e07d803b401da41dfe07aa07b581ed81f360fa703ea03e1d1f64d556059b91abd199e201b439a236f80dbc551a08d513185165d1af60a540b378d5f551a257b9552d1dce077e03c223bbd166e04e47de154a023c991b1c97b646c623cf91e448d8a3afc03dd01392361c3ffcaa78552f65ed876987ff954681dce077e077fa3c180f088eef560183b790bf009c70280caef87ff95468a940551f07d781f600ed007aa07b581ed81f360fa707c3a3ec91e36b26096033afc257b91e7c8d6207ba51250aee02cc010051ffe547c4667819a00cd2066a0519828d81474051e051f11b348f20534f23c91538108280eaa03ab03b9c1dd40ef6077b83bec0efc0eff43c103c180f0893bd089d2369d0da88cde0338033fc1ad60d7b068b8139095aebeea2a71214040bf00b6e05b78f4f5166c0ef25beaae60911af1ee67dd454b78d3f0fff2a50153718d8a3e9ea96454d0657b91e4c75f846c725ed91b188f2207ba29a8aa078a6cc3ffc1f5e07d803b401da40f540f6b03db03e6c0f9c0fb25935844e951f646af46d3a1b5119bc067006b5835ec1a2e0fff059b03e3d50d0b49e42db0d8e46d807ffa1ffe0ad705b702dbca94a0faf03ec01da00ed207aa07b581ed80f9d527a95ee3afc235912f6c8f3f4d261ffe3f050fa90fff289983e6c1f6493bd089d31abd1b4e86d6466f033a819de0d0e034302cd8a9188f8f5da437d58477a3ffc166c0f8f5beaae4343a0e3982478da4e9008d208d629e6011f10868a8401ef70fff2a38a14081d0c0eb6077301e841e960f4e03d4a3d594ecc23bd190e8fff2a2222ce81676059e03a503a5c1d8c0764077983bd80f4c07b003d903e581f2e0f9b47cf03e7c093846c745b9a35ed0d7c8d7e466f019c00ce4066e03608346c0d02069204fd11b210b7892541efa27a647a8488ee45e385a4caacd51050a391fde153f3bc60938040047ff950b10812040a022d039cc1d54075a03ae03b1c1d96076603b421da81dac4793463b94fcca1ad23ea0b788c8747ff94248a80e85c102e10322c0ea00752076b81e081eae07b803e803eac16f60b7f07d7b1b192b628d9f4368a33780ce4066e06bf1503016ee8b4603df215ba9a442b5ca810078e492a167084e3a0af820023ffca7e48816024f01ce81cee0eab03b901dd00ef4077c077d03bf98f208c7729f9923f01dd6a9fda1a90ad7a2670fff298811b34a69e536b03b483bfc0f540f6b03db01f381f4e07d407d922b7c1ffe53a369b803ffca7a0d3d9100d8edad166c3dde1f1f0e66439a239ad0db80dbe03710372c0dbc0dde57970fff09d203c6d0a02087222700a37096bc20a704c5a2629a778a01b473321cd11cd686dc06df01b881b9723b60802847865ac82a5d14d6042205cda2f3c12e605e922e9220a918fe86dc036f2372c0e100dbe08a58376c12169578045921260139c295e08f0864447ff94dc4a6e413a4078da140410e444e0146e081f01316898a50558806ca6f68b8704ab02568176e05da2859a36dd0dbc86dc06df01b901b960708072f81cd81bb6228b463fa55e00894891b02470fc109d8c100517368a7f05e7817a4152e84222122a1b722e94f77a35f43ffc0a543b6b459b03e3d7bbcc9820802d355420a0128409440756077383ba81dee0efb03bf010380b8c0784560194d4c17de0ade29aba293a99ad2b5d0a034cca8f3e46b2a6a5056ea69d0adea69d46b1246c8f1f873b3d7ca98f94d1c7e0a3afc25ed81eea899c13923eec1005082804a10251039d80eac0eea077d81df8081c05c603c22b00ca66ad33344e3817e091d6261e17de533202724ad784e38261d1bd686f646f721be10db80dbb06df01b880dd80e1706e7039581c3c0a730617255e010e477e208028a4e298a210501cec0756077503bec0efc07844280cad79f828ebf097b607ba8daf0fff063b94c150bf40e9b076703bec1e9e07b403e60a7647d3c3ffca2648ad7297ca21cc1ce40e7603a103a281d2c0e9a28998e9e823c219111ffe513c271a94ac912140a06028203a1c1d6e0ee707a301ea00f5488fe032501e19138e0bf22965821c8a5bc89ff22e694b690db94b76a5083d1ea59e0a97696a8a9a86f583968131684ac04abd2cc85b5036dc3ac08def4370038ecb0dc10050a6c52bf90eb062aa57b061e04ff94b150870112d4a2952bd8200a575592ea0957295db4af50db80db790fd06e90703485d87a3b1b11168c3f6e0cc9b42a50db81534452b435c8200a11e11ffe526a425081288128c0947039e01d581dee077e077fa10381dbc89c705f914a590c3c09ff04c3a1bd91b7606ea0703813a909d0848c08cd08720262237ad1bdc86dc06df01bb01ccc0dce072b055e0200c08b24459a30bd10fc528003bb32b988d888b461fb751628477a11e10c88ab6e1e830452c0c080edf4485a194909200452024c032e823d6077064b9a26ec14340a3f43512d0e46a343ffca4240e9f03b481ed80f9c07d4078dac980a4ac8a9f02b611b11168c3f6e28b1221c8768c207c2278524b87ff83deda468887225af08114551a523b03cf23178a48e8620271fa2eec13fe4e66a0828c7a42308367d0da2a24a466f019c816b41f0946bf02bc85b9c13f896bc204518fa12d641314b20b152f0fff07c7b3ec508644b5e10228aa3413fe31f8672eb2d581314898b436e036e90dbc8dbf42560255c1b960dbb06df01b801736914b071b0376c0e3005e904b988f692af00aeb147108b28322348250b940c9f03a703b3c1e3489c705f925858200a11e10b78d1ee4209012101cf689c705f9143ed153e056c236222d187edc516268590188010e4313545c32372d177609ff036e0262d0e404e6264c00401423c346ed1d760f66040f0207c171605c80787b42e5153e056c236222d1817e43f6e28b12187810e423bd44ff81c311c348e1b470f21b701b760dbe037101bb01bce0e6606e50381c1c9c0dce0384839580df015780803022cd205213e40617a1129181c850c048bc3778200a11e10b78d13f454f815b08d888b461fb71428da2c4861e0310030fc170cbdc005dd94640a33088ba022f02418103608fb05f9021c813fe50b204c5a12b017368720436e038187f492ede08f0864453efa2cfc0b4214460439027fe8c2c35ad0d6c8cde03380341c1a2c0da7036d01af80da04f239ca7517846cfa1b451b4c9689466f019c819d439260683835f81a0c36c516e705bc4643b394d0bbc0bbf2799ae498a2ca516c45ad8d8e439d2191a7a8ec94f1c9a21e61397ebf9a052b50ad8230823983ffcf51e0b788c875fb9a33781a0e06a806d381538a286867006798355c0d6c0daf134d02dcd1afc86720368818f918f4862c2869a19190ba00b9e24a5045e00b028aab42310886835f01b400c7cd0cc18f54eec07bb83af944543ffc0a580e8b075d03ba80f4407b107b383dad09c91b5e1ffe5128429603a2c1d740eea03d101ec41ece29d91ed750e1a24d0fffa2430fff2875123f064c0511b474383adc1dce0f4603d4123f83d5410051ffe510e4250812881dee077e077fa1dd9a13a857005f9021ca48543ffca2000e9f03b481ed80f9c07d4078da3ded960a0872103292d784131366e0c888570287d943b5193f43de0802841203a713b24747c1911a1da85ca05fb02fdc1d9e0648064b83de992f63c6aa1724ec9285d078887ff821cc1ce40e7603a103a281d2c0e9a23688e9e87ff938d510e60e72073b01d081d140e96074d03a7991d284e4057347dd82724ef182de235ed1afc8cde033901b040da2ac1e0b788c8745df018b092b2864642e802e7811de8b4705b9a16b8162c047c42bf245e11adc86720db150b791fb0f46285a07ae823c212081d7c856e9de3113f229d0deb46f721b701b7c072064f14cee4453837b947d822ca0b78861e031002e19177649751737509d078d03c3c0f0c0eaf078bc6d78200a1050094204a204a30251c0e780756077383bdc0efd242e0c888fff05cb817300c300c9b0327032780ea20ea603b601e041ede0faa0647832580fb0bf00463b941f49c6a3c7a12f409c705f903ffc10e450486824a1880187e3dc004ff9419d153e057125af0262912bc4fb4466f01ac01af6155752370f7e647e22d1815ae207c10288262d131484a904af03cada0a80f3f4899236dd0db8428b61ae2295a514c235c9dee8cde067f834381ad60d7b0475ad4280af40afb539309ffa07b504623458f7e854f815c463e84b5e26195021862f0235c18f4a14311d705bc681583df991f8c6c445a302b5c40f8098b5fad219c81adc06d12729a31e9177c495964a53f52854f815c489c04b5e2619140850abc224a063d282794a2c1001080285bc4643a1f259f62cff302af0892841300a7e031f231e9152e8bbe0298814d892b2882a4423827fc131484b804b703cfd0f348c5a273c02868102e882e27fb83cad13764ffa0323242c91b54962b22ef0b470507042dc2c0c302c2b8684481029c9be8200216f1190e8620061f827fc1314895e27da2337819fe06b006bd8367c9f80868446852342d0d0c867003390339c19d40cf6069d035781b6c0d3606c301aa80dac09ca0acfa2a6c0c8cc45445df02efc0bbc4fc645af0a23d158c8a1f028832828643a86494130066008990ac4079fc23bd1ffe055e056d0826016ee913202d202be81e7e847c423408eb912713bdc413c3cfe1ffe14ce0b449393d9eac4f91461f93e80298c8cff4340aa3ed19bc067203608369c9cd2ad5e190e8fff0683a1a1919bc0cea067f81ac00dac08ee432322be816e68b7745af0ada8200216f1190e8c7a45df125650ba04f6a4683a1a111a148d0b4343233780ce006720673833a819fe0d6b06af036780d6806aa036b023b908ecb29208bb82a6c8fcc046202bf2319d102e91a5065d82138158c864a080088ef47ff8531919fe8681547daa3b119bc06720479034581ace0da7035907e8c22ee0ada4a5a07c0040bc23bd0b788c8747ff819b919be86715484b3c6419bc06700339031e919fe06b006a7835781b3c0d0a035482ef811dc8476534882b69153649594230939e008f88c67446781244197646d5158d05bc4a670795492aa1e45467fa33781a0e0d16036d13c8c18f48bbe0316138fd0ba13a0e0b788c874310030fc0c7849594323217789cde0b5b0cc3066e4338a33780ce40cff0685023b94d220afa16e70478453502ccc761a11aa46dba1b790db80dbe06e5838c81bb60b0a4587216a0117e090b44772a9c109bc09be03cd23cad08a4044808b10c87434d01a701b4e09ca195d09dea776239dc1d56077403bd47dda773a14b01d160eba03d8c7dd8200b3b250a5c0a5e052f81d181d760f6602e40157813f44ed74219021c81e1eaa2c40254ed411dea4fda76842f5c17e40f0f6767cc69949fa3bd9125126380c7c8f2f431001379135c27e89a968aee272e210c89cd40401423c33acd0878087a021f13aec9c6a39ee17e44905266a93ad017368c060535ccd3860d294d8200a11e10b78c7dd445d011789d08897a05f91393d2d124905274823158177c495942e702e6d18340a7f0322227fc9bc88729439521b701b760e4b07038396c17ac84c202752273d196618aa18f4bf76030f12565177609ff05cda301809580a6b05dd28030275538d4757c321d3caa49550f22a19190d008b47033802dcd0d6c0b160afd066e4338a339919bc06720673835ac1b540d6a8fcd08ef4643a7e8c0cc02c0408f908729c830c3f0310089380b788c87461f818800c8c8b8645af018202f082dce13fe6bb29c928bf2081921c810db80dcb13b9938d41e2f33a218f6863e462d8188271fc5a242d160c7b431f259fd187e8326080284786721a10f010f4048492114e0d2720338d478bd385671b416f192b20b864360a361919bc067206cf836aa3c1538a647cca63c807012540b448531919fe8cde03608369c3d3244540b45967f8200a11e11174045e0757aa63c8070125414e0a5a24298c89be067fa1d6119bc161a028481b0409d29e993fd10a4f247ca3abd531e125414e0a26f82e881d620802847866d8a22e81176045e045f0241811f6144d26359241413fe0b6a04c52262d7f463f34025602e6d0bd40bcf02f482a5d0a98cdb926f221ca51cac872c66eda1b701b7c06e2055781c681c7406e80902a167115962caa18568c2e4293040191ccc86dc07030396829f813a60e52872a472b2395d0e5886dc06dd836f80dc006e20707038a80e340e6607038389c1cb60e3a038501ba0200c4dc1055d253f009d28a4b11670b6a02ce22ca940e42abe42b5228581156295e15640c2b4395236ec1c0e0e3e0b0887dec274c11e10c88cda942d0931ac8fec490504ff9e16823c219118fea8b3e059f816809ab24d9a47132389d0db80dbb039001bd813fefc6a13fe4d87436e0372c1bd6070c0394826299ab49534452b030bd9b181d60152f0401429b02acc1054885b240b040145b501c680e404d634535814d81736c806041522a1853b8854c46f7237bd1b7c06e006e7039581c76059c66b522acc11669205452b02168185c85e6165504014617a30ad14ac05e604592216859541005156c8ab74603011181736c806041522a1854bc37adf8d436dd1b7486e1436e036ec0dc40deb0713038ac1c8e09ff04c5b20249a542e6e08f086446675a2cf8167e05a002d081d301d94048103e1229a89a528bf20439134e913ff20929a7086dc9a6b0deb038610d7454bc38a80e404d2a05cda3018156c8e276420a36ec0a50072a65150a7f900f0f1766849345d2354912506dba1b850db806e2256301c301c4c0e32072381f190a948ab653eb11838200b341d206487204723a1b700dc4070c071301b84152cb2ab04152150a68442ccc958c1f1a0802cac603e3245251666070c470d2773447e406dc06dd836dc0e3407200713838cc65560b0a44152150823e685924eb1a216814ac22ca4fce88a70b7d8db7a6691339899ce0eaf8fbb087298c30401423c210f010f4043e073da1d2114d40bf22669a30180c0849050afb02e6d14fe056a47152cc50715c81d02ae4100508f0cc7445eb932c90878087a021f01d21206485f1153e029a80e408721436e036ec1b960e26071b01ce00ab88c0b0fc7239f9197408af421901524151c4ac6264787498200a11e10c889032553e01c810e4287224723a5c180db80dbb06df01b881b960e32071b01cd00dc22b6f445d022ec117c07604535131850a920a8e0585b2b18169e0762432922c9d198e164a11de85bc44df086c043c2aa701f4c864f033ec86720477211d9170c8a0e06850351c119c1715451fa4f3054c40d2642490339c08f886d2024419eb8a2692b1898da4c6f03b029da9e4101d894ed41d21527a1d261bd693f56bad0fff2630a3ad81dcc07a107a701ea51eaca7620c888fff2616a17240b940b9605fb02fdc1d340ecf077d01f510c903f05463b9313915ae0ae623bf0f7aa62203de98d16c7f715e18548517ae0bf224e392aa078d530c80c2c85260294029590d74321d18f6bdf31efa2367d41a88672066f028b8143e06d810422f90c32341ca50e5886dc037101ba25744100508f08fff25ce22098104e08ba045d81178117c0e72075581da50ed8081b047d81d8115ce4bdb65eeb2fa513f40bf20757a29a82064aa7c05f5017c40e408721439121b701b760dbe06e581bc81c0c0e32039b038d80e684bf74527822cd0c88cac603b122ccc41760b0b432921568217656aa0c88cac603b122ccc7e3c0b0b4329242ec2b548c0b02ad012b811668a4b139f144d04fd12f9513ff2f8a1d5e914925630762853502a5d91d64905053f9399875f31fde5ed4ebf076dd1e65958c0eaf45f90546813fe098b44c522578975c0eb344b912f1114ac4bc5436e038180e520c2f4e790fc793e5c1c818fdd2edd0db80720073302e6d2760152842ed01ca940d40dbb0459a372822541b901b9607290459a1129133e09560e7923368fbe4317811ae04ac02548f54119bc06cc06cf8a1d918f6bf760653125652bec0bbb0ad522e6d27ee9f2e1ffe4b91473b03a281d3c87511ebe231dc8dae8ad7057348e98200a11e11ffe4afc03ec03bf81dfe07b607c3b2c0d18ee4b0525a6a29a863e84b51078da8114551a0a97454d32d7896b28a4f0290813f841301fa542a0029fc227e082a46e5a1b9909888446036e036ec1bac06ec03788379c1b8c0e27025e22119114e046405830242d2c3ecaae1bd68dee436e036f81b9d2ba240f82098089f898b98fc21b701bd6098b6454898a87ff813f0958c490f1f1f0fff07bdb1fdc8d888589103e12d0d958c0fff04ff8f1b87ff92b181e36a0651546913801316898a48e132c847e3484ac04ab812a41b6e86de46dfa2e6d0db80dbe0370029fc0dc80dcb07030376c0e040a974abc0272c0b080b070459a8db4274c25c809704b1a45cda24ec1274095a47b5047849d80779d12e40db746dfa2e6d0db806e005db8177012b406e406e5838c80e3008b342bb01129091c0917161f0ad702b948e487ff92bf87d941404166e32668d5b0b372355bbf0a57711e4095ee4af645cd46c982e63f0094ec21e111ddecad75601814040bf00b377a7b0c772574a12780ee8078153b1055e95cb0db703761df582b6477ea53e92adc95ae0570256e22a7c8fee4ac9078f46d7a56c83c788fba1e2209f84ad195930401425081288128c09470783490ba02112b188fba8f8a43e4a826016660a7e55174abd47bf31b117e784aa94f4ca1b050d888cde0675033fc0ce8f4528dae8401425081288128c094792170401452f0297c17340f7202e403c3d09f80570254fa2f5c954e8a9f23623271c24a8ab460f5cc98e0797b262409bc0f26649c049510dd52a600f5ca1bd452b0291814960a4f41e30478432222a7c8d88a3bd43862386d0db80dbe0376039981b9c0e560abc0401811648c2e49f2022980c1c0f2f4485a194909bc0486065307ff9ebb4100508f0864464f2015c094b2852e029803dc81ebc8bf211dea1c311c348e1b436e036ec1b7c06ec0733038cc1b9c0e560abc04018116688b24617230bd114c060e0485a1949091c0917032c0b0f832232820415ec2fa103e08144186e061c061d030ec17140b8f064783df91f14c37342c482fc87e804a4344ff812a44c5c27fc94788a560abc230bd0dd886dc4f97040144c5a4375946c883e24d54a22a51482a5d0a9885840b0c214980a140c2f55fa23039114c0e4e4aa908b28eb0236dd0db80dcb13e5822c9159c30ae0802847845b50103014de083e0210022cd1b9686e6436e036ec1bac0de70705038cc1c7c0e4e025e22c3d181c0b574617a23e8148e047113df0401423c2128409440947078303bbd17e404c446f5a1bd91bdc86f8436e036ec1b7c06e20376039981c0e0dce072b038782af010060459a22c9185c88a605670242d152e854c448d8245c160e275a08028ae624efa1284094526160802c9cf24eaa14b814bc053007b903d791ebe8bf2875147f547c521f2585f40bf2059991c382c492659172e0f8a504c10be8759449839379066e4338a19d119bc067206750367c1b5406c47ef105260294218c8200a29a817e40a9742a0020a9088c499d0fd2a372d0dcc86dc06dd837580dd806f10713926a0eb044f91148e560208f085280290813f8185c847202b202b380acc0ab7424d1451852b055e1185c86ec456701b701b9622be0802a7df42970297817e40a9750dea295949fc307c114e3ac84acb12424ff04302c08902053108a95e8a4c1827fc4c3411e11bd68dee436e036f80dd80dce0abc212d9028818590a4c052892c70b9b4314812b017d6575608028fff020a012840944094703ab03bdc0efc0eff47831242d0ee2c96204c3250a44f7429590c641005082804a1025102518128e07562485a13f83b8c16f11ffe0b864a4f85ee86d3a1b5919bc0cea067f81a19525c2dcd1af68cde1085a287cb1fc16f1190ebf76431001740173c062c02bf22c5816e68d7b435f233780ce00da706d781919141c195a11de85bc4643a19b919be8671433a2a63c19bc06700339033a80d440d7b03660367c0d780daa036207a64447e063e463da2e1955ae0c570f878c47a486872083372337d0ce2b26b066f019c00ce406a206b9835ec0d780d0a06d53b70853f02ccc54b41b7016664ff67dd83b7a91d613124242401a15cc2773500b9e7d839021c890db80dbe039481cd0200c773e91b21e1a12f52172153e478c8efd477e0ebd0ae61f8ca291c0a4c0528052b040192ad807344735a36f80dc406de06ef1df586f5a4fd54a24100111de880f047b91df874743ffc1dfc0f9b07d391dec7bdc39dc1d0c0e8b074b83a6c91883a3e08f08644642e22428140c0a07028201dc80f440f4f07ab823f80900064a064d11e7d18ee066a2462a21ca461c3d1d16651dfa52e60c7702b71225d1b6e8dba4370a1b701b7606e20374838180e18071c072d0375c1c160e5e0723881b8915048ab429b027fe43042da82c382a5e0bd44e6215dc0a6a235002a5d1e94853a02a00cab508e20672035a015d08ff60f37427f027bd0bd031ce17e409ff243fa14d8911c8720436e037ac12ae262e08029aec44ab81bd91b760e070713838f81cb609cf427421078119614fc0b088abb8200b21f04154302caf0d173490e41aec4eb001c81152e86dc0374838181cb521821bd686f646f7a1b701b7606e0039001ba81c0e0724072d838ec90c00a974b13a2a1817368c0654750a6b0535018a808cc13a608f0864453efa2cf8167e05a002d081de80f6207cc03e8012048d648c77033511ff0288c47fd42b8827fc10e404016412120c49072082a5955238991c4e86dc06dd838a80e4006f6070d11538200a10300a800a97470d320191b760c06424504014535814d8105485400228815a51c548e2b436e036ec1bd6072165290b6a06dba36e90dc286dc06dd81b881bd6070c071301c701bae0e3607238262d1314c80905cdaa77012e405e902f5011c0152e854c4595029a82ce430180bb82ada183415a20802870c470f21b700dc40db7039001be0652820aa8ecc3dde18eea5c6655a88d70339035c887dc27ce3edc536d5f44a4084fbc8a470293014a014ac10064ab601cd11cd68dbe037101b781bbca40e7a7c18fa8fc88c5e22ef05bc4643afdd90c4005d0062d0412c2bf4a76d54f8fc5e13f409f604fb91b341ffe47c807d923d6c0f0807a04b16a3eb80f740edb07d301f688d62326604393f8287ff91ee40fb00769077f81ea80f6c07ce03ea01e791e36b26009d2021c87f14fe42080286445d7e2128409440947077383bdc0efc0f0603b8a3b79138e05f804c3a37ad0dec86dc06dd838281ccc0e0723d001949144ea052142c804275f83d6e1d14075c03ba01e840f711b1208b40e72075583ad80ec80ed78d893afc1db50fff8da13afc1ee70fff024f03bf975f83c1e1ffe049e073b83aac0ee4077403bd03be81dfc878153b30c87431f231ed187ea7328ef68e760755476387ff91d981d3c0768236f0550c29f22889155a91a352a02bf6c1956aaa681af686be4339033780ce00d7206c7c75ca3b1221cc1ce646de8e9546ee44bd0271c8e28475543a8c74a833d0341c0d5006ae06798355c1b5f1d368ea68e728e954751474d474aa3a7a3a2a3a551d311d2d1d2a8e651c56655887420aa1853e451122ab52346a54057ed832ad46bda1af90ce40cde0338035c81b1e067a068381aa00d5c0cf306ab836bc8e6409fa8e2b0b4604fd07a458da8c72445ad0a7b9187e3f655198828b8141e354a19feb8c08200223bd0a9c35931a830205d084c084a0475a118408f8888602d70155115e62c6e560ca92e080088ef422d022d8116e045c03ad01d701d8e0766076b0101817e409fa237d01d8511d686814339035f815bc242b05bba44b4168c23be1d7f0c874475a33fd0d02a871066f019c81a9c0d6f06d3835f87af4e34e8dbac6e0237291b7908b4075a03ae03b1c0ecca7661ce40742074503a581d34a7660ea20ed61fc8c68d875783c681e2e0f1e03c303c3d4ecd011d224aa76a561016f2168c3f1b5f870b7799560e7a877301ea575f83d6a08028fff02088fc0874fcebf03dd4cab078b4ebf03e94ebf07d9cebf03eb419aa346c2b9c8d808432808f3ad2202307969e5783ffc0fb00e9f03db03e3d09380b362357a14a97cb43bdc0f9cbafc1f4d3afc04e38f1f9db5a2bb9e45c21c88d54c6a940373bd376d70e66439a239ad0db80dbe03710372c0dbc0dde76010b3323f3040147ff81050094204a204a301cf01dce077e077fa3c18081c05c6077921e1158060ede4280bd09863b82cc81ffe402e226a01f600ed20eff03d501ed80f9c07d407c7aaa688ba689ba02950148814940a4e04e301384137e3260479523ccd0938405a134523e1d8088061e0599829f815be45d862ed219c819ee0d0a034a034cc1a8e06a90356035e81afc0daa036c015388ca88bd70f4cb180d0d828432066f28c88477a16f1190e8fff1f4c918a519bc066e1da40a9c008ec88ee552baa3255470aa53046708441117e1f9e0348a4ead0b9c23161fbb27c880ba40c3e04cb01e791976067004878315815569f644cc4233e83e92895e0415856890db8665a0b788c87432223ffc0cf80cff034801b301b3e28c8463da219c18ac3d7e145281e790c8cbe6a4623a32e80b440b4b02e702ea8118e097e4475a2578119c15a244f921b701c168726039b036ec0c0c0e6727630c8742a6238691b760de60703838cc8bda866e433a2337819d40d9f036207a6418f6a8a503232f9a9197405a213f724568477aed2054e0047644772a321117e1f9e066f0275d147e86c1048787a645192847c42e709d15105612ba0ce23b4843c314f914658a2243d323b4854af0adf8b8d040146db8392c1054897317ad070c470f21b700dc40db7039001be1f8d412700c888fff053f113ec1e36c5604219021bc10d611aa5d86836dd1b7486de46dfa1b8580b406dc06dd836f80dc006e207c3a372c1bbe0e06038401c301c6407260715838d80e500ddb038881cd00e040e47059982a788ad42a70023b223b9119c08bf22be24f300ca48a160314116080a948a6e05cda1798164e859442c102d98159e23da422c222380c0c19964294288182a402f2c8ae48b9b44fd81760a3c419110ad0856a556482d981154065251ed228580b52a1060c8893cc05e5819490c20aa65050b018a21ee411e11ffe04de04df03ccd1e5488a7022c215a5111cf2021ffe45374527814a08ab4405a1f0f0b33227ba19111ffe41561fd6914490db80dcb038601c980e6c2a93445922a590dbc845104538229814dc0a6f06df03ccd47b48b9b51f181c440e6804de05e581818153c268a55648187a017c19111ffe405a07c3a2ccc82ac44f7628921b700dc80dcb0379038180e180a964537029bc17368bcb2282a36e90dbc8dbb06df038ac1bb60711039a055e0153c08b351f18ab24089484ae0329218a0aa7c36dc0dd80e1f1d8022a781b9c8dbe070d82a5914dc0a6f05cda2f2e241410053c30882a46ed21bb908a20dbb0370038ac0e244fba10e444f24599913c047e4296b438621b701b6efc7289e009ff89df2065551b04014e6511380152ec4e205cda81f01314898b44b98108810549452848b05dc103e098b8200a1c311c368e1e436e036f80dc40db70376037380df015782a59064442721118d0b940b9605fb02fdc0bf80bfa064f819401d9e05c407c7227e888fe849c0573829f8894444bd059990be854b421bc10d6087208d523c691b6e8dba436e036ec1bee07290715818590ad0856a4293014a016cc08a7045508f691e6489a70465013784d14861e332d449d48d5215201b6e90d52a430b3305379120517e40f1a423c312090db80dcb0379038180e5206164294029587f5a08b24459a8f8c0ad0893204538fcc82aca2bf44799301b8aa7c6708200c5485276a15321f0c849c0573829f888d0c05a078d221c808028bf20a90b0a2d0e54872c436e036ec0dc406ec070b81ba02af00a73441f88b3a02d03c6910e40bf21f830a978200b0dcd0a5c0a5e052f814c017340ebb07a303d981ee4081f02e403d7d0939114e2a70321e0ae043b245eb90f2108640bf202a483c3d2c5a405a07af30f6c886a893b022b055e10dd88dda436e036ec1c64071e0715843b50ad488bf060f823b91e5e84de54e10400432230ffd1b3e86d04368a1b491b4c8cde0338019c819ce0cea03370341c19f40d7e06930341811dc8476445f8233888124410436e01c681ccc0b2742c92331c0b58065245b9a18a03e92c3ec3d2708ef471901c78161690ed42d101219f29c40190c240e664733a1b701b760e32071582c2d580a15a218f6863e462b0187887e2aa70426f10fb11e5e900643090229c1cceab9f0ad508ee423b222fc119c19c3161d04de04df03cbd1e4c88a7060f814240ad48e2a4715a1b701b760e060384037680e0027f014af052104fd81e7140502a4a031f2a8fd09bc0f2f44538307c0ad487164717236f80dc40dea06ff025ddfd2d0f0c1ebc8bf20787a13f202d411e116660a964386238691c3686dc06dd836f80dd80e3306e7055e0116488b344530a04c485d0eac1e1e84fc202d03d79166643a65397439c07af221c8152e8b330386238691c3686dc06dd836f81ccc0e33072b04019fd3c11e10c888aee043902a5d0e188e1a470da38790db80dbb06df01b880dd80de707330381c1cb60dce0384839580df015780803022c911668c2e4617a4f90114c060e0a7e0242d0ca4850c048b827fc21ba8a57425e213c8274c100515ce424321aba12840944040e02e303bc91dbc8bf20439013110dec86f846dd81b881c2e0e1e08efa2ccc14e657e213fe75821bd6072904c5a30bd09529f2e08f08644613d10c85167e05a002d081f440902064c03e323c5d288c0a7e024e027e810e443344599871d04bfea3f213e921c311c3c86dc0371037580e34072e15cf21be00b24c2d104f590dd8200a1f0985168b46036e036dc1bac0e2a038d01c800e5c42ae214d020a91736c29d427f011c00c742caa86388872078f01e18224a949e08028644617c23278171e07c9478f2814440f80a7e024e027e817e442fa08efa2a5d16660f8a6145a2d180db80db706f38387c1c540a9e2157020a90844098b4262214a009fc13e40979070c59548e1b8200a11e10c88c04745038282811fc0480064d03d290f0c849c04fd029f817e442c8459988fc84fa49c74122981c311c348e1e436e036ec0dc40dd6038d01c800e5c0dca037c10b441316919048c28295851ba90e2149e0528027f022c9185c8451060d02b3c08e0fc1e080287a445a310a2d0db80db706f3837ec1c3e0e2a0390080a4153c429a05cdb0ab81054853804ad10a75152e84fe070f212f00dc406f8098904004423811440ad285ac05b9a35ed0d7c94ce466f019c00cdc0d67035b0205d22ee04626c69053804ad050c854bc16f117760c1a02b4216b016e68d7b435f233780ce00d67036081ad822ee3f83170d040146e5837ac0e180729054bb0a041316842202ee42458200a293c0a5008b34617a20fc17670916080284784241024180ed8081b047d81d891d5e8a7e05f9021c82a3423be2127309890db8070c039482a5d176605dc0617a14a04c5c191116d407200733040182a50915e0a0301ca9152e865246dd82ecc176c05dc071f039b8131685aa0292065ca122a1b700e400e660803054a122bc072a539a8a97870b01c31a02c100508f0864444bd013f0808441e2445d022ec08bc08be0241024180ed8081b047d81d890938405a03b022ccc14fc4212436e038181c64071e2100843b527f6bfa00537017c420648a9e0390a1c891b760dbe0715838d81cbc07340593a1649557c8cc71f8f227ec31d419110e340720073302c9d0b2490320a9423158198e05ac03952f5380ca48dbb05b9a18a192dc1bc81c0c0e32038f01c980e5210ed42a4029b883e285280292073c8185e84ae143c09d685b50fc782bec141045ab830ad0a4c15df4b1da1619133e061e100ba229c7afe3aca0c88c154461b8187018740c3b03270327817140c8f03e4a127080b40f8a4599829f8837e886f0435846a91b6e8dba436e036ec1c0c0dd7071b01645164e8b6611ed211c10a1408ca04fd96188200a11e1830a418702c8a2c9d0b580b6620cca1b701b6e06ec06fd8242d525284860285023280dcc8dbb0703838cc13ac96184587216190844052104fd8168810548f3f45b9a21781af6bfa5066f09b743cd410051b9606f2070301c300e4c07290459222cd152c84510567820fc47c623da4ced212b80a50553e0e34bfab1c6d040145230292c149e15784376237691bb686ee436e036ec1b7c06e00379038180e1806fe0715838d80dbc07120b0c213a1152c8b27454f022fc0842218f4467023ad105484c9067fa114411be085e066f015a91e7ebfa5069381a60181e079a426301378f67c1c89399101b6080284784322303f5167c0b3f02d0016840902064c03e32127014fc4112202d01f09166641344819217c40e4087214723a1b701b7606e20386038d81cbc06e1054b259188b04100523be942f0386238691c368798436e036ec1b7c04de1345236dc1c54071a03900ae791c0e0dce030f015a123e6859244fd85908183404f4041522e6d12b604e842752292c083c22ce086411aa4892836dd1b7486dc06dd838c81c560568460f81e6109bc268a55380a69c0c3c08ee43e1222fc1666161a81a0843208d5244941b6e8dba4370a1b701b7606e2070301c300e5206fe072390391147610c04683a342919bc067203480367c1b0ca5324a4e8478432222818140e0504050503d298114a9cb5014829b81e5c8b9b426f09a291834061e0617214a0b0ac11e10c88849c2045b011d140c0a070282028281e948b33053f1022514ac0a4f2057871d023beb2930617230bd0e188e1a4797230680db80dbb026f09a290e400e07030f04f705cdc100517ae1032439021c851c8e86dc06dd81b881c0c070c06e381bf80dc20a965014829bc1e5c882a426f09a2908a2061e0b0aa13a509d09254445f812900cdc8cde067f81a4011d6897e44671ffca023b01683d24100508f086446023a28180a080a7e1fd002a7880d007a46036840c823f2a3f2121c2914c1c3488b246dd81144114e0e07041523cb92c4484de030f268a83902391d0db806e20370aa9385a30a63c807012540a670531916e6aa7042d6013781e5c88a7060f8509ca17c2d18531e4038092a053192d120cff4340233780ce00d67036081ad822ee1e991fc1831ed0c7c8c3f449d3fa84a4f3bef081929da82b60fcc1557c1005094204a204a30251c0eac0ee7077b83c180938fbb2190e8d0a4343219c819d43df45282af5090dac54da5104194a0802847847ff810440824043c043d021ec087c0907024201d381d3e8ea6040d011f80e92abf805738805c093809fa1ffe22ccc0e908b462005048151b9686e8436e01b880e400e660396040c8889c10c80a9205460a6702dcd0b5805694715238ad0db80dbb039481c841cce444e7f7e84320439039ed478c045845230292c149e3ff05fe289094fe041d2114fc3fc51538023b908ec88bf04670ff745564329314e5a1d0114dc268a430f066d00e521cf2332d0bd70819217c40a903e99156421c810e428cde036e036ec0cdc0e32038f01bd00dfc0e0b07158a0c821daa02902b4a1d050b209fea09bc09be03a0239f9652694402065120546e5a1b991b9c86e8436e036ec1b7c06e203900385c1c36072c081902a69185e91f905d98a738715238ad0db80dbb06dd2a93995c903295a0a51a0617c307cfe2c292c274c262d131484ac28670e1f4388a1b701b7c070c03912a9b8200a1c811c8e86dc0371037ac0dc2098a5931098b827e3f758200a26291316b1fb425c0255c801437ad1bdc86dc06df036dc0dd80dce760106207b0115251f9a237ad1bdc86dc06df036dc1ccc0e56153b9105863daab5c31f4ac382de4fcf02180fcfa0b788d6b06bd8367c7ebe2dce1b0c90127ea30da7436b2337819d40d7b034304300a80c16f1190e8c7a431f22ef80c58c9a618f4863e45df02c5853e42e1a190e8d7e06d501b6016e68b5b032328cc409523cae11de8c874360a361919bc067206bd8367c1b540b7342d702d6c08f886464507830fc7e0231ea1c0cbf0d1c0f1ef00f4cbd5e868521a190ce40cea06c3094157be886d655af10dd58fc898b8200a20f82574321d168c3f0848602341d1a148686466f019c819d40d7b1282af7d17a8486d602dc230fc0cbc44a6142c062809d306ec76010b4653df2a8d35d91ea4152f9e7e94c8a5c18206487204723a1b700dc40dcb0370ab6f8a348d7e836e036ec1b6e06ec037329298597bd79831d059489da95219d7e0fae83222198946f4ebf03aa42d1df7fcebf03ed410010b788d4a06b5835ec1b5c291b45b9a1959162c057e457fa20dc174c055014cf078456018140017def4f67dd405707dbb0ccf0335028cc146c0a3a028f01e11277a0bef1ef1a2cdc1dde9254502d3ded4523814980a502c034803213f01ccc8e67436e036ec1c0c06fe07058fa7c7d8c22c1540b82a7c46c88770534521879ede416f17d6e8c5604f701dc518b4062e1f498fa647d068b86461f08c310c7c94fe24a908ef5ea70f7cc7be88672068501aa41abe0d76036c07b1d0ad83e08454d8f8a416e68b5a05af811f17c868cde06cf831e90c3c13a2137c04de076fa1dc14444861143bd06c143622337819d40674092a1fc48f4ca17b00d8286c24362233780ce00cea067f836780ce812541563011d918ce84687ca53e6f5f3d816f17cbe12540f4c8832446182e1a0cdc867154c7833780ce406a206b9835ec1a140daa0f63a15b0fa04f9a919bc066e1127249511864321d0d200d7b06cf82dcd0cbc064646d5219c80ce2125452990c874360a361953f88cde0339015b01ae60d7b0685036a87bf658a622342dce11de9e9942f601b091b0c86c44338019c819d40d9e0685019d018ce847c492a26eb8200216f10cdc067e0360849503d320c7b436821b491b4caa4a03380339c19d40d1b06930341811dc8476446da213c12fe9559461f02e9c8bc410010b788c8745b58195019560c7a46cfa1b410da48da6466f019c019ce0cea033701b0419f40d8a06930341824a81e990fa4a23b9106c15b9041b82eb812fe8b8642f1017905634321d0c8c8b5e05b9af7ec3d320c7b46cfa369919bc0cea033703419efac1b050d888cde0675033fc0ce8125442270d867a930da746d5233780ce40d9f06c33d4882af0f631153e22eb03b8213787bba8c7705f78f7880a00f4f6166e0b360777a3bc9721ae12a0f0884fc11b229a290c3c3dbc5ee50321d13f60771492a228680cdca98f09dea3378195406cc06cfa8768643a27ec0ee29254450d031680ce293bd4339032a95e9c16f1190e8c5b031619408643a495110ce066e466fa19c50ce8a98f066f019c00ce40cea033e033fc1a3406900351035ec1b3e0dae035e036781b5406c40f4c831ed18ac3d7e156b81dc57b2e06464633a30f8514a04b10254097e8477a321d0cbc1a3f45b9a282c091204e84463838195ce423ae0eeca2ba1ec381e1109f8f60618ee0bef15b703b7d7172843275a122bd0f0905320afd04de4d1505bc5ebc0c8787ff8f4fc74f454085bbc2d19eac418b818b4ab4e11debd62466f033fc558c8866092a2337d0ce28ce64338019c819ce0d4f035c034281ad4047c42ba011a5c69c19b80d8212540f4caa518aa1890a52a028c7b46bda42f156bc2ddd1af68d7e466f019c80d8206d10f4ca9ef834d01a71bac435ed1afc8cde033901b040da21e9918f70b7346bda33781ade224e163f05bc46c30a5fd282cebf0753caa0c63dc31dc0ae03d011e900f4dd1cecf2be795e8401420a01278094204a204a30251c0e780eaa03ab03b981dd40ef6077d81e08081c05c61e848261c09380ef25e8e0ede8322237ad1bdcb1bd1bdf09f71e890f46075763bbe7a2684321d690f26476fc4951525caf75589c1911148c0a4b0abc283400dd886dc03948397cea94162479623cfc1ddf0644472b01cd0185c9d99185f3caf42cc02cb81ddebcb11de5049c02cc02fbc166c3cb704c383b7913ee0ae71e60a10c824a8866e466fa19c519ccb26b466f019c00ce40ce706b5835ec1a2e0d3a0685036a81a6e0d6a089d045dc798a07765e6c2397d35c4f33a11de8c8643212187818ac139e4f7e011f13f4604683d8707314399236f80dc00dce072b01c381166abed185f0a9f053f0477d4e6cc70a0c88bad2076fa142456da8c0b0605029f8280c2b6c0ca50deb46f7a1b700dc00e660399142182cd0f2b80938ebf20802849e025081288128e0e76075503b981dd40ef6077d81e080b8c049c05f78423c792a04e404c383b79792c8c4f1589a142538f4f24c76fc37ad75c837be75a484320573830bd5626ae6e4399241008a4c3ffc75f80e9e03b403bf81ed607b61df821401e3fc29a815b6a72e16cc242e78040fff059703e3d78a811aa1e348f1781e54bc1b1d6903c6d64cc326755e7a26ec1cbe87324799a1b700dc00720752d0a460525855e141a006ec46eda1b701b7c0e5f03910af7d48ecf15c579e8e5f436e01c80189e325d78ab0bf3062781425e2841b8552ba86e20723abdf8200a11e1780aabdf45f301c810e42872247232efbd0db80dbb06df01b80151e0a8b06e5838180e100e32072f81cd81b8e06f407078376c0e6807021e140295d0c80a7f913f987ef50a2c84ba04658126027be043110550401423c2191114ae8a2a028a0194912168c4a04470474d115cb2bc212504321e02a2fcc57be85f6039021c891c8c8e47436e036f80dc006e206e581bc81c0c0e5f06ed81cd00e0406e11debaee794aa89de415bea5ae1ffe09ba052701384138c326047952e2e508640b2e07c7abbd02208295515e7a397d0db807205dbf3bd277cd072043912391d0db80dbe03710372c1bb606e1579b3bd449d222fcc57be872043912391d0db80dbe03710372c1bb606e102800ef5915beaf361ffe37cb1e550500056f9d1d82190eea877683bc4056f83ffc3a1e86715444819c81ef6b2ad18fa045247c7c3ffc2748abdf492a21c810e448e47544481b701b7c06e207bda15c81b960ddb0370abcb856b8eec5768caf7e47e43bae4527abca88820a554503e96f9376f0fff04dd029387690866e466fa19c519bc06700339019f019fe0d2b035101ac01ae60d7b0366036b80d780d0a06d5044e864c0897a04fb8219c5ad204e104df83ca91e66bb704e8ea23bd1ffe2bdf42fb01c810e448e46436e036f80dc006f207030397c0e68070215ac2474408f888c70627823ad0c80846916b80f8f944482ddd58000a3f428311e387ff83e1d0b303b4744dd0ed257690866e466fa19c564d68cde0338019c81a1c06a20358035ec1a2e0d0a06d5044e864c088ef47ff827dc09c20f2a42af02b69168c350a05b9a7f7023e43ffdd7fc495193041401d9ec1c810e448e47436e036f80dc40dcb06ed81b8540fc3ffc763c3b2e078da4e9015be320a546e01b701b6e06ec0f0c281f01b9c9f03753109f71d8503ffc764c8ad71d938eaec7c7ca54c8c343ffc51f6326b1c7303e3d52a60a7e056f854c82190ec6557be8e47437119a487ff8ec5810e43c6e1ffe09f70a6c846a970940db7436f21b8521943e3e10de093b049d299c95efa1c810e448e47436e036f80dc40dcb06ed81b8415be786264c0b8b902708f2a8200a336c7572852c0297029781d14075c075d81dd00f420f4603d903d980f680f6a03dc03dc8103c081f02e40eb4409c8057075c106dc0370039980e64a47675ba0f0f42fc31c485f78140063848b371d6982cac1ebc8f5f59358a3edc7342cd98e1426f9c5cc2b5dd634eb2841d28e6b5090a1b881bbc55e2436a893a423b20fc4523212b85f78c71913ee04e402800c70916560b36059b83d7d1ebcb90d0a6cb84a83222eab917ec0bf7064f819400e9c0ecf05f78afe8578630aa08f0864445f78e3c916740b3e059f816800b420651074b01d301d8e0eca03bd03d2c0f6207cc03e801f4409020649752b098b53f1098a86f7a7e7827202b9c574c04015d140e88d15dc0500148a8e8ac0f8cb84a078ba21c8397e3a6444fb03ce9226495250f1b037ad0dec8dee437c230b9185e86dc06dd836f80dc40df2037e0381c1c2e0e4e06e70387873c630d205cda303918360bce02548142409900a9756df84d18200223bd190e8fff0a67079543c8aa91b467fa1a010d028cde0338019c81a0e0d1606b78369c1a1e06b606d781ac874820ada45a30b05016e68f2742d702d6c4d34847c4323232a85080e54211de8c8745ad0a0f016e68f7742d202d1c6be29ee01c9a011f10c8c8896055f02c7d1134063003cc23ce90a2404b673350b360ebe046a9d10410c874363a1c078bae8880a00c2f6721a07c648efa29f80e1886dc5e670501672b0b36059b81f190f84b90d078ba1404397e39f619358a3ec741a39341ca488eb851d027d81e749e36089925494185c8c2f46f5a37b90df086dc06df01b881b9c0e1e1cf183ddd168c35301ac98ac306a941e6273aa89f6079d278d8226495250617230bd0dec8dee437c236ec1b7c06e20703837381c3c0c1a18690b9b8200a301817368c6e05e782f38152e85360559820a9240a88b3442d02918ad14e60c1eee9ee00793ae664739639340475ae70516dee60a08008401445f820b8102e884704152255c0a6c0446520d04004200a23bd190e8fff067fa1a010d028cde0338019c81a0e0d1606d38343c0d640d7e056d22d6816e685a41af8a2d1c08f88896021202afc6808064644938205d512a87984415818c010548f3a425c014485120437611de8fff03372337d0ce28cde0338019c80d600d7b068b834281b540ada489d02d6816e685a41af8a11f108d209276dcb0b4672ed08ef4519844e916dc0da7436b2337819d40cff1b7581a18322c23ae72da8a33051b01478227493bd06d3ae4d0729273a2080088ef4643ae498726839490475a33fd0d008681466f019c00ce40d0706d38343c0d6c0daf06bf02dcd0b5c0b5b134d211f10c8c8caa1a850a1001e4e88174254814243c6c084704c5a4f90808c10010802882e040ba211c3c6c082a4617230bd12ae0c1a0ae80262d2b940b9b46f721be11b7c06e206e70387986941001080288d6046b8205d1e74882b0415212e00a800451086ea15a5231237ae11de8c874337219c519bc06720677833fc1a1c0d6b06bd836b81a140daa05b9a16b816b6269a423e21919195404611420023ad11ac10d211de8fff04fb8219824a8866e466fa19c564d68cde0338019c819fe0d0e0358035ac1af60d170685036a8227436fa056d22d1816e685ae1af3360d83222e361186e061c064f03a980ed80b8a064782b7871c8050018ff09f7092a1e45872fa1cc10e6286dc06dd836f81b6e06ec0727037381cac2bf6575b33de1c68211681ce6075a57a105bc42c729b5858dce33110e60e7203a12bd09c6423a5c0ec807a657a138c4428103a181d6caf42717a8e77075581dc95e8423bd08f884693ff737c71c5c22cb8238adfee0992bf0608f0864447ff8dfe570f68a060282028281d0e0eb703d103d3c1eae0f4a54340e12809c80ae703c32140410e437570a67079543c8aa91b467fa1a010d028cde0338019c81a0e0d1606d381ad81b5e06b21c4482b69168c2c141beaa1e494d34861e025495d58643a2d68507837d547a3acf996be28b4713da0c2d1157e0646428c0dca4b1fccd9815bc3876474d83b394ed4e17453b48eba03b12a1a0709404e40757a140410e4386a44fb313487ff853383caa1e45548da1a050ce406b202af0546815b4898b560a3625874581d2557f028681c25039ed0a020872189aa372d1b9c86e8503521b701b7c06e20390037b80e58438a13ee16ad0a67079543c8aa91b467fa1a010d028cde0338019c819dc067a0683834581a3c06c106d381b6819e60d0f068d836bc0d6404004477a16f1190e8fff1c0982b6916b40b735af8a2d1c0b480abe055f8191908f885101447a317c538c889a0226018c0170c8aef040ba25ac094c1660546604448200223bd0b788c8745a3015b0582837d542d702d6c08f8864645078a0fc50800b86440ba12a011ac0967029e0597d085484de113d074907a52bd09bfa0dfc51d360ece07a7abd083a903b5c1eaeaf42080284785bf3a22e8117c0482047d81d8109c80ae738bf37ca1befa25e8138e0ae714ed2cbbd166e1d226fba0e7b57a104e41bed23a2d5e842b9c53b48748459b81401be6ca1a016e68d7b46bf233780ce4066e0683aab08f46039f9137cb91e1d0e07a44272379f823c21911086435b9456b8dc81140c0504074383adc0f440f4f07ab83d29165c379003c3227dc10cc0867092a219b919be86714272033780ce00672067f834380d600d6b06bd833d81a2e0d0a06d5044e86f3a07a4459b814013ee4de5c16e6b5d045a30d7c5157c864a1ffe0b5a02d702dac3db80ada5b0610198200225e80a0209c70e5f8ce55166e07a45bab8dd5916b405ae05ad82dac6ef28cde0677835ac6e50884a047302c5c6c6810d211de8c87468381a680d380da7023e2191908c20a0f1ba0010011ffe08eb434021a050d04867003390339c1a1e06b60359033c809148ada420b0154408688afe442582c58621a89ca09e109f6621b04005ba18dd006e508cde06d38dbcd22740b7346bf219c80cf006810475a20b80868b10d44258286d5f1c2d1c168c373f446bb10d82002321d1ffe3728466f019b81a0e0d1606b78369c0c8cb5f142120205d105c08eb4340a19c80d640ada455f02c7d0c60c43608028cff1aea223ad108e08bf04152255d492c100508f0b5fd14ed222e81176045e045f03ae81d9c0ed7040d823ec0ec491c507ff813906c0e07605b5f83af96bac36f60757a71a90cdc8cdf4338a33780ce006720358035ec1a2e0d0a06d502b6922740b5a1ae822dcd157cd7c60a0210dd5b70898b8477a341c1b4e047c489d0118416e693eb11d7040046bd8d75116e68424090c2be48200219b919be8cde6be104004477a3ffc0abc3695056d21ac10d6286b246b3233780ce006720673819b81a0e0d1606d381ad80d020d7f089d0db1416e685a41af8a11f10848cfea11de85ae05b5811f16c72046111d708ef42b602d182a34362444bd0140421ba898b42520d8cc6cf88cde0683834581a4e0da7089d0da546d3c85ae023e21184095207585a852343d0d108670033901a001adc363911d70b73435f235f90ce00672068781a580cf006816d1d09f60759a25c8624004ac05cdac4906174100111deb626023e211a411d6882e021a210900952092b5a8481d61145c05180c6f2263817fe266a080088ef467f834381ad60d7b06d70d99416e68a33028f044e96c4c06d4436b219c019d40d170343011f108d2092b421235ec85b7016b816b636391b2b227d81d66b1200254812b0185c87584afb2d428194c7ffa080088ef42de2d8986ba888eb423e27ff9084c06844685232980ce006720254812b00d700d8603ac257d823d6233146172a0fc0af4312005c322c790c623ace0800884a047302c5c102e841815fd08ef4337219c519bc06720687035ec1a140daa089d02dcd0b5c047c5a85012a43ac423bd1d5e9c6a44fb821980cdc8cdf4338a33780ce00672067f834381ad60d7b067b0345c1a140daa089d02dcd0b5c1edc023e2d7ed08c205510475a2c5c57f42cdc614c8a4f155908f602388854c445921c81159ca4b257f032894ee708ef4643a44e86be20b7342d702d6c08f886464230ab119add88ef83380d7511a2e042457c90d7b05b9a28d8147413bd092a35d482002321d0b5c0b5b0f6e27b510cf48cf6466f019c01a1c0cdf036a0205d0c8c8a0f50810deb49fba8d98200233bc19fe33f8086908ef492a227dc0cdc8cdf4338a33780ce00672067f835ec0d700d0a06d5044e816e685a4023e211a411d68af2163705a40ad01f469adaa3a2c1d7407a257a135b043a903b5c1eae04e4502b34d15a78a1660168c04e4056f0d3cc51122ab5092a0ca390a0235a103b103d29ab9c11e10c88b5301ac98d5606a943598450382829a59cd5cd1d64875849f225469a09c100111deb50d148daa45d1af686be5ab5019c819bc067006b90341c1a4e0d0f034b036bc131c350a1a08011f1102e85ae023481090084c1ffb458da28bc31bc88eb42bd2331921ba39ed626a8dcb437421b700dc4072003961e728200223bd1af686be466f019c01a0e06a806878355c0a9c350a1a83011f1102e85ae023481091a84c10010cd20a3a089d2369d19bc0d5606b5835ec0d920b725a7c07ff9693e205e080088ef548ba54050ce40d7b435f235b819bc067006838349c0d300d5703650131869f00817421202128109635320475a1185a86428dc145e26ae08008c8745ad079c565f8285a1479835ed0d7c8cde03380349c0d5c0d6f06cb0369c1a1e069606ab81b281b5e35101a7c0205d0848042604250cfa50ac4923d5a84a1829936c10016a08b4046a030a3a695f047c42d735098221297e8477a11f1143c7fee08008416678b098e1a090d04040bc100111de89bb19212105808840817423e22878a5c410010b788c8747ff810599f743a6c1d9c9e2269b834eb474d83b3809c80ae7486f34e6459582cb8238a074966d32889092a0139015ce34dd0eada2cdc0f128760655d0501651d0e87075b83d3c1e9487a445970139015ce0b371444872213ebc11e10c888ae71a4922818140e0504050503a1c1d6e0f4f07a523d1d09c827b403c922cb8697807a4459b814013ebca3ec64d6125403c321404397e329d1a578d2c865263cba654010dd44af34978200219a00cd20a33051b044e91b4e86d4466f019c01af60d171a4f216d83ffca00a4230a88b820022dc9231884690495a23ad0848a116522e8672069b034ec6892c43667ee84e41a458166064d634894280b485874d8cd9c3de471a824a80e7b14ed87888200a11e1651827df445d022ec08bc0ece075f21d8951f6326b10740157852881dcf486ea1ca512bc06dc06f901c8068d20eb24a218229c410c8a46116504d402640d18c0eb097444525a7b48200223bd6890842404250d13d0cd20a33051d044e911d686d4436b211840ce00cea0fff0345c0d0c2be408f929174339034d81a76311a0759a28694224100111de8817420b020b8686a85ae05ad8463023d61ff843348a46d1af686be466f019c01a0e0d0f61f728f31a138a45d4324b41e4339033781a6c0d3b033d01139143c2844188d0eb38477a28e8227488eb46d3a11a419bc047c4687297e8477a2dd9432486be466f019c01a2c0d0f14bf011f108d249625268510e0800842467d304004477a1058105c082f14bf011f108d208eb451b81468266429cc54bc100111de8424044d0205d08f8841652fd040042120226d102e8469041708eb82720cfc5166e3364075f03a3d21bc1d800e9029911eed082e020c015590b0285d221b9040042de2109995243a1c1d6e078647a3a1e490a0205710e5fa933823c219110b120b3619b8a1408140e0a0a03a103a1c0eb40eb703b901e880f4c0f4f07ab8ce410864339a02800cf100f0c89c7056f3395820c055499dc81e4909c40ade08efa1c310e1c86dc037001c800e6475a615bc04e40ebe09f400f4889f704330219c24a8859803372337d0ce2b26b466f019c00ce40d0e0351035ec1a2e0d0a06d5044e8673c0f47579ca96385a302dcd3fb829fe203309ba19cb8cddc3c34140415ce32760ebe0c9f0641493f73ad3337903c321404138e338919c00c99c3c94ce000f2489bb079722b9c10e4320a593b075f194042b9c10e4320a593b075f00db807202bf5337444dd013781e5c8ae7652732b042710140179eccc2d09c8336c473b83aad4e54cda11d160eba02802e48828033638767299183a903b5d5e847aa48e1c100508f0a95319608ccdd10e6043c043d021ec087c0e73074303a5c1d3607520747acb60667c8ad70ed107a6014fc074854af027dc168c14ce0a6c82dcd0b5805694715238ad0db80dbb03948399c882c2b9c13ee333953b20a039957c1d2152bccc36666a845a5c913333476bae489998a1d917244100508f089f71724222e8117608be073903ad81d9c0ebe5991a10c815ce756e66208ad70ed109db852be0760453f05338168c14d905b9a16b00b24871a471b21b701b76072907339528958b0a57c0ec094ce05a332e299828cbd81d5c078e078703c599824cbd83b743c2c0f1832fd44f98139029801d86502332f765e90d6b435b233780ce006be52570e7a42808271d976ccb5d65be32f059770eaf9976239ed0a020ae760af32bd197081e25168c32e5197222b5d293c10c89f445330299c14d916ef2e484527af7884dd0293809c409c714a983c2964ce843223bf32c844dd0293809c409c714a983c291d5e0788473d8c99d0ae2043208ef240054b1ccb1065808eaf59610ebe873da3a3d0a0205713d670ae714c88c2703c442b7984e4114008c820aa0a1c191a0e4087224723a1b701b7c06e206e58376c0dc2a4a65f821e4a5f8239fa0e909f7e1b54ca06138e9f7e14e40446156f06dc06df036dc0dd80dce5253084a02b122c7d0bc2542a1bd6a94b1bdd1f6e080309f61947a3cdd1bdc95251492036f8276e0e56348929dc173708a7526f040044772a41c23b427d993cc1e181cf6c9de4ee6a0e81d1f11f540930dcb437421b700dc40720073301cb0889c109044dc44e948bc1b700e409f9e0978885b0ad30e5f436e01c80ef4444c879bc3999434c3abd21bc37ad1bdc8def436e036f80dc00720072b01cc8f7d41919141ea0fe0ce29ecb52130646541f8b86856fb25087ff84e901e3e8bf21f65095704b7082a87ff81390138c3c6e64ac325935d905a20719858686f5a37bd0db8c8a21b6e86de436e036f81cbe07343a690fff192001e100f740fa603aa03c7d1f648f5b07d703b6c0fb40bf204e3a9ca8925a41289cbc3ffc274831ed03ec03a7c0ed20eff03d501ed80f9c07d4078da14046452852a100da39990e6886dc06df037ac0dbc072235db09c6644f11ef57c30fff1910a2cac52ba05980e898f87990da19a014660a36051d0749ce9f43ffc642e0f8f459b31ff87ff821c83994207c04c5a262935d8912a07c3ac75513ec31f90f3d0a6b5201040146f581c303a62898b44c522a690a988e474211010c0883ca54c14fc054c4866912d84c5a26290958a4021b6e06ec15e5aa368d7641c311c3686dc06df036dc0dd80dce57970401466d8c741094204a204a383b9c1dee077e0783017181dbc89c702808261d0dec8dee46dd836f81c0e0e4e072b030bd5288c752299cc2660c888c0e465b019602744100563068ebb07a303d981ed40f72040f0207c0b900f0f44e38140410e4c6de0c88854a43862386d0e1c86dc06df01b801ccc0e5603991d5291dea1c311c348e1b4387238790db80dbb06df01b800dc40dd606f3838280e5c0e6603750381c0e120e56039901be0185c90dd44c5a19116322065246630332c275e8642463fa2cd809cc09ce04f7a4f7c238c11e10c888c8e050b0312c41528c86459b02cdc18ec89e704f5082e93bec295e0c88b15745fb02fdc0bf8074e076783c690c2889c7028081ca50e548e56436e036ec1b7c0db707150389c1bdc0e1b0896843751316b15e07bd2c525524e0b2b059b02cdc58fa0f8e47c327954299cb0520802917458a4a15100a6c082a442d856a83222c521186e061c0327032781d4c076c05c50323c1e3c89c702808aee1054c75802a6411e1618c89f304fb0c3e8626831114483839ed138e3136436e01c801ccc1105439621b880dd0c4d61b9608724ee70401423c222e81176045e024103abd1d6689c71890030b910e4151a04c5a79c9095807204afb21b701c0c82ea0c888729439521b701b760e0a622706444ee7ab0680e52872a436e036ec1ccc0e07527904e4188701e19293c9f7d08f0864445030281c0a080f374439072fc2a4a1e360872a30bd0db80e0a09db82e6d176405da2bab297e08f9064443a603b280c920f17479d2271c080288721492072fc226495250f1b01bd91bdc86f85024a30b91b760dbe03710381c1c9c0dce070f0c34817368c0e463702f3812e40a97429b02acc105488af4459a2168148c27ca17640bb302ed02a5d080285400567020a9240a88b2420f0292c4ebcc2d10e980eca078ba271c0a0230bd42cc0536585e4a4e03e14533861708b36184c87c68ebe044b461322f3a0f8d0401423c2c281117408be0241023ec1d5e89c702808c2980ec0a95f0a6cb0a5859b9c5d8a670c2640ec48872059b1d5b97f80c15060ac306953b505010eada75f0896c100111de85bc4643a3ffc3caa291b4f0e0791558280cff434021a0519bc067003390341c1a2c0d6f03608369c1b140d47035902b6916b40b7345a3816900c8c847c423487e8c3e8c8a3f4a5a02afc157c08174b1fa2c6d18be0578057782e19129c15c144cb96608200a11e10878087a073da271c0a023057459b02cdc0e9287484f2a8533858280e8f5074021c8457c21c8eadc2cac165cbf5e08f086444503814101d0e078644e381404080084014477a321d1ffe08720e5f8bfcc603a8b36059b83d290f489e550a67079155236ac14067fa1a0519bc06720683834581b4e06b2056d22d6816e68b4702d20191908f884690fd187d1929680abf040ba58fd10560c560318020a91e6e84b8149209ee8477a321d1ffe27d003d2253385fe89e55148dab0503c8a8f47467fa1a053b9a0cde0339030bd185c8d07068b0369c0d640c06060782b6916b40b7345a3816900c8c847c423487e8c51fe163f4797218c018360f374a928b9b979d0f4a8595816604f641e920c888a33051b044e9277a0da7436b2337819d40cff03430a92c5f988b2b02cc0bf5d1d0e064a03c323d290f4889c70439014044fa872165fa48e7b55fc021c80a02756e5c9084e40527814040f14af7829992c7d15f3a5364149c09c703c4a1e181cf6078a48820a5556df411e11ffe097a17d1224281d0e0eb7077383d180f5007aa43d603d6d19b609f705f78140015bc2fa617d6213915f3c13905f5229380f492c5f07a522cd979e42cac0b3007a4427227d787ff8be0d0a542c0317c581f601d3e076903db01f380fa80fb2500da39990e688e6b436e036f80dc40dcb036f0377815be95f619b607ba07d301d501f5c0edb03ed0a9f14e543ffc5ef2078403dd03e980ea80fb247d703b6c0fb4a7660a00bdc215ce2b830dfc8acd556ec0c2f4617218095e94100508f0864447ff8bca9167c05a003a603b281dee0f6607cd01f390fa209f705f78bcc05e8407c246278ac4d4ed28e5f4398222fc119606dc06dd836dc0e3407200719820a916148a6a053703ddd17368a8615c481f19165c08ee555aa2b5c09c89e260b3014d9162f81f1909c80ae70ebe046a823be870c438721b700dc0072003992811838d0ae7918de47ce16562c7d059b02cdc0f8cac5f0f850401423c23ffc5e0488260413822e808bc08be076781da50ed8081b04fb82fbc5e18295f03b0253645e288b36162f8762962f8139015ce07624ed1076595022906c3d290b37062789c355626873046dd837981c6604ae45370b0e87ff8b2205c8eaede03ec03a7c1dfe07b603ea01660165c0f8747c7abb990bec2bdf439021c891c8c86dc06df01b800de40e06072f81cd00e040c4f5d63110414aa8af3d1cbe86dc0390046a815be6ede0c88aed1175822fd817ee059807c322fbc5626873146df0395815bc185208028478432222e5c0b980c37030e030e81d4c064042cc02cb81cbe873047c521f250db80dbb05f7836dc0dd8071a07198bacd119608ca04152242d0a84046e164f0b0e4537a75c96b8064085f78ba780c88859805970ba891ebc8f5f427202b9c211e0c2f55a9a19695a0cba815d3eb92252bcb92257f0a336080284a102510251c0b8c09f702cc02cb809c80eef477922b9c211e0c2e4617ab9bd14660a36089d24eac1b4e86d446d5236ad19bc067003390339c19fe0d2b069d034d81b0c19e046950b83d13942b13445f8afb01cbe88ea49cf01dc50db808ce070504f897330313c5626873046dd8381c1c9c04e8450b0c0e82de219110c080c4f1589a397d0e6086dc06dd838281ccc0e070329213a1198c0ccb060f0282c13dc077043b8a257c143413ab0cf7aa3311296094a0b3a22ef9413c2b9d3b7c27dc5bc48a33051b044e929b2286809d584ef41b4e86d446d5236ad0dac8cde0338019c819ce0cea033e033fc1a560d7b0fe2234e81a6c0d86069501a1811dc847645eb82728117e08ce15f60b79c5c0e2e0f07ff8b82c1d3e07b607c3a3e3d0f3c9d1d46278ac4d29800c6f056b815c81cbe873056fe8f7b8200a1284128e270d1ddf0ae7168b0af9d57f09dbe0c888c37030e030ec4ea28f3f4320a14801cbe942813df06dc06dd81c680e482df205cda173814dc16304ef221290a4c416f1177605410b3a2165112960b9e02d60267916e484413e93064447ff82fdc0fa88ae74e9b064447ff8b26c5b6085ca05cb02fd817ee07d442e202fbc15ce0401430a21ca50e548e56439621b701b760dbe0371036dc0dd80e17070d81cc40dd02b1315fd055e023542bcb0459a2a69107e29ce579e8e5f436e0387c1c54072016d882e6d0a82054a453502a781834aef214dca72e0b788fff16aa01f601dfe07b616b2a2f5c57be85f60cf021c810e4287224723219c80db80dbb06df01b801a14068c03508351c1afc0daa0379038180e100e5f037f0376c0df407340381055e0131e2d8107c3a5ab43f9416e50cf782e191e6695f144df9fba823c23ffc189e064056b803e3d5a3a19ef0260a13011e6684a404af026fc4fe0154f146f89b38322231bc18d409cb032922858504282ea1ffe0ad702b907b387bdc2b7c08029d1d163aaa54c29802811472fa1b701b6e11aa02a622a690a8405410415214e05cdc19115a908b9702e6030dc0c380b8a06478afd80c808ae705f7abb88200a19110ae00bef168a8b4584ede84a1025102518128e0eef5386a1390189e2b13445f8397d0e608731447721b701b760dbe0340a38281ccc0e07072b019c809d08c2e46a38282c0a400a16051faad580ca4877046630286813dc1dc60d208d26466f0339c0cdc0d0703412a4b93b18f5e85770599c2d5a14ce162f82fbc0802aca413b7a12840944094604a3810380b8c0ef242720b2c559e6077642b6029f845d607705399a1878190c87304399236ec0dc00e170387029cc2a541911153e2cb7566a2397d0e6286dc06df037ec1c140e2f038d039981cac0aeb0617a30b90c08065246350332c338c10bb44f701dc1119c077144af8286808ec915f57c7040043212321918ac139e430f0b304599008ee4230811884e80205e19fea8ec466f0286c08d0069a034e1ec38477a11a809640476425f233fd51d8894b066f023c8a56c3ffc537e0ada53a001ac152fa1aca0800959b147d82ddd11dc847645a3011880eec8817546b811a8273c190a0802852e052f03d7d0a9484e415a0a1c3918969d7608028fff0208810480e9c0e9f475302fbc57f00ae70ed10765920d82c8a562f81d253d28a0460e9093ea56270b2b1640227dc58fa0b36059b81d2558be1d2258e409f7163da536450d0b1aa166c0b37163aab1b11f14ac5f0f930fff07c3ab17c7c7c27dc166c0b3707c723e1950d0b17e588a0bef58d10b36059b87c084fb82cd8166e2c6307af2bd08a6c8b17c0ae00f5f53b508ef4643a3ffc2d5a1e910f2a8b05052369e45467fa1a0519bc06720683834581a3c069a034e0369c0d6409ca056d22d6858248b73446bac248477a321d1ffe09f7059b02cdc1de48eef543405ab43d221e55148da791519fe8681466f019c81a0e0d16068f01a680d380da703590272858282c1d03b8a235c15b48b5a05b9a1690168e1f46423e21919124e06303c6f0fff02760b04856d438291c1686dc06dd81ca41cce83a6168c2a0816e704004477a2d6816e685a4023e27e8c08d214b4147f8205d12942828519905ac3ff505a416e70fff077fa336c3c2423bd190e9eea0f6382dd90cc07c2e1ffe04e40fa90fff02720e9f87ff813903ec411e1121686ec436e01b901b96044a11670ab315351e920d41059d1131c7a0e0ae27a920cd00a33051b294f8236092b834d01a7142141c801ccc74d217cc05f6173707314399236f80dc00dce072b01c3811648c2e4567054c86d5064685cda18d959042b794ed4428928b6a47609c211aa569311aa3beb2453550129cb4a2d01c31185c86dc060d1ea28394a1cb10db806e206db81bb00dd0a73608028a7e14e5a504c8efc397d0e608731436e036ec1b7c0db70376039381b9c0e560617a55e0235429280459222cd568c303a16560598059701f090f8ca7d74527ab9786dd8e2b8200a37581c54071a02b4a164910b411c237f20c2f46172ae0c5710870c470d21b701b76071a071989f5817368bce031b11f395beaac614fac8db7436e0e3283902391d0db806e20370846a8e3942e6d56308bce031b036e90b228dbb1c6d0e66439a21b701b7c070c036f01c8958c44494efac11214a145750617c11e11ccc8e674735239ad0db80dbb037001b881bee070c071581c481bbc04d148efa2a78111c08aa1097090b87ff955783590ada8322237ec1ccc9fd20802852e052f014c01ebe8f5e55a0a2b9c189429470a9515780459a22c908028478444582238208620aa0802852e052f014c015ce054a43862386d0db80dbe14688395861742b9c37f20c2e55938aca91ccc8734436e036f80e1806de563106444329231a959041c811c8e86dc03710372c0e1806e152e513db063f2397d0e6486dc0370036dc0e1c0ae708d511f98847856e827d4428a189e0500190d0a0f0915062e0f490c7b863d22e7c63dc4f91096c0e5648ab10dd85e3053e8d3e063e8200216f1190e9501548ba35ed0d7c8672066f019c019f606a6035a035c81b3606a806d38355c0ae82ae5063da31e93e12a87645cf8329c16960b8654472a0f4082c041802a70aab8200216f1190e862c062d8ab5c0c8c8b86431f22d280bfc05d002ab21059447416f1190e862c062d81919187c2e1a543486c146c321b1119bc06720675033fd560429f89ffc1a401b3ea2a654a29e9946c321b110ce40cea0685019d1525c19110ca495f627ff0e66439a21b701b7c0e06039115d2867faa268340ca5d48fdc1c3127ee457a0d02a92e3d8429fc0aa18492d5196125406bda1af91afc8cde0338019c81a3c0da7067d0346c1a960d5703408aa60477440c82a643ffc13f43eca0b789e991214aa531545631ee08028dcb0386022c9152c845122c10be705f70b9b853502a590e188e1b436e036f80dd80dce3beb0c8745bba43ac5bb42b5c38e4a3f2036e248185f50309c0c240c2602f895aa8803239990e6886dc06df037ac0e4477a219fe868246832580119bc0ce7067501b041a4c0da60f4caa1b8322232b8195e16220c8886660332059483762376d1bbc86dc06df01b880e5207222dfd05bc4260a130117548b6a12be202809812a1a505981b050c7c8cde03482a3f8597285c8477a367d1b4c8cde0675019b81a0e0d06023b211a04dd611f20b7884c1426022ea843aaa7d60c5204ac177508ef4643a135043d8a68a461f08c580c8c8c7b465f032ec31c27a86137c877e09bc2a2705c322f1caacc10010b788c8745bd030f80ba40baa03232522512fe8c5a0201096b94fa84c082de2321d4166063e463da316c0c580b86461f019191b4e8daa436b233780ce40cea067f819c542ec23bd3c8a85ae067fa1a0119bc067006838343c08f8846150690ae61dd706c146c3233780ce40d7b0685036a8f63c16f10c7ca83518f705bc429902e7c2bf45504b944100111de85bc4643a3ffc0c8c862c063d218800bdc8a7602ef02c7d0ac4963f442701244143e226e12e6437609c8a6ae09c8949e09c829ca481921c810e448e47436e036f80dc40dcb06ed81b842354a4a60c58191a1666469a15ce949e0afc8b73461f9ffe823486ee90b5c0cff48730b1b87558909876dc23bd0b788c874479011840b4828f4447722dcd19fe868042d8a33780ce00c8a06b38366822ee297b42ea062294c8a291c0a4c05285337197642f602f6853408eab03b901de9293c59fd1d7407a203d8a5278435a3da852b040192ad807344735a36f80dc406de06ef046a949447a9052ca79fe0b788c874337219c50ce88cde0339033a81b3e0daa036207a640c7c8c7b4310030fd050418805c341184fbb433780ce4532208c205a4047727bf457f42868143c236e1656296652e10b321eb711aa52d70b321f4d0b3207ad83e9809c8252627f710a508fca90140e449cc811650b321db704e40f5211aa8200a15311534854222d705980ec105980e910db7436f21b85225406dc06df01b88218ea5460e1893f7237d070c49fb91da82cc02cb83e04749c3ce0778614fe15aa09f8a0ee0db80dbe0390039588fb438693dc22c2a18bc3cfe1bd6a8d51bdd0c0b04d3256d0ae1c1c3151aa386e16664ffa417406524513831ac4f7c2cdd3ebc307c136e94e3185d13f70e5315c34394a39590db80dbe0390037b8afd443546174341c1b4e7b1e0ae0786215cc77d613ec11321e7715ca139f0e0a4705a1b701b760deb06dd05470899419110b3441ee16ee8b7645a381690fff434281afc7bae147414d903e1228e82274a86806d3a1f1919bc059a067f8580d3b4c19c520247be208c45672131688464f6e86f68573203c857308115037425c85cdc23bd1a0e1048278708ce13e50cff4340a33780ce40da706bf044e8ad9ca3b0b20c341d0d0c8cde0675035ec0dac113a16ed08ef467fa1a0119bc067006838359c0d6c047c45751efc823c224c8125c2caa08a4242e0cc8295e107c112a1c8ea86b399523ec1bdd0deb48b30dee872fa1cc50db80dbe073303959074c19110e340e660a0e86528f4c074984df04be83482a26834947c7cce2c100111de8cff034801b301b3e08ee423b2a2a50bd81e9945ed01b090d88867006750347c0ce81f9e051fa9ba0141c047c4fc92311c08d008cf041b012f912d684d44d1505bc4260a18f917545b2211de85bc4643a322816940a0e08be02dcd147e8b8644952891866f019c81a0e0da706bf1ece8643a191916bc58fe4fbe3c7e18b616c62854557216bc1986080088174a4482128475c9f7c3c4419b90ce28cde0339035ec1a140daa3d9d050c23a7064446dba1b790db80dbe039b01cd00ca48a1623cf062903140c0e82de231ed18f495b105cf8c47867fa1a0519bc067206d3835f93edc1b880dc254721cac54a214660a36051d01478227493bd06d3a1b5919bc0cea067f81a1808eca82c11dd04004334028cc146c0a3a028f044e9277a0da7436a233780ce00cff06bd8345c3bcc90f742348495d11d6844c0417081784fb0235c139413ba1194247e088050520bfc06210cad0c5b2a4f05963ce305bc4f4c851f94a0a8c7b426022ea9008c11080a0c122a08009e9910140130509808836296504004477a6ee8340a11f2283625ae080093bd051fa205d0d44846a2bf304e8446584ae856b9e18892a216600ce293bd4339028cc1a147be2183e136a1466535a0ae090de18d627ba091c091716170c86432123138831c1378137c0740473f25100221210a2472faa0090db80a2a060f202b83222397d0e6086dc06dd839980df8124d0ca5156113e506444513831bc0ca48c4a0c8119c60ca5047845158289ca3bc11e10a4051ea284808cb0b110401446f016512aac842e2149040144c52262d12de096e22790c864321217a48c6c15c1057c2b98408a83820ae09f5e22740c8745bba54485bb49e053c4c2ec817664f1e0e52a7771cad0a9a4537a3de823c21911140e0504064d27c986f581c989dfc100537d01b9e461721c810e4286dc06dd81c301cbe0e0b072f02a690a988642453782f381054854202180217d3bd4302c089057ce4f1627ab43c326dd8189e1de84a0a8c868ed107adc35180c2f461724f611cbe87304398a1cc90db80dbb06df01b800dd80e6606e5037981c0e0dce06f7855e027b608b34ef4010054f1a883f041f0232ca4c411293810553e2a380786381711aa4f0f0f4f486f1b760df4030b9211c8e5f436e1ca986dba1b850db806e203948397c1c8e485209ec31da1b968dce436e036f80e40073121450401423c210f010f422be09c87a3a08028478445f023ec09c8717608f08644459f01680189e7b9209c47a320802852e052f01529189e070e48f78c868322230dc18760b8a13a8a32194e1a85090398212b91b76379a0c888c370b0c247b86434191117ec0f8e479da185118de0e564f81864282002231d102e8cfa44679f088477a19b90ce28cde0339033fc1a140476423e2233938d4386914e68dbb1c2f08ef536803bbd166e2714138d81dc513fc271d467fa1a0519bc067206838351c08f88a1e051fa282c189e0c8648f704e88477222fd386c257d372c11a03774077149cf0190929d813e211de88f205a589c2811dc88bf02800313c190c91ee09d50c87467fa1a010d028682466f019c00ce40ce70337019e81a4e069806d38343c1a36069606cd036bc1a8e0d7e06930474416ee8b73536a813184d1a0646450f832fcf3b4100111dc956008ed08ef467f81a88ab1c10014dba8cde033e033fc0d2008ee4f4784be8477a341c0d34069c023e211a013944946178c29ee080091d102300205d096051ba080088ef4643a2d18299c166705bba2dcd4d648d0743422342919bc06700339033fc1a6406710477211d93c8a0462023082498102e85b14f6d012c0143e0cbf09b108ef5348a33fd0d008681466f019c00ce40d1606b38369c1a3606b606d78351c4d3415bd02bf27bf00a640a66023e2597d3fb812a211de8c8745ad816b80c8c847c48bc211840aa0160611de88ee423b2118488d4283c22f08aa7091504015214a2b5c0ad823ed1267094150ce40d0a0699834fc1a8e06a906bd035f81b5406d802a70947d17ae1e9942f602f680d8286c246c3a1b112de20cde03380339c19d40cff068d0367c1a9e0d3706b5019d018f48574062b099390a5c0a5e029803d7911de88ee423b223383f3c0a3f4487811f137740f5f459982c9d2c08152a08028fff1320212840944094604a381cf00eac0ee7077b81df81dfe8f0646c908ef423c219111ffe261012f62281c0a080e87075b81ea90f48a62548d5236e911dc847646dd823383f3c0e0b051fa243c08f88468079ba27ec4f7c100111de88ee423b27e78147e890f023e27e4937740468041b03d291e6e84be45998477d13f6095e0386250a04f7411e1190e864447ff82cfc0b40074c076501f390f84a5fb12ff81f190c58064645a508dc1211c2ccc14fc11df4b0205918477a46a91b7488ee423b236ec119c1f9e071b028fd121e047c4ddd01f1916662c9a080084014477a11e11ffe25a74208010f010f4043e03a703a7d1d4c081a03a423efd11dc847644e5022fc3f3c0a3f45058243c08f89f924ddd011a0092208370fad220d808320749453d01f7116940fb74599829f80a108fc743f0a3ef909920fcb47fb03f391fe607e843fc01fa91fdc07ec47f581fb90fe807f043f901fc41fce0fde07dda1f791fb40a6e07eb066f909cc3eea0802847852c4a22ec08bc08be03b02100111de88ee423b27e78147e890f023e27e4937740468041b01d891d6684be4599829f8164e89fb04af038dd09f086e20e0d25254272095f04a4e95214394a1cb10db806e206db81bb00dd011aa3c3104004322230dc18740c3b05c503e290fc487e047ff01ff81ff60ffa03fe03fdc4a6e255b44158205d096004be4254223bd190ea40145a502d2c0c8c847c4fc1a32ec112e04ca135d0c87529b03ed91f8c87e447e521f991f9e87e947eba3f6d4a780f2b5200a2d280c8c862c04e501f2514f40fbb4599829f81fbe87e147df23f990ff40fea47f903fbc3fb4132447c6a42311ec22ccc3e4c293d04ec23bd23548db74477211d90db808bf0fcf01bc81c0c200f451fa27ec121e1c451e7f2439521591aa87ff81f600fa80f875267a928928d418f9462c1f1f0260a8b6826043ffc2354886b0437836dd1b7486de436e036ec1b7c0e32039301cd81c560711039a093b8153c24231281a29f87c7c36180da2909e11de8d0a034a034cc1a7e0d470263093c416e685ac02b4a15a1112c08a6060788f69135e8486210f0b4a05a584798bddc23bd190e86444264887850ce40d0a06a3835f81b5406d81200a168816940b4b08f30191908f88a3f465d012401416065251ed218a011940588453701818332c852823cf2480495904004643a3ffc168c1fc04f4ca17b017b406c14361236191b0e86c44b78833780ce006720673833a81a340d6b06bd8367c1b5c0d3206cb836780d280daa06b5019d016e68c7a5200a3fc8200a9258494423f21229820a93c308540037624f942a64321d1ffe0b33122d83e3d4846a1e14339035f81b5406d80877240187ff820ac14de2486459983e3d4846a0b310f0a18f90ce41e9946bf036a80db01f53480323f2054d21c310db80db703761e188477a11e1190e8fff0294814a8149404e10795287850ce40d0a06bf036a80db0240142d102d2816960b460323211f11f0e8cba02480916c48ac8a6f046582a690e188e1a436e036ec0dd806f0087794eb87ff82ccc1f1ea0b303160c7a8200a913410548db74370a1b700dc4070c072391c283222150008a2054c4386238690db80dbb070f838a81c9e0e660727039b8153c065242b52479d0c208b870c0d04e4486f23f21167242b121a08facf0c41bb11bb68dde436e036f80dc407290391039aca9441b7929b4444a2a8614f90f4c863e8cbb217b017b459fe1ffe20b3031f231e93d3285ec031601b050d848d864362233780ce006720675033fc1af60cf6069901af01b2e0d0a034a019d011dc84764ddd03058098c1f9e3d43040142a6247e5085c400a190ea370119882dcd473031ea098c065e119783058102e9ecf02580319d097c8b162e970dcb46e721b701b7c0db737c9086747750dbe1b9d0dcb437421b700dc40db7073301cb0200c7daa116688b2444701144114c8f6a0802854c48e22150080141005210c11e208028dcb46e721ba10db80dbe0371036dc0e400e66070d81cb0477a054c4a90854a10a80076c10550dcb437421b700dc40720073301cb0206454a216664fee0802852e052f0a9782002321d472e1e99031f2367d0da086d143692550d19bc067003390339c0cdc0d07068b0349c1b2c0da7068d836bc1afc0d26040ba212c1094042404bf28dd046d80b73425428cc42c62643208008c8747ff81b050d848d864362253e519bc06700339033a81af60d9f06d70345c1a640d97068501a501b540674031f231e9102e85ec04bd821280848237405b9a8dc00cbc04c6060b09ae8477a2dac169611e63fd70c8745b9a8cc487541428225416f11ffe0b7a04a58131824ac9fe6450f8c16824e0100111dea3184f4ca17b017b406c14361236190d888cde0338019c819d40ceb067f834380d440d5606bd81b301b3e06bc068501aa41b54067402a70139045d607704b3f823b908ec88bf046707e78147e8a0b0487811f13f248468041b01dc5465409fb063d2273d18ac580a141c0bff0cad0b460533015f916e68b1615d50c8751908311d0c8c8b46053307e2d088008c6107504004643a2d2819540ca70fc1a11000914883715571976118622f282002367d0da48cde0673819b81a4c04c1426021298f39c8c091b3e86d246d32337819ce0cea0337034981a0c7e420b78863e463da187817540c560260a5800405008ee423b21dc5117e08ce04fd85808275464f03e3e04c1426028b680ee084e0060f88778451088a70b17237ed0dfc8dfe436e036ec0dc407290388038b827c88a9e0547056a8200216f1190e84b1025802e190d828d864362233780ce40cea06ab01b301b3e06a9033a018f90a9c0817420e01068188e8b4a06538aab83bb28ae809c822bb445b222e4219228d821922b784dd026f809bc80ee080085bc47ff88a35126c09370519043011a0e8684468521a1909c82288066f019c00ce40cea114001dc10d600d7306bd8367c1a640d86036b02b680c7c8c7b514982e19178e05e1026c21091079c321d0c400c3e05a7019190cbc16e209c82280451515781167227c03b82229c2c5c8dfb437f21b701b760dcb06ed162a8f4ca1b1119d4067424a92240092a289ac0cdc8cde0643a3ffc0d600d7b06cf8864915b4063e463da197816ee865433ed08ef42de2321d1ffe224a031f231ed187e224e466f01ac01af62192456d0197816ee864648c621b511b548a1e024a019c00ce40d3206c302e19096205e109b105bc4643a1b041b4e82821ffe0d9f4368a33780ce40d0706d381ac81afc0ada3de512544643a19b90ce28cde033901a881ae60d7b06cf836a80c7c8c7b461f018800c8c9f40032f0b7382720879d09920c0b10fe81dc109bc2222024e0886d17ae221f185f052608032578026941ca91b7606fc022409a68200216f1190e983d10ff864f03e3e04c14260212c409600b864360a1b1119bc0cea068701b301b3e0674031f2205d106c041a0623a32a80ca8048a3f07040050f905bc860f887780c2c8729439521b701b760dfb037e013690a40134a3e7404c1426022ea8094c04b02c8905bc4c9e07c7c098084b143ad0edf44df087850ce40d0a086021df86c307a64cf0486c10edc291c200c945f09b505bc50e9864f03e3e171505c321b0519bc5b223d3285ec0360a1b091b0c86c44b3f833780ce006720675033fc1ae60d7b035e034281b5406740477211d941701f9e3d5b212110da84019074c67810ce40d0a0860086c10d8c1cb1423a86e2045310448ff099ef85ed05ba4fc9c10050c88a1210fd2a8260200c8dcb437321ba117ec0bf702fe017100db80dbb037101bb01c540e0707138396c0e58152150a1015a9151405400fb5855c87ff81ac01af6556a080284ae421016188200a11e10c88a13942e6030dc0c380c3a1028821c83f4aa098103e0372d0dcc8dce436e036ec1b7c0e2a038d01ba81c0e0e2707198386c1c74216005f9026291316a16508ba2108814d4161842332223c12342aea0802861108972100508a2806a42a2040145b502fc81314854c454ba14d814d40aae0415216711856885e05650b2a8200a2da80ac80540053f02fc81054898b4615a108008440558054d22c3c2ce459a06834100508f088a602288242d1054888f02ae229c9097c1911426a065244392121832222e5817ec0bf7102882fc8615c18a8a1242d982b4c22c9229655b6183e08a702b5238a91c5686dc06dd8372c1bb4834e1c4e2ada1ccca104436e0372c8a5c11e10e52872c436e01b880dd806e808a5890b8459a5548713c23bd11dc94c63e0508ef4643a19190ca81fe716e70c8746b3835bc1b4e0b1a4323230fc2ba411e11ccc8e6b436e01b881b960dde0ab688b2860f8229c0ad48e2b4717236ec0dc40df306ff202a867b034c8ffcc834041d28729472ba1b700dc006ec038520ca8ed7064486e5a1ba10db806e20390039980e58206e22ab1dee0a8e083610db80dcb0394877d5289045560dd80e660efaa57a88aac8238477c11e1114e051440330e664735a1b700dc4070806ef055e052bc16f1190e8b7a062b8191933ec8da746d521b5919bc06720675033fc0ce2533e0c087f76142c0c4b09d30c874507014180c8c8b4e3f170da65058233a868346ee8d08c819440a2206e0a94239992aa6817219b605f818ff0e5f4398a1b701b7c0db703760373901e4191918ae2e1a413044ca14961578437621b701c0c82461b6e86de436e036f81b960ddb0abc1fa58360a337819fe81d61b3ea08a466f014189e441b4541088672049b91a7860f8229cabdc23bd1b3e86d1466f019c81a0e0d470860108886f5a37b90db80dbe06db81bb01b9c78622c0658621c4ca06d1c4f04784322219981266145a0be4811a0db80dbb0395205686e5a1ba10db806e203962056839021c891c8e86dc06df01b881b960ddb0370a04a839a239ad1b7c06e2036f0377902541c801ccc100640930a4b0aba95788394a1cb10db806e206db81bb00dd0151c3c3106164617a2f2c17d62e6e0e4087224723a1b701b7c06e206e58376c0dc2151c3beb040147ff8128409440946077fa1dd91dbe877042240229c18160c1f04d3226d9285637de1bf626de131e08a72c510c8743482349919bc0ce706d381b480c7c8c7b462d018b80c8c8c3e2de31fc20c8904300ad5090b444784588523814980a500a560ab604588fec0f2685e38b86862584e88b0c213a90a1212ba0e0886e01c9504004643a7ff9400886464463163482002321d3ff08b5b043f858d0323423bd3fd4321e12bc10c63fda23be0b442dce089c136211de8c8745ad816b80c8c8da7436b2337819d40d0e03431eb8868383458125611f216b605ae21e7061e0c7d09260b630400433701a60102e84b0135d193c3e3f0c0b0224057ac30b42858ae8c321d3f4605b00b650a3f8605811200ab88e264713a1c510db80dbb037101bb01be406e606fd055e0fd3c6781129606720260a3428fd64229c26e433fc0d207e420cd80cd60ca5183d4b7485ae4c27c295d09d289e61397064447ff867bc339e0f3343cf2144814ae8a0b050b028fd0ca49fa3065d051183482349919bc0ce7033716a7822401424b04422cd088c7dd211de84920493824a83e8c2dce080088ef4643a124808f88488023002dcd102e8660046b05b18f9d1a19833e033fca35413013e1413060c888c060302145d8477a1b051b0c8cde0339035ec1a141ec816e708ef4360a361919bc0672035103428844457d8ad5411e10c888b6a048f032dc5ab414180b48122a0802847848a5822c908a208a6210d08b24459a1144088c20aa20848c2e43902414c0db80dcb3c3108ef4643a6781347606720323234281a8e0a1f31ff0c06185f08ef467f835ec16e688ee423b2118088d41b051b0c86c4466f019c819d4067c067f834280ce808ef447725318ad5c23bd190e8b6b02d202d1c27c211f211de8c87432322d39197c0489147f08ef4643a1a410d2286924693233780ce0067206738369c0d740d4706bf01b480c7c8c7b461f019190cbc0cbe05b9a28fd09122d3a0b788bab02ea16e78477a321d0d208692469325bc519bc0672067385c451aee0d470369032280c7c9a04065501950147e8b73449505b18f4e84008f8308ef833801a0023b4341c1ade1f0108f90dbe0e630488169d0469373f046204772160121681a020b48046115ff0c864eb186428337219c519bc067206bd836a816ee9eca16ed06c146c3233780ce40d7b06d502ddd16ec88ef4643a2d6c0b5c4456190c85864398236ec719c302c185e93ed2bc70dbb1b8d08ef424a044e8200223bd08f89ed44683a21389f1c23bd089c847c467b219c034242868d60423bd190e913a29e10672282d08ef48620c8782d8047c889d02ddd2274111916ed09ca13bf08ef4337219c519bc067206bd8342816ee8b7645a591d48245047c8d4607688185c9e8822ab0b360f5423999349486dc031b10fc833507a65147e93b30d83144f0e190b360ed1042a127385bea0dc2901a3bdd072017370400426b226bd109e113a08ec88ee4427820d840bc48f82de41668211e1249085125bf472fc20d8260c73e02de435ed3d0e35fa106c231e3ab69d7c23551da20d46030b9206093e927b10cde0339019b80d0279160b78894b0260a2e784cd45c183bea8dcb437421b700dc40720073301cb08aac1359135e84b0089d04b0102f1e3821cb0b463bcd1e6c07c5a3c1c1f66535a0b788c8747ff82cd83c2a85c20619030cc0c340c3603a903b5c1eae0b7b05bf81f110f909e550f0e0793917b605010f18078e8477a19b90ce28cde0339033fc1a1478261ffe1e1c05ed878c00f1c9e454f23221c8e5fc44b4f20c100111dc847642311158867fa33780d381e37079f278d82264952506f5a1b70a394235c4efc1ca51cac86dc06df01c801bdc785a08009e1f467fa1a010d048cde03380339c1ade06b60693013010982974e040ba235808522c7a298c88ee4e208476836321b2119bc0ce72d5104014eff047888969de88477a4ef422748da7436b2337819d40cff0343078191ddc87784477211d908d2645a080088ef4477211d9298c07c0446b011a4debc55e0116688b242288229821de20aa11648ace152f091608cd0401423c255e0229608b3445925c20485c36dd0dbc86dc06df01ca40e68455635d64376274210060ad80b5a16e505ce05dd21290b184100111de9db64eec0775d116c08f6076581da8ebec1400753c77550a003d6a3ba48f0742809d808ee8214003eb41400ee3c30b9362430be08028729472b21b701b7c0db73b7d0fb309de844e91b4e86d6466f033a819fe068637bf0720070d82a690a988a6b029b02e6d150c20aa3b580f8b47ad03a9c1db40f0707d981f58a6b430b9207430be3ae29d7c0ec6846a908b40e72075583ad81d9c0ed73b431d590c8913bd089d2369d0dac8cde0675033fc0d0c76620c08417e298c076023550c2f4394a395921a806dc06df056a41ccc07313a6908730739839dc1d0c0e9b03a9053583a44397d0e6286dc06df039981cac44160ef8078009d594718c69913a86dba1b852df086dc037101ca41cbe0e470617232193ac2190a3ab6850203a101d680ee40f4f07ab853583d2432190c849d36470da36f81cac0c2e4617a1798a5d4100521ba898b44ab810c0415419113a9a8720439121b701b7c0729072f81cd0185c8c2f4643219090cb0417e3a6286dc07330750d0e62873246df01b801cac070e21b70c864321242083a6c93b5185d0fff07d783a780ed00efe03d483e9c29ac3e1e15349d2b0a9906444643274a432141c301cbe0a9a42a6232190c848bb602f40b9b86270312c849c3ffc15dc1d04074f81da40f5407ce07d922cdc0a00112a08d50313c190c8e5f439921b700dc0072003871bb78a45873190db807203a110fff02190741c22541254078da7328237c6ede1ffe0501092a0f1b8e7f23a2c1d7407a203d8871187b9c73d90a040e86075b03d2c388c3d6a177c05e013bd1cf047a781f30381a1f5a185c9b27185f04004477a7399116c08b703b5044e91b4e8cde067f88eb8200a71a108641cba03aa03a9c1eb60fa6076d83c1c1f6613bd092a03c7d13fe1cbf0e65043950db806ec0abc070151cac872c46df01b881bdc06e82a5907224a9a236f81bb655e208028deb0386026291534854c4218116086dba1b850db806e2072390e5832222cdc39468e9603a603b280ef407d00324871d0277a0c2e4617a7294395286dc0e401ca486db81c80211c91ac376f0501092a0f178200223bd39248873043b021dc1ce4074203a8071d022748da7436a233780ce00d2b06991bf58322270311d0e0eb703b903d5c0c9413bd0e3a0721d0a02721a390a12540f0d0c2e4617a72010db80db7385f040146f581c300e4c098b44c52470c0a9885da05e7810c0203a303a0e52945237d1040146e581c3011648a9a42a6229bc085c20aa1d5612541d5f0401423c2712d117408be02410241811f60edb459b814000c888b6a0d46030b9185e93d8472fa1cc10db80dbb0390039981c660e3e08aa84f6c0b0c865a16af1c2e43a903d5c0fa00fb3459b9c448234047c828006a30386830ba08008fff0683a342919bc0672034801b182c60867105ed820d82944205e0a00112a09ec2397d0db80720373d0478489d24eac277a0da7436a236a91b5686d6466f019c00ce40ce70675033fc1a1c0d2b06a5035581a640d3a035c034d80d680d86069501aa80d0c05740e01a241c09080754459b8140035180c2e4e0393d882ed04ae872fa1b700e400e66208504004477a6f8910ec087703a103a581d4e8b370dfaa1ca50db80db708d51be88322230b9185e8c0f05fd826bc34860e7f439f2307818140c070a7106528394a39590db80dbe03900386cddbc6f590a000f070200223bd08ec88ee44fd81e8108d404680ab708178dcd26e58378087204723a1b700dc4070c072f81b8437948b37279304014dde046a81534854c4537820a908ec8542023487ca8dd803d6c376c1bb9459981f2908d211da2354115e08b1040186dba1b790db80dbe039481cd082142cdc37540c2e4dcf24239296a36de1cac9a8c46df01cc40c84921b0851031581e6e8f4a446d016b82c7430b9211c873243701b8b8477a11f1090c1b8947d322cdc36fc0c2e4dbb042391cbe8732436e01b801b6e070e08d511c2823c2191135f21b4d459b86d45140e050403b90192836f68e5646df01cc49e4c30b9185e8c0f05fd86dcd0e4086dc072f93c988472397d0e608732436e036ec0dc00db70705039381bde070e0da983d1d21ee1b5f03c3257e8225a119034971b2503c921318180e103605cda3cb90bcc0bcf026b227b812be3cde14d40c062c1d1a8c061724f6128e8397e0c888f5b078386c40185c8c2f45fd86c60366a87224723a36f80dc407340370819490c080c0a07bfa1e5921ee1b250d35246a8a9a444151ccc8734436e036f80e1806de0d8c869a9363a0f7f487b86c940f2c8c0a060395f682de26aa033c0844202a702679155685d123c30a6a0d2522f3823542a5e225a43962af08ddb46ef236f80dc40722242b0604060315f6823c219110e52872a472ba1b701b7606e00376037fc1ccc0e0703850242d0ca495780477222fc142c0628052ba13a5144c272e0c888c9a064706b9d34e88729472b21b701b7c0db70390037b8225a098a44c5a100512ae04ac226914710d3526b8134e88729436e01bb0abc46afc098c1ad103cb269d108f08729472ba1b700dc006ec03850242d1456050914af0478459b86a30185c8c0f060f04f611cbe86dc037601c801ccc090b4818069740f20879144af84d6823c21911099219e04d5186ac1166e112a0d46030b9199613d84d500397d21f4242e08f09a744394a1b700dd8090b4515869c4d44c43dc0884056c02ab24ba8a5cc39990db8072934e91a710d44a2cdc34ba1a8c06172183027b08e5f439821b701b760dff03900381c139613db05cda173833ae58c220d81201486a15a9820023cd9350407a04d3da2ccc340e1f2a0b78895f025f227280ba209de45df0b868d3c03dfd343069d221ee04420245269cc0c1c30ba08009a06345f0c1e061721ca50db80df206fd8263ca7243c7d166e112a0200211d911dc8460040ba23580f14924908d5047688fcc31ac0c848e5f439821cc50db80dbb06df0379c1c14071a0390039bc1c9c0e560cf684554185e9213181d0e66439a21b701b7c0729039104188617c100111de843a043b84ce8643a35180da01922147f05bc46d3a36a919bc067203480361833c084c04260a39fd0962478a0e528e56436e036f80de20de7070501c680e400e66073781cc433b607ca45b382ccc18e408de08522493d199c89b22b45094b09830729472b21b701b7c0db7070d846a88e1c100111de8d9f46d32337819d4066e06838341808f888ee423b211808ac416f1190e869046932337819ce06c106d381b480c8c863e463da30f818b62e1a190e864646d3a33780d980d9f0623863e8260a252ccf3c2d9c11bc493e16e68c7b42d603158667410010b7884c1426022528096204b0338f06710349036180982894b338b0b3721310c2e430b22ebc60741001080284a404a5013a9102e88cb0423882a8200216f1098284c044a50252c12cc04b20b5e0b86860f04da82de25b245c3466ac719436dc1c54082a4228856a8200a11e13360887a021f01d050e9289fb053f066590db80e2a0390041242b54664d335486dc079ba27ecccb44e68593c664d0db806f2070301ca4095c668e0dc246aa332c89d64527014a013f609cb4380a1c091b7c06e0039a03918206444160de40e06025709d78200a36dc1c3e0e2a0390020a9153c0b9b422882a1c183415aa11de84c04348a34990ce00ce7034b01ae81b34068205a72311d154c055204a58266d131c956609b1040042de2321d1ffe18414b7486118329c893e025001ce808081471434821a450d248d26466f019c00ce40ce706d3833cc0d2c06ca06a3835f80da40c7b431f230fc0c8c8cbe032f028fd16e6850605a301800110e266e080088ef42de264e5081408b60aaea33780d820b864b8d01301178e18ac18f70b864323236190ce436aa0b788d7b4b4d0d7e8200216f1190e9880452d0296c0e88080e02e0062ad187e18d90c7f0645532420b7346bda35f919bc067206d381b440c8c8cbe18f708ef4643a19800c8c8da7436b2337819d40d6b034302bf908c211f2190e990605b9a643018f6865e0323247ac2768369e1b3e86d1466f019c82a0e8d4723c908ef46bda1b0119bc0cea068381a9023c811f211de8c8744790637831c08cde068f01a601b4e1507032322dcd1afc86c04339033a80d020692036881a90098284c0463da28fd19760c5a0265011d912d68491135f0d7b08cb8b738477a321d1254051009d68b738643a1690168c0afa0c69019192abc369e11de8c874c56031ed0cbc0cbe065d83168318e047c4aaf0d078c628630c2604630009828d26467381a08477455781a3c069804b5a62dc147e8d47433901a04477423bd1ffe04ca04d7a1244113404764340a19c80d640d7e2ab5151e1b4d08ef4643a3ffc0c7c8d9f436821b450da48da6466f019c00ce40ce706750341c1a3c069806d381ad81a8e06b206bf034981a0c057e4260a13010b480b4705a3056b408f8864645bb2144008ec8a3f4234012440994096b44d7a182856d4100111de85bc4643a3ffc309e971a026025c55178e096602f1012c412ce043a043b811e818f68d9f436821b451b4c8cde0338019c819d4067e03500369c0db4069603650351c1afc0d060c2aa322830a28b46030001339145c18500cc30c87432321444141c28fe16e68b5b2aa105bc45c321b0519bc0cff06cf818f92e508afa11dd05bc42e0817080ea0076a2d3717b80c1ea1d400ed45e96080088ef42de260a9116c045c040385fd50da086d243380339c1a3606b60693013052fec058045d584a88200223bd0b788c874bf9a1020100c080b047985fd51b3e86d04368a1b491b4c8cde0338019c819ce0cea068f0359c0d820da7068d834f80d6c0d4706bf034981a0c04c1426025fd830008b47032325fdc0a100a3f450f814384b5c16f116e697f805c322eac0afc8aea458b847682de22de825441880254418f90c405dc20b78977d0bf5233780d200d9f0260231ed178e5ce6190e866e06838359c1b4e17c90bf0818f92f7454d6080086d04368a1b490ce00672067381ad81afc0d2605b9a1305098097d1040ba259cb9d41001190e8836020e02bf90b028aea461f904c8477a321d0b480b47023e219190a2017ba436821b450ce00672069f0351c0a1028fe18f68c572e730c8743c0051c50d20869143492349919bc067003390339c1b4e0d3e06a3835f80da40c7b431f230fcbaa410010b78977d0ba522dfc2e3404c1426022f1c12ce05e2063da367d0da086d1466f019c00ce4066e06838359c1b4e06b606bf0205d106c041c0bc202dcd15fc85814575230fcb17c23bd0b480b470ad6811f1225285102c7f040042de23db8101405be0bb821b410da4867006738346c1a4c04a809830c87463da18f9187e175f0254013050d2086914349233780ce0067206d3834f81a8e0d7e2ea90c87468d2346d0d1c8cde0338019c81b4e0d46035f034fc0c8c8cbe032f028fd16e685a40a110400441b010702c045d1c200416f12e748b7b2cff0aff42bf220dc2544112011668dcb437421b700dc40720073301cb0200c5bea2d1208ef42de2321d0c7c97284310030fc0b480b864360a361919bc0672034f01a881a140daa293b05bc4643a31ed0c7c8620061f82e190d828d86466f019c81af60daa08750b73869325c4519ce0c3f0369063e82de213012d928bc729ff0c8743482349919bc0ce706d381b480c8c8c5718f70446044f882a8376243541bb68dde46df01b880e440e6b2df50e6b22ab06dc073311138aa988b2881911558859872286dba1b850db806e203948391c206430be0b78869046932337819ce06c10369056c45c3418801296063e4af604c18477a16f1190e96a6466f033fc0d2006a20aa6a11d911dc96c945e38178808c20cdf4338a19c00ce40db60685036a808f884920493028fd0cc20a0e0c8d169f0801040042de233fc0d20154d4b41811d911dc84c145c32213c106c06c4440ba33a833a416f12d068cde03370341c298c868246832339c19d40d2606d3169483482349919bc0ce703370341c0d04531a0800866e0683853190d048ce70693013050980894a04b3881785bf967f866f019c80d820692036882e192d00130211de8c87459d816780f828b734310057bc6bf418800c7c8d9f46d32337819d4066e0683964082de2367c2a9a8bc718f705bc4b382337819fe0d9f0ad882e191b0c86c44339033a8b39416f11ffe52861a140674298d05bc43370341c0d8214c645c3234192b628cea1b4d0d77435e233780ce00cff066f81a10a63411889e7c16f12c608cde03370341c0d8214c645c321a092bca506e080085bc42520252c129409d7440ba18780cdc8674466f033a81b3e06c408f6063e8b21018e82c8c205d29fc18fa11be164a08c223ba1a0c531a190e8da7036d019843234100508f088ba022f0577d09d28bb7095d0daa440ba19c8338c287c32343ffca58c2d6c894c307c4db427dc13f43c7e0ce41ad22af022ca217a2dce183e26de08028b6a0216015080b382a6a0802841e041f09d68563829f808e4126a15348a7e0b390e064b060e078322230dc187613a609d284e8445f81290b02c191116d40cb216ad0b9b45e7054a836e036ec1ccc072a2bef09a742642229c22c4580047744e68386422fc47743819285013e219fe8682466f0339c0d820d2628fd112d230b0cde24330a7e152f10062b870644430703068a2ec269d2b6830be0d8295991b0d06720368863e846515e4885c0d26822c21cb10dc41ba20802852e052f855c86738d268224945085730112055d411204d3c42986fbc100508f088ba022f024180ed8100644e7a39990db8381a2b9413a20e54918a09a5150317370b4f23cf07204723a1b700dc40deb037095c487032381d0db80dbb06db81bd82a38262e18160571185f05bc47ff82f78175c2e1a0b788c87430d0aea82cd12498477a23b908ec84600248847c88c5072a85bba56b45bb416f1190e8c3206198c7a82d202d1ca83c1220463c2e6d0e408722436e036f80e520734080306168705027ec4f9411a423e416f10c300faa170d0428102f066e4338a33780ce40d0a2b070a560abc21bb11bb686dc06df01ca40e44158a45730302c183e185a1ef407ae07bf02e6d0ae00c1f06038616867f835ec2a882dde183e08a7022c2372d0db80df206fd8263c4dbc11e11274093b121706ec437721b700dc00df706fb013204d3c118023e42298485c372d1b9e86dc0370039980e145562092211da09bc09be0f210a3f448788ee8aa884018230011a840bc337819fe23ba1be40dfb28390ada16ed15480801100614af055e15b50de70705025d84f941b706e5c36ec3734215c4bb4236c23b414281194275e08008cff068d01a4011dc84c044bfa20d8137c12a2223c2dda1b3e95110da30c8745a302ddd1af68d7e466f019c81b4e06d1063da18f918ae0c3f0c8d040143902391d0db806e206e5837ac0dc208b34459226292298262e200c410a16b40a76163507204723a1b700dc4497a0c888bf605fb8c2b8675034184774100510dc4e6e1bd68dee436e036f80e400e66072b04018889c2d2885ec33780ce40d7e05bba2dd916960b4a2a0f0c8747ff832ec60bc23bd190e8d0706d390c2831489d785a5104c85bba43e45bb431ed0cdc8cde1b3f064445d901960315423bd190e86c146c3233780ce40d7b0685036a816ee8b7645a582d28861452d4705423bd08f085a205a58247c08f8849012170454136f142b0e530e66439a21b701b7c07290391040cc61741b7927a0401a14660a36028f044e9277a0da7436b2337819d40cff034314c686bda532c6bf416603c4c33780ce4066e068381a04080088ef4477211d908c2046229010720439121b701b7c0e5f039a142185d90b9b8a4c85bc8477a341c28fe4f0e0db8397e089808cf278704b2102f069003630506c17b6130611de85bc46770341c0d82047c45c321130119e0a7704b3842a842784c085c322f6d0d828cde0d8d047c4323214200a2028fe28f814d216d405000627832190e608dbb0703838cc1c7c09d74849016210a142d5e0a02112a225b08ef42de2231d1696090e02ab214d10ba805d00c7d08174467847c82de25098260c2eac0ba013060a24051428ef09cb13ad090b44e582328274c1b700e400e66220b040042de224fca32c16f1098084be42e884a8846388ee833906d18322219680cb02c2a080085bc449f012f83b74307c0adc30ae0dfc8dbb1ccf065245cda4e7c39a41ca51cac86dc06df01c801c360b9b42a0854a836e0db782d4090b82d4091f836e01c808b441c310db807200733040188b4439ad0dc4377a1ffe07ce45f90f17886ea262d12de463a0c8887204390a1c890db80dbb06df037dc0dfc0734092681949183c4eca12de2e6e13168e1e437106f8856f0307c14fc121d23bf06dc1bf706dc1bd70deb436e0e0a89fa10328a0d82f685c3410050842042213af06444643219091896419228301912131e26ce0b7884c142f004be8663033282c8c36a889d447bc6f7c2318245420ec0ad48856105506444a03019491ccc8734436e036f80e52072208248c2e8307030b90e5286dc070f838a8153c05b20ad10a6a234d070c053f0a9688efa4fd823be93e6231106dc0e41070c485310068390a1c891b760dbe071581c44153c15aa1c4e8dbb0e5511d21afd110548530e5f88d5a477d0e4086dc0e190c1f240d0cde067f84768495a1440323411e1092c092f14af05da09d10644431303128815c1911190c8642484723128198c07224329236f839a420e911dc92c30ced06444665033182ca4313c6434341c23e411e10c888b3e02d00b0a8477a341c1a2c125708f90c0e42ed098b8337219c519bc06720351036a89d2c25c818dc27ba22ae395a147e8cde0d450a2a136f065c0ca50972231f0c1e030604bc8323242f06bdc1a410d248cde03390369c1a8e113a147f0fff05f982fbc78dc12e012e444f21b7c1c8a0ee28c6f1de512370e63086a105506dc0e35098b42560b9b8200223bd0b788c874337033b80cfc0d07068b034780d3006ae03608362c0d9c0da7036d04cf50d7c86c04338033a81a1e069606ab836681b5e06a409a604d7c08f88506024524d980c8c8b5e050f818280cc28a3f42b121361178c042904ed02e1912d4881745ff12ea82de22ffc133c8556432b22eac15f6311a080085bc4643a2d7c143c125749a781919141c0bff04cf2155908380bab040ba10a091a416f10c1413400cc308ef42de2321d16940b4b08f3044640c8c847c43050198524ae8562426c21630930423bd190e924b499704c5d16b405ba45a502d2c23cc0646423e218280cc2858a24af08ef4643a2d180b748b5f05af011f10c8c91eb05ff84c6919ce0d5a02ab22bdc15ec048a432b21a2919d436ce0d120db208f0048a8200223bd190e92df48dba2d7c16bc1119023e2191923d60bff09750205d09604c1a09f40a1a147f1254097ba355d0d588d5a46ada19c00ce40ce70675035181b36068906d9034bc92e416f10aac8aaa495a015800cac842a42ea0239c0a68848a4353219c8344410011294099e4697234bd19ce0cea03448356c091488370aad04004477a321d25248a1e0517028bc14340a1f08f3011f10c64064642dd22ffc254405564555215800ac212c2420101180083008db0245223a91a1e86700d01040042de23ffc102e92ab095a019590ba80b86429a22f291a968bdf43380d8e82de21b611b648672067381a981a5c053445d5899e82de226a8096804ce45c3234b90ba80ce706d906568200216f10d588d5a46ada19c819ce0cea034701a241b640d2f024521959133c8baa251108ef4643a49ac08f88b4b0283016e916bc064645ff9287841b094f893b812290d1086894345219c819ce0cea06cd834b81ab40db304cf215590cac85d6188d05bc423a01180147e8d4643380346c0d2c0daf04cf219591754253e0b788c8745af8495d0b748b4a0323218280cc284d842b12276c0bc8319a1bd606e122650b4b08e8a141808e8122a143c24ae16be24ae1a4e06982405040044330219c40bc257c143413ba18e40a2724670c0a050b89a785bb22d7c91b419110e408722483c21b701b7c0e5f039a01909190c8c6a20b10bda23d90b76491a235ed0c140cde0357056286df0e5685bba44185bb448bc643c45e80b2889f242a109768912843b80b789225089d016e91af68cde035701b0490f416f10da88daa4338019c81abc0d8608dc056282b424624386419092408321a0d3813c622748d17433806d48735910588470c2e85b5029b80c4c0c86472fa1cc10db80dbb0717838cc1c7c057605ab8b0a856f0c2e857388af8313031b85cdc13184d5c1ca51cac86dc06df039980e624262165c0b320f950a9a42a6229b88c1c30bd185c8c0620930478432222cfc0b4016460dc01cca0e608dbb1c0f05ec170d08ef4643a1418141c43ce0c501972143c0a1f21ef0506147f0a0e169d094b170d094a0a69057c0cad0ade230d0571054d2153114d6460e0e18870e436e01b801ccc073221510b5f08f905a90cb906720d03044202de2321d0a0c0b4b051fa287c0c8c8bff032b226791754311a165c1d8a15bc470a0ae245221534854c4537029fc5cdc1c310e1c86dc0370039980e6442620c122e1a0b788c8742dd22d280c8c860a050f813612070066145e38c668820073288c4078a8200a21bc10d620aa1a8e28fe14fc152a11de8c8745a381690232e047c48c62341d0cbc0cde067f8367c11dc8afa18f508ef4643a24980b6004764323242f067fc46088b7c262d12ac2e6e176e2e6e11de916a190f0dbb0df906dc1c550ade08af029f82a644375226e262e0a822e6e1c368e1e46df01b881cac06f821c705fe061f0656831c018306674283c32b410010b788a5b15d50401454ba15710860083e10550b33054d21005166645860a6c20aa168e05a421e7070c470da1b701b7c0e66072b1155854d243a414de20aa19bc33fe0e188e1b436e036f81ccc0e56208508d6102f0dbe1c370dbe1bdd0c2f48238c2e886ea262d228e913f05e782a5d0bb82e6e107c45021276088f11670b3305350a9a8200a43751316913f054ba2b590844085b10550401453f815001736895a10550c874334019a43234100512ac04aa05cda25cc4154100521ba898b425c0255c415410050870043610550b37220905bc4643a2df816fe191a080290324723a1b8810de086b0370882a8477a23b908ec84880493047c8477a321d16be0b5e023e21698323415c0821436dd0dbc86e1436e036f80dc40729039a0391c821417d00be02e6e200020aa16bc43de15bc410a0dc2901a06dba1b790db80dbe072f81cd084c4397c3214317858f41b70376416b816b608ef4643a2d2c1694047c432321a1919d41b5a1114242e1694191a0c888b6a21170654032f064682a622a69150c426619bc35be1bd607290617a30b921ba898b42ed02f3c5cdc271c4c54329c300c153115348c2e4617a2f3817662e6e0db81ca60e528e56436e036f80e400e660398908286dba1b790dc286dc06df01b881cbe0734072390a882d202d1c08f885b00c8d08ef449b024dc23e42d78323433786d3c1911198c0cca164d0ce70da506b6451fa19c06a3419c035b436f86edc321d0b008d6b435b233780ce00da703680191918b431ea213e19120e1886dc1ccd0a6f15350a2b05b3849a8643219090c4c418e190c86424635018d80ca4862417370a6e1737064446432190918940626082a06528322231280cb4162221021912190c86424313105b8585a2c3919642d5e147e8a1e08f9090b44152376d1b7c1b7a20c219120e528e56436e036f81ccc0731064321909189441920c888720439121b701b7c0729072f81cd018548c8643212312882fc19110e528e56436e036f80e400e660398905a86350652831b0b9b86030b9b832124178198c194a190c86424312017985cdc321920ae06580ca50c86432122ec80c682e6e0dd88ddb436e036f80e520722081f8c2f85ad864685a38646866f0d7b860d0b9b844d047c8322230180c0840ae0dd022ca113e242e185e903f185d06e00e1d0c1a032222e6d0c04060e0ca5060e03020652850d0257c26c430bd185c8c07060d8b9b85f5017c45cdc1911185e8c2e4603830281736860c0ca5047846e70376c0e120e560459222cd185e888e02680242d0930295e080284aa04ab100383710e478200223bd0f4407a6040ba11f10ce286721a15040146f5a1bd90db80dbb06db837c80df8082a42640222c268c191119ae0cda0ca50b9b44152391d0dc41b86

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 18683 22778 == pos 8 ||| neg 12 ||| pos 26 ||| neg 32 ||| pos 36 ||| neg 48 ||| neg 72 ||| pos 76 ||| neg 90 ||| neg 96 ||| neg 100 ||| neg 103 ||| neg 113 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 12 ||| pos 26 ||| neg 32 ||| pos 36 ||| neg 48 ||| neg 72 ||| pos 76 ||| neg 90 ||| neg 96 ||| neg 100 ||| neg 103 ||| neg 113) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 18683 22778 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [27, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 39, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 13 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), (sz.lift (by decide) (m.bitC 39 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 3 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), (sz.lift (by decide) (m.bitC 61 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 43 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 3 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨(sz.holeEC 0 (by decide)), (sz.holeEC 1 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 2 (by decide)), ⟨(sz.holeEC 5 (by decide)), (sz.holeEC 8 (by decide))⟩⟩, ⟨(sz.holeEC 9 (by decide)), ⟨(sz.holeEC 10 (by decide)), (sz.holeEC 11 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.holeEC 13 (by decide)), (sz.holeEC 14 (by decide))⟩, ⟨(sz.holeEC 20 (by decide)), ⟨(sz.scInitC), (sz.scStep1C 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 1 0 (by decide)), ⟨(sz.scPropC 2 0 (by decide)), (sz.scIncC 2 1 (by decide))⟩⟩, ⟨(sz.scPropC 3 0 (by decide)), ⟨(sz.scPropC 3 1 (by decide)), (sz.scPropC 4 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 4 1 (by decide)), (sz.scPropC 5 0 (by decide))⟩, ⟨(sz.scPropC 5 1 (by decide)), ⟨(sz.scIncC 5 2 (by decide)), (sz.scPropC 6 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 6 1 (by decide)), ⟨(sz.scPropC 6 2 (by decide)), (sz.scPropC 7 0 (by decide))⟩⟩, ⟨(sz.scPropC 7 1 (by decide)), ⟨(sz.scPropC 7 2 (by decide)), (sz.scIncC 8 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 8 1 (by decide)), (sz.scIncC 8 2 (by decide))⟩, ⟨(sz.scPropC 8 2 (by decide)), ⟨(sz.scPropC 9 1 (by decide)), (sz.scIncC 9 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 9 2 (by decide)), ⟨(sz.scIncC 10 2 (by decide)), (sz.scIncC 10 3 (by decide))⟩⟩, ⟨(sz.scPropC 11 2 (by decide)), ⟨(sz.scIncC 11 4 (by decide)), (sz.scPropC 12 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 12 4 (by decide)), ⟨(sz.scIncC 13 3 (by decide)), (sz.scPropC 13 4 (by decide))⟩⟩, ⟨(sz.scIncC 14 4 (by decide)), ⟨(sz.scCapC 14 (by decide)), (sz.scPropC 15 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 16 4 (by decide)), ⟨(sz.scPropC 17 4 (by decide)), (sz.scPropC 18 4 (by decide))⟩⟩, ⟨(sz.scPropC 19 4 (by decide)), ⟨(sz.scCapC 20 (by decide)), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 12 ||| pos 26 ||| neg 32 ||| pos 36 ||| neg 48 ||| neg 72 ||| pos 76 ||| neg 90 ||| neg 96 ||| neg 100 ||| neg 103 ||| neg 113)) (b8 : f 8 = false) (b12 : f 12 = true) (b26 : f 26 = false) (b32 : f 32 = true) (b36 : f 36 = false) (b48 : f 48 = true) (b72 : f 72 = true) (b76 : f 76 = false) (b90 : f 90 = true) (b96 : f 96 = true) (b100 : f 100 = true) (b103 : f 103 = true) (b113 : f 113 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 25, 52, 65, 72, 97, 145, 152, 181, 193, 201, 207, 227] := by
    by_contra hno
    have : (pos 8 ||| neg 12 ||| pos 26 ||| neg 32 ||| pos 36 ||| neg 48 ||| neg 72 ||| pos 76 ||| neg 90 ||| neg 96 ||| neg 100 ||| neg 103 ||| neg 113).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 52/2=26 by decide, show 52%2=0 by decide] at ek; simp [b26] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 227/2=113 by decide, show 227%2=1 by decide] at ek; simp [b113] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b26 : CertH5.Sinz.extAssign p w 26 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (26 : Nat) = CertH5.slot 25 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, true, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b113 : CertH5.Sinz.extAssign p w 113 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (113 : Nat) = CertH5.slot 48 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b26 b32 b36 b48 b72 b76 b90 b96 b100 b103 b113
