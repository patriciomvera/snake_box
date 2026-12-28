import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 738238467)) (.fork (leaf 1275109379) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (leaf 2348867587)) (.fork (leaf 4496351235) (.fork (leaf 1275158531) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 9060786307) (.fork (leaf 10939834499) (leaf 13087318147)))) (.fork (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 10939949187))) (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843)))) (.fork (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 78624276406403) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (leaf 1122313) (.fork (leaf 13745036271621) (leaf 40133315338245)))))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 40133852274697)) (.fork (leaf 84122371432583) (.fork (leaf 110510650499207) (leaf 110511187370119)))) (.fork (.fork (leaf 84122371432581) (.fork (leaf 110510650499205) (leaf 110511187370117))) (.fork (leaf 110511187435657) (.fork (leaf 118482109776547054372307076) (leaf 118482109776551452888604806))))) (.fork (.fork (.fork (leaf 118482109776551452888604804) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 1155085))) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 42332338626565)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24740957921293) (leaf 42333143965709)) (.fork (leaf 42334217707533) (.fork (leaf 24740957888517) (leaf 42333143932933)))) (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525))))) (.fork (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (.fork (leaf 112711552966797) (leaf 119691183116071077963448452)))) (.fork (.fork (leaf 119691183188135269272494218) (.fork (leaf 119691183188135269071143044) (leaf 1171471))) (.fork (leaf 17043571204103) (.fork (leaf 25840603766799) (leaf 43432789811215)))))) (.fork (.fork (.fork (.fork (leaf 43433863553039) (leaf 43432789794823)) (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 87420906365063)))) (.fork (.fork (leaf 96216999387271) (.fork (leaf 96217938927759) (leaf 96217938911367))) (.fork (leaf 120295719893919480815894662) (.fork (leaf 120295719893927177397289094) (leaf 1187857))))) (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 97316511015053)))) (.fork (.fork (leaf 114908697059469) (.fork (leaf 114908697059465) (leaf 114910844559503))) (.fork (leaf 114908697043081) (.fork (leaf 114910844559497) (leaf 120899075936032527735685256))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120900256527653245146988680) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (leaf 46732801187861) (.fork (leaf 86321931657349) (leaf 99516339658901)))))) (.fork (.fork (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136348821)))) (.fork (.fork (leaf 122109329903209914249134212) (.fork (leaf 122109330011298504530632850) (leaf 122109330011298504329281668))) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))))) (.fork (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 84022336846697872777953286)))) (.fork (.fork (leaf 84023517438318590189256710) (.fork (leaf 87421443301511) (leaf 100615985504407))) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 118208171532423)) (.fork (leaf 118209782210711) (.fork (leaf 118209782145159) (leaf 122713866717090412655427718)))) (.fork (.fork (leaf 1253401) (leaf 31337759301653)) (.fork (leaf 48929945346069) (.fork (leaf 48929945346057) (leaf 84626873552489231146975240))))) (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 84122774184073) (.fork (leaf 119307280507029) (leaf 119309428007063))) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 3959660571) (.fork (leaf 3959676955) (leaf 3959644179))) (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))) (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111115)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 18143888236565)))) (.fork (.fork (leaf 51129505521691) (.fork (leaf 15944730714125) (leaf 33537051025429))) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837))))))) (.fork (.fork (.fork (.fork (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805)))) (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 1302559) (leaf 18144022454295))))) (.fork (.fork (.fork (leaf 18144022454287) (leaf 52229017165851)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351)))) (.fork (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895)))))) (.fork (.fork (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342749201))) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049))))) (.fork (.fork (.fork (leaf 87046200935750735069642768) (leaf 106113677910169)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 123708011454621)))) (.fork (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 124805644050563) (leaf 124805778268291)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29140078338053) (leaf 55528894341157)))) (.fork (.fork (leaf 55528357404677) (leaf 55528894275589)) (.fork (leaf 88255274414894044227608610) (.fork (leaf 99517413499013) (leaf 125906229502117))))) (.fork (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 30239724199943)))) (.fork (.fork (leaf 56628540203047) (.fork (leaf 56628540137479) (leaf 88858040197222780681601030))) (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)))))) (.fork (.fork (.fork (.fork (leaf 100617059360903) (leaf 127005875364007)) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 24741897609229))))) (.fork (.fork (.fork (leaf 33538124898317) (leaf 59927477723179)) (.fork (leaf 59926403915789) (.fork (leaf 59927477723149) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460059277) (leaf 130304812884133))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130304812884109) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 34637770743847))) (.fork (leaf 34637770743823) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))))) (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 105015105904783) (.fork (leaf 131403384971407) (leaf 131403384938639)))) (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))))) (.fork (.fork (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783057)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))))) (.fork (.fork (.fork (leaf 33538661834773) (leaf 64325524299827)) (.fork (leaf 64324987412501) (.fork (leaf 64325524299797) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702859460773) (leaf 134702859460757)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 1499191) (leaf 65424767508519)) (.fork (leaf 34638307680279) (.fork (leaf 65425170161715) (leaf 30239992635415))))) (.fork (.fork (.fork (leaf 65424633258007) (leaf 34638307581975)) (.fork (leaf 65425170161687) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 105015642841239)))))) (.fork (.fork (.fork (.fork (leaf 135802505322647) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))) (.fork (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581))) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542169))))) (.fork (.fork (.fork (leaf 66524816023605) (leaf 66524816023577)) (.fork (leaf 106115288719541) (.fork (leaf 106115288719513) (leaf 136902151184567)))) (.fork (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 136902151184537))) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836))))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317))))) (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929)))) (.fork (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997))) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362477601) (leaf 8657575985)) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217))))) (.fork (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 17248559281)))) (.fork (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))))) (.fork (.fork (.fork (.fork (leaf 54431396159491) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808731320451) (leaf 1613893)))) (.fork (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013))))) (.fork (.fork (.fork (leaf 55531042086981) (leaf 46734412128261)) (.fork (leaf 55530505150469) (.fork (leaf 97926681115943860034904130) (leaf 117111747322053)))) (.fork (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173))) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125907840311429))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377182341) (leaf 136617030286625992707948676)) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807)))) (.fork (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 56630687948871))) (.fork (leaf 98531217821732469624815622) (.fork (leaf 127008023060679) (leaf 118210990497927))))) (.fork (.fork (.fork (leaf 127007083520135) (leaf 127008023044231)) (.fork (leaf 137221566956385805480247430) (.fork (leaf 137221566992417901034094726) (leaf 1646665)))) (.fork (.fork (leaf 48933166964805) (.fork (leaf 40136939708425) (leaf 57730333745223))) (.fork (leaf 48933166964745) (.fork (leaf 57729259986953) (leaf 57730333745221)))))) (.fork (.fork (.fork (.fork (leaf 57730333810761) (leaf 57730333745161)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 128106595147973) (.fork (leaf 128107132035271) (leaf 128107132035209))))) (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 138430640403999518663131274))) (.fork (leaf 1679437) (.fork (leaf 59928551710789) (leaf 59929625469003))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625468941) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932)))) (.fork (.fork (leaf 121509793800333) (leaf 139035177055746581992079500)) (.fork (leaf 52232238784527) (.fork (leaf 52232104534087) (leaf 43435743043599))))) (.fork (.fork (.fork (leaf 52232104534031) (leaf 100949364644900102929465414)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)))) (.fork (.fork (leaf 100949364644899552838074382) (.fork (leaf 1712209) (leaf 62127843434573))) (.fork (leaf 62127843434569) (.fork (leaf 62127843434513) (leaf 62127843418185)))))) (.fork (.fork (.fork (.fork (leaf 62127843418129) (leaf 62127843385361)) (.fork (leaf 123709085556937) (.fork (leaf 114912724066449) (leaf 123709085556881)))) (.fork (.fork (leaf 123709085524113) (.fork (leaf 140244250521373594172883144) (leaf 140244250453817950360633488))) (.fork (leaf 102158438020455122562727954) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))))) (.fork (.fork (.fork (leaf 140848787191138354948751506) (leaf 1744981)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 121510330785989))) (.fork (leaf 134705007206611) (.fork (leaf 121510330785941) (leaf 121510330671253))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134705007206549) (leaf 141453323878914215296663700)) (.fork (leaf 1761367) (.fork (leaf 65426781003847) (leaf 47834326425623)))) (.fork (.fork (leaf 65426781003799) (leaf 103367511432038939215151174)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))))) (.fork (.fork (.fork (leaf 103367511432038389123694614) (leaf 135804653068487)) (.fork (leaf 122609976533143) (.fork (leaf 135804653068439) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 48934106603593)))))) (.fork (.fork (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073)))) (.fork (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689))) (.fork (leaf 66526426767385) (.fork (leaf 103971162662587912732344344) (leaf 103972048137830297584173080))))) (.fork (.fork (.fork (leaf 103972048137830297584074776) (leaf 103972048137830297449857048)) (.fork (leaf 123709622509781) (.fork (leaf 123709622509769) (leaf 136904298930391)))) (.fork (.fork (leaf 123709622509721) (.fork (leaf 119311441666201) (leaf 123709622493385))) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136904298930377)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 142662397276985583665217688) (.fork (leaf 138003542139035) (leaf 1810525)))) (.fork (.fork (leaf 68725718556749) (leaf 51132995575837)) (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 105181121531399715726983244))))) (.fork (.fork (.fork (leaf 105181121531399715726983196) (leaf 105181121531399715726917660)) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797)))) (.fork (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 69825364418639)))))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 69825364418591)) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186910) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 144476007394360208863641758))) (.fork (leaf 123710025212113) (.fork (leaf 141302345474265) (leaf 141302345474257))))) (.fork (.fork (.fork (leaf 123709890896033) (leaf 141302345441489)) (.fork (leaf 145080544100153216701431968) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7181492323))) (.fork (leaf 7718363235) (.fork (leaf 7718396003) (leaf 7718330435))))))) (.fork (.fork (.fork (.fork (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15369789635) (leaf 15369789603)))) (.fork (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 15772442819))) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264549)))) (.fork (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101))) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 107598678076773038304034852)))))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 65427989127267))))) (.fork (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227))) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 131407143526599))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 135805190037671) (.fork (leaf 1908841) (leaf 66528037642343)))) (.fork (.fork (leaf 62129454243913) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 66528037642313) (leaf 108807751456828358694338600))))) (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835899593)) (.fork (leaf 147498100659037338362216616) (.fork (leaf 147497805479605312215908520) (leaf 1925227)))) (.fork (.fork (leaf 67627280851043) (.fork (leaf 67627146567755) (leaf 67627146567723))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728683) (leaf 1941613)))))) (.fork (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605)))) (.fork (.fork (leaf 62129722466349) (.fork (leaf 110016824868412175078228012) (leaf 130307497500845))) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732))))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 149311710749391465442230478)) (.fork (leaf 149311194236051052899713198) (.fork (leaf 1974385) (leaf 62129722695761)))) (.fork (.fork (leaf 70926084153425) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))) (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))))) (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565)))) (.fork (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 64328208916533))) (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676557187077582389300) (leaf 112434676557187077582258228)))))) (.fork (.fork (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 134705544077493))) (.fork (leaf 151125025727869210456785076) (.fork (leaf 151125025714356761367576756) (leaf 2023543))))) (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095)))) (.fork (.fork (leaf 66528440148023) (.fork (leaf 69826975162455) (leaf 69826975162423))) (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 113039213253971786519593046)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113038991888536552793096246) (leaf 113039213249465437307715638)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 140204310192311))))) (.fork (.fork (.fork (leaf 151729562424653919393988790) (leaf 151729341059218685667492022)) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393817)))) (.fork (.fork (leaf 66528440393785) (.fork (leaf 66528440295513) (leaf 66528306077785))) (.fork (leaf 66528305946681) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 250))) (.fork (leaf 8523849851) (.fork (leaf 8389615723) (leaf 8523833451))))) (.fork (.fork (.fork (leaf 8255332459) (leaf 8255266875)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16846315707)))) (.fork (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938))) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732084797) (leaf 68727732019293)) (.fork (leaf 68727732019261) (.fork (leaf 114852675792886373586534460) (leaf 139105067245789)))) (.fork (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221))) (.fork (leaf 139105067049149) (.fork (leaf 2089087) (leaf 69827243728991))))) (.fork (.fork (.fork (leaf 69827243728959) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313)))))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 141304358969537)) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201)))) (.fork (.fork (leaf 141303956119745) (.fork (leaf 4235779) (leaf 4268551))) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4227333) (leaf 4243717)) (.fork (leaf 4210959) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357))))) (.fork (.fork (.fork (leaf 4243741) (leaf 4210975)) (.fork (leaf 4227361) (.fork (leaf 4292897) (leaf 4325665)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4276519) (.fork (leaf 4210987) (leaf 4243755)))))) (.fork (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4243763))) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (leaf 4325685)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535)))) (.fork (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4211007))) (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4292929))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325697) (leaf 4227397)) (.fork (leaf 4211015) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4211019) (.fork (leaf 4309323) (leaf 4227405))))) (.fork (.fork (.fork (leaf 4243789) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4211027) (leaf 4276563)))) (.fork (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227417)))))) (.fork (.fork (.fork (.fork (leaf 4276569) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4309347) (.fork (leaf 4243813) (leaf 4309349))))) (.fork (.fork (.fork (leaf 4211047) (leaf 4227433)) (.fork (leaf 4276585) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243829) (leaf 4211063)) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))))) (.fork (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4292991))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069))) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4424073))))) (.fork (.fork (.fork (leaf 4473225) (leaf 4424077)) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4505997)))) (.fork (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615))) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 4424085)) (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4456855)))) (.fork (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857))) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631))) (.fork (leaf 4522399) (.fork (leaf 4424101) (leaf 4440485)))))) (.fork (.fork (.fork (.fork (leaf 4473253) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4407723)))) (.fork (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4506029))))) (.fork (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4489647) (.fork (leaf 4506031) (leaf 4407731)))) (.fork (.fork (leaf 4473267) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473271) (leaf 4424125)) (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4555197)))) (.fork (.fork (leaf 4456895) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))))) (.fork (.fork (.fork (leaf 4555201) (leaf 4424133)) (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755)))))) (.fork (.fork (.fork (.fork (leaf 4440525) (leaf 4424145)) (.fork (leaf 4489681) (.fork (leaf 4407763) (leaf 4473299)))) (.fork (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4473303))))) (.fork (.fork (.fork (leaf 4424153) (leaf 4473305)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693)))) (.fork (.fork (leaf 4522461) (.fork (leaf 4538845) (leaf 4456927))) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (leaf 4440549) (leaf 4424169)) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 4424173))))) (.fork (.fork (.fork (leaf 4440557) (leaf 4506093)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711)))) (.fork (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333))) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335)))))) (.fork (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))) (.fork (leaf 4555259) (.fork (leaf 4407807) (leaf 4456959))))) (.fork (.fork (.fork (leaf 4489727) (leaf 4522495)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235)))) (.fork (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))) (.fork (leaf 1335307) (.fork (leaf 11274616843) (leaf 11275427880)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11543085067) (leaf 11677319179)) (.fork (leaf 12080021515) (.fork (leaf 12214255627) (leaf 483339)))) (.fork (.fork (leaf 1531915) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 13422362635))))) (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 14227767307) (.fork (leaf 14362001419) (leaf 1794059)))) (.fork (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 876555))) (.fork (leaf 1925131) (.fork (leaf 1925259) (leaf 1138803)))))) (.fork (.fork (.fork (.fork (leaf 1990795) (leaf 16643981323)) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016)))) (.fork (.fork (leaf 92368640737296) (.fork (leaf 94567664025616) (leaf 95667175669776))) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760))))) (.fork (.fork (.fork (leaf 12550537232) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 112159850332176)))) (.fork (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 14698020880))) (.fork (leaf 123154966773776) (.fork (leaf 9664552976) (leaf 15771762704))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9664618512) (leaf 16308633616)) (.fork (leaf 136349106503696) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 11274616851))) (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11677319187))))) (.fork (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 1597459))) (.fork (leaf 1204291) (.fork (leaf 13422362643) (leaf 13422977096)))))) (.fork (.fork (.fork (.fork (leaf 13690830867) (leaf 13691412556)) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 14362001427)))) (.fork (.fork (leaf 1794067) (.fork (leaf 1794195) (leaf 15033171987))) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))))) (.fork (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 10939990040))) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096)))) (.fork (.fork (leaf 116558433779736) (leaf 117657945423896)) (.fork (leaf 14698086424) (.fork (leaf 10201423896) (leaf 15771828248))))) (.fork (.fork (.fork (leaf 16308699160) (leaf 136349643374616)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11544059948)))) (.fork (.fork (leaf 11678277678) (.fork (leaf 12080930868) (leaf 12215148598))) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))))) (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 13691543628)) (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 14362632278)))) (.fork (.fork (leaf 15033720928) (.fork (leaf 1335403) (leaf 16643981347))) (.fork (leaf 16644333688) (.fork (leaf 94569274638376) (leaf 95668786282536))))) (.fork (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056)))) (.fork (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 112161460944936))) (.fork (leaf 116559507521576) (.fork (leaf 117659019165736) (leaf 14698217512))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123156577386536) (leaf 11275165736)) (.fork (leaf 15771959336) (.fork (leaf 11275231272) (leaf 16308830248)))) (.fork (.fork (leaf 136350717116456) (leaf 95669054717996)) (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 11543207980))))) (.fork (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 116559775957036)))) (.fork (.fork (leaf 117659287601196) (.fork (leaf 11543601196) (leaf 136350985551916))) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677425710)))))) (.fork (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 116559910174766)))) (.fork (.fork (leaf 117659421818926) (.fork (leaf 123156980039726) (leaf 11677818926))) (.fork (leaf 15772008494) (.fork (leaf 16308879406) (leaf 136351119769646))))) (.fork (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 112162266251316)))) (.fork (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 12080472116))) (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12214362166)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 123157516910646)))) (.fork (.fork (leaf 12214689846) (leaf 16308944950)) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499))))) (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907)))) (.fork (.fork (leaf 13691740236) (.fork (leaf 14227767355) (leaf 14362001467))) (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 15033172027)))))) (.fork (.fork (.fork (.fork (leaf 15033917536) (leaf 876603)) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 942139)))) (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371))) (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312))))) (.fork (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475)))) (.fork (.fork (leaf 1794243) (.fork (leaf 876611) (leaf 1597547))) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1597555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990851) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 116561655005256)))) (.fork (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 123158724870216))) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952))))) (.fork (.fork (.fork (leaf 16309092424) (leaf 136352864600136)) (.fork (leaf 116561923440716) (.fork (leaf 117661435084876) (leaf 13691084876)))) (.fork (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596))) (.fork (leaf 117661971955796) (.fork (leaf 14227955796) (leaf 15772319828)))))) (.fork (.fork (.fork (.fork (leaf 14228021332) (leaf 136353669906516)) (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214)))) (.fork (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 136353804124246))) (.fork (leaf 15034179680) (.fork (leaf 1925339) (leaf 1990875))))) (.fork (.fork (.fork (leaf 16644792440) (leaf 15033262176)) (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 136354475212896)))) (.fork (.fork (leaf 1990763) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab10ba485aa43d5216150519898a615a608e306594a8a62dba0c2313b8488a6149229491ce48de242ae61e0b17988770c79621deb05f587a2416e61773048d820ac15620a530ba4820cc4b9316a90b0a4e72663921dc294e4c55cc2e3531c984f5877ac2ae60b730b8d8246c15a608e306294cb26149216dd04c18760c3b2e17770eb78770c13d61deb0ab982dcc3c161e4b0605821845e6216890f4482ac42e9216a91ca4c2aa41171294993f88305c3e6e25091d2489dc26c9308f1055885d22749316dd0b91826f4177a17bd0551821844f1228489c24c55cc6f1128499bc4855cc3c162f31141885a226f1309eb0ee149e266d1221891ec4855cc2c562c309ec4c29243c162f310ba485aa42c2a35b10fe54862616d20ab1141887a226d130a490af2892243b9217c90f4487d0410161d7306794922651120b8d04114a22613d615eb0ef5855cc3ae60b730bc58592c2b960c0b04ac87c943d121e410aec49426149216dd061e825ac3ad6157305b987fcc2f961feb0b0d8342c14a62f31043085a243d120ab10ba485aa42c2a08330b7c8dfc62b62086293f8ca6c445622df095f8c219453e133f1865c82b8c3f313df19c1885b725be30a49173882b842dc220f094f8c5b7411721e4b04a5855cc3ae609eb0b0d855ac686132f18529826f418793cf18b6e826f42e46257105694e3c615220bdb0b184c3c619220ac89078c5b747ce20c3d15b889dc674e20a529db8c338c19652b718b6e826f42e46257105698d9c42e35257184328770c52e308b904f5855cc3c953e719b38825aa5ce30a011e384d9c62ae609eb11384e9c612360b730ef5889c6171a1fc29e38c5b745e6208610f448e6c42ae6096b061e8eec41a36177306958aac2776316dd0529826f4177a1dc30ef58d6c616e6092b16184e6c62c562ab094d8c5b743c160d0b0ab982dcc13d6161b0eb58d0c255630b4116184cac619b21e589158cf8c479631ff306058582c2ae60b730fb985c6c3bd60b1b12984bcc614920b690ab485d2276631e0b0b85855cc3ee609eb0b0d82a6c4a631dc31c98c314c14a608e31098c5f4c15a53e318b6e87fcc42a216dd0b058a0c43ee609bd058d8294a58630b8d0eba4d0c614a60c3d1c18c26f43b852831860582dcc3bd61dc29fe8c5c8c15a52fd185b9875aa6fa31615060582dcc3f952bd18ab982dcc2e361deb1ee04b74645a215ce9ae8c282c2ee60d2a9ce8c315c17fe1d5f0aff857dc197e0a37146887dba75a31f230b194ab461932089904d248b462e06092e9e68c21942c292cd1858e830a269a30a7904ab4934610f20a790eab4a346189a23509868c20043dba1d530b6182f041a1a157d0e9987f643e852351926088b045aa316f30ef9855cc3ee6171b0bf58f70242a30c3d1f28c55cc12d52e51843282b4a6ca330e1048d499462dc60c3c9d28c7c8c14a52a518f6e827d410fa20e09e28c7da418c20c4d0568491462d4638518ed88573250a30c0b05b9827ca40a315cd1fc8c9e443c352f918ab98586a6f231573056549e463ae61daa9dc8c267442c12b918ace820042c9230610f3c8da4414c209610bc08316c74220a5b055d82b226d23164910488f90415ba084905e38209c2f361e5b045d820ec159217a904184824610021649148882b2411760cbb0bcd8216c17b6153b0aed820c410920aa10ba84a4462c920a690434820c410921fdb1308c296c16753a118ea982e6c18b6179b052d82f1c3ace32a09208c7b743bfa15fd0ed94c04643020c490bbc830143ae137e1840082b74178e08270bcd8796c1376083b0f34897863e420a309cf0c754c11761ebb0bcd8556c1a0e0bc705b38565415ba099d1cd048b86133a29a09e70c25cc125d2ce18aba8d3863bd60b7304954e386187a28e186218208a61c30b730ef5483863bea0d0c9fb0cee0415912f618b248754c157617070fe38759c15920add0b34855744ac3159505998774a52c317070aca4c58670c2159490b0c59243aa60bdb041d85e6c3cb608bb04b38209c15921dd30aae82b7248c31e59045c4e1863aca1dd29430c567419bd30618b248754c55420add04ce8a684159208bb0f5d85e6c2ab60d0705b385654734315b30ee94a6862c921d530aae859a43ba6159504b38ea862f360d069550cb2842c9132a1856e826747943155d0ee94b286178e0827061385e6c3cb6155b045d820ec110e0ac90618831a42b292b218f6e8589c14ce3d21845e8b4863ca61dfd0aa949486126a1f990b9c4a4863b4a0b450ac2484862aaa0a0c9f10cd1046d8208229b10cd10415a52621860885d2274431d7304a585ce264431d6b05b98226a784316490ea9822ec1376096716e04a08612ce30218bcd82f1a404316dd0f05893042ae6098318404ef063dba087d0f3e8554a478308650b9c4f706688231c096e0c2b243ba625c185f88e70616ca1e6894e0c216c3bf531c18b6e82f0c3f8609831b60c7ecc15a526c18ab982dcc13d6089b17a048b0614921fa11660cc504728217489260c782c2e1615730fb9827ac15362f419a2082b4c3f661fc29da0c75643c712b41852482b3c2e9123418ace82b227a831649057487ba415912541845d82b2272831d690bc882b426283176905f085b427c83153b059d85e6c14b609670fe38c90664020adc9120c798c11793c418fd98210c104534418bd987f0a48831d7305554e10610920c490ff88810614e217809fc0c27ac2ae60caa9bc0c55cc175527818eb9857aa7703179b045d4ae062ae6161b062948e062f360a5b05cd82cec4b0317810ff88212253031d6719008ea0243030801062d82cec2f0217f104244ea063fb60abb0fe388a062c620a310b2482b7414d20d2905644a2062f360b9a9840c27ac178520818492875142c292f0184008316c16760849062485fc446030c710bc04f40610ca0cb89680c2b243ca217809280c59243aa60abb0b838759c640215950ab28759474030ac91500c76743ba5320198008754a44030801062d827ec17f617810bbc831c4100930018539879cc3ba5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x88895cac5bcc3be639150ab987dcc3c86171b0bf58d882532b16dd0eba855d416aa2e958a9a830f26d2b16dd05818240c18792a958bf085b42652b0a4904b5875ac2ae60b730ff98342c2e922f310430823c411112f15852488084178617491798827ac3f4a085d0528823c464c92515864582ea2722b16f30ef9855cc3ee6171b0bf58cf926c2b3f6514e4858aa742b15730f054a8563f220ad0990ac22f4442b241104a94f0563a9a0a5b05234d05646321e0a920ac7b743aa61e130689880563ba608bd0eb38296c2c4d27e58fc885d2277cb1d8d0bc687b5a67cb3f65041148f9614b61d669ef2c259c3ba52de58efb87ec418923ae514e0874ea63cb0c1d0ff68583a7dcb179b06434bb963c96171b1e8082b4a75cb08010f6e85fa4183208049e72c59243aa60ac905348557410621dd304ce856427ecb17b31b604bd962ae6099a9bb2c592415920cbb042d8576c2ea123658eba8d7443d112d658661856e26acb0ac90aa8828c272cb0a490b8d82a6c2ae61f730f8585c2c2e922f310f58830a264cb0ba91132c55cc19153c6594c0833d414b60b869232c341c3e0e08870bcd8796c2ab608bb041d8309c45013ba58b2487d242aa20a31041d885843cb62bc492d2c7c1c2b2939a58ea9822ec3d76179b0aad8341c178e0b670aca82b74154a22a58f2e8774a794b1649060e88c946c4a16c30a9d85cec3e763e410bcd8796c2ab609670b938799c5c4923258b61822ec3d76179b0aad82f1c1a4e086705b382b745c4b168310124d896189208490fd88cb12544b34250aca8cc14108a16630f294d0963aa60aa50ffc8774c604b1e130f29480963aa6155304a9878cc2d661dd29de2c30a42e912bc58f8382a942b2923c585b98f71612360c5296e2c31244c22298092e2c5c6c17b2157305254c7161002164905cd822ec6d8b1781058882b22758b1fd50be04ab1619460c3c9962c77c4159122c585b9824ac14e92cc58af58208a698b23190411493163f7a176b0eb9857ac3b8520c595bc85b727e8b0b610ae74bd16103a17ed0f1f49d16149217690eb485d22668b3e41042448d167bd208b89ea2c5b7413061dc29aa2c26343b1a15f49ca2ccfa43d112945858d87dcc2c1521458f4e82b227c8b0aa30f0c8da626c8b15730b154991659c208229d22c7fcc3d112a458ef682f5419e922459bc08586a788b159d1dc84b116100209670eb385e6c14b60bdb062d858c45f0b1f110bc04de1614922a05057288414430a1f01057085b843b2e2585998c855cc2c363b1898c2ca0843ba5218597988782c1a16170b0ab982dcc3ee609eb0b0d875ac15360c5305298f7c42dba1dc304c185f4c15a608e31382c7b3c18793b05856e8ac1612ba0ac89982c59243aa61e6504b282b243ba61ebb1482c556c16cd31058bcd8259a420b16dd0ef482fa43bce2f311d108242a540b16011902c5b743c022bf906008f7e43b061dc304f5877ac2ae60b73060585a243d120ab1125c4afe62dba09830bf38f7e6456216890f4482ac453f139f98f2182b4a53f323b91ebc8f3e43c821d411c2485e2c3cb22af985ec8770c45f327810b254f3e6149216dd0fb28dba476d239c90ba48996415521f71047882d0470b22b79861e8770c4632096a9ebcc92644cf20a33066c8cac42f16157304e58586c3e4a16f90529499e6149216dd1f6c896e42ae61e0b0bc58792c12d6099b0ba487964187a1fa5055487aa43c860cb9056985bf4196523b99a5c8fae47db22cb912dcc5f2c2c36161505298219442613eb98b6e828cc497215730ff58586c14a616f904de8dfc259731573125c4d2e6709224b985248782c3c9617490fd28e5227e7316dd068082c047c7209830fa98770c13d61deb0ab982dcc18360c0b048d85a245fd20c529f1cc5b74187a22b104b5855ac2d1215730eb98248415e20cf10b108586c12960a1b1e808dfa27fb30a530b0d8786c2ae61d730b8d87a6c2c660ad29eecc57ec3bf6179b042d822ec12ce0b071ea08b5a27db30a490b8d82a6c2ae61f730be585c2c45b317490fd28585259b31ff30ff587a243d6216b104314c36614921deb0bf582dcc3ee60c0b0ef987a242b9216d091acc58542ee6082a96acc5b742f2a1f950baf8253419ae08510fe18fe041519365985bc859124cb309010bb88c26254b30b9b062d85e6c14b60bc70eb38c90248b329c905694e1666b32172310cc8314c67321dc304f5855cc2b161e4b19f84ce6615a60c130f8d875cc1435359985298da6416361d410fb98dc624333091b05b9877ac7be13699852987ef43c361d730bb54ca66149215490fd28294467e20ad2924cc5b74137a0a431d744c266149229b10ba44fc663aea34e104114dc662c161e88938cc75cc11553b1994b48a7c25633322105694cc663c9608b8918cc55cc13d53d198b0d82c6c2ae61f730f058582c7c3131199d988f2c47c332f310f444b866168215410f448a1442da12a198b6e82ef42b7a3c1985298d944104534198eba890661256381985b9877ac3f8530198fcd8216c3c753fe9862d85e025fd30cf113f44dfa618260c5293f4c2bc418253be984b58afa62ae61ff299f4c56c4136208629ef4c78842e712de984328770c13d60beb0ab985dcc3c16082b1798858526dd3083305928eba614a61e590b0d88ba62ae6178a9e74c2b242b2a3aa1045d493a611460ad29c74c26743ba528e98b24825e41522163105ed85e6c117623409db4ce1243c152b698ee18d94414a523698fb885d227ad30a5b062d4b5a6640215949ab4c5804659217e716344a5a62dba0c53052985bf411c61f390f258252c2ae61d731bc487c6c42612c698430891a268d30cb30569491a62dba2ea91bd48a52418460af71ed48294a6f530a490b6e82f7463520931115882a227b53161b058d855cc3ee61e0b0b058faa263533b311e588faa65e6216889754c29242dba0d3115148a524445237290ab987fcc2c56161b062982bf476620975179882d043d1137298f0585c6c13362f311e5887a2472620a49048d82dcc3f96) (ReplayFast.packedGroup 6 0x174b0ab985dcc2c360b6b151e485f678fa1d790aa582d2c2ae60b730b0d8226c49d20a529e3ec8ef42ae6171b05698228c14a61e1b0eb98232c13620bf89bdec2bb42dda1e3e9ddec754c12ce17671d4e48ef63fe6161b05298314c15f2088506444a6f63c160d0b0b85855cc16e61f730b0d82d2c15360a530629875e41146211c9a5ec7a74417924bd93468257454b128bd9d408f5a44f3920bd8b4e885827e7b0ab10614821043d11273d8b6e8342c2e160b730fb9875ac1536353d9fe8830f24a7b0c530f0d875cc1196213d84d887be27c7b16dd0471830f415463a3d84d88bbb2547b16dd05298314c154608e3061e4d0f62f4a0ae315c08e472507b0a490b918210c14a636991fec82f242c823d1895eec2a8c3dc60c3c91eec29243c160acb16fa85d224bbb1d530b838759c5e3a159490eec27ec100e0b7905224db763df216b10ba44eb763ba60b650aca4cb767ec20d06916ec99743c153cdd84f587f0a59bb0a3304198f06249bb08b31c6ec314c51bb36510fe14c376177209b904018330a5ebb0a49166c85a242d52174895aec20ac2c29335d8b248e784159215651170897324abb215d04004e5763c96171b19b64c5762e360ad290aec28c42c62095117c24d9762e36265d918c87f0a74bb0823117c8276264bb0a490b0d8f4642ae616b11eda4917615a6171b0f8d855cc3ae617cb05e5829942c29279d8400828c44c9a09510bc048e762aca15510aca887341461259d8f0585c2c2ae61f730b0d82a6c14a60c530f918aa72753b1db30ee94aa7619c60ad2994ec754c2a760b3b0bcd8296c137609670b83879a42b2a155d178ec7a943ba5371d84f58586c104617d305294cc763ace2a00918ec59241736179b068389476165215949c8ec2b2c2e360985108ec2b8c15a53e1d8594859225c3b09e31d168586c2ae60acb0b8d8c03413093c1d8eb285652583b08010ea9827b44d1a17810bd8831242a763e410ece85e6c3cba3de495f6c59243fb60abb1ab24f7b62aa20ac896f6c200418b60b3b0bc0831c4171131ed845189db44dda0a529776c294c3bf226ed8f0d875cc11952aed840082684154217b89e76c20042c920a310b18825442aa236c49876c200414621631055085b042f01276d84628228c124a09f899b6c8f0415a5236d8548858c27adb08010424831242be223009cb6c59243aa61fa905b2821242a76179b04b38e9b62d3a1dd29536cf514735a17be9136ca1b43f853c6d8bf28239419a216f30ab98cc6250db1deb1bd682dcc19c63dc497d6c59f4117937ad84f5877ac2ae60b730b8d8246c74a20ad296d6c796c2df535ad9e56820024b5b3b2d0b8d4e6b63bd60b7304958ccb2435b0a49101087f0c2e9227450bf582f84655b1f731156c77cc19a13cad8ab38e2b43acd34ad8b1a8c8b444e138ad842d8296c2b760c5b0bc08bcb62be21d510f3449cb612d63b2d8ab9858ac665b1fa11caa48cb62c36091b068d855cc16e6177304b585c6c3bd60d2b0fd08eb526c5b161b15e88246a745b17451516c278c18a5322d9162877aa445b0801051882f6c2f360b9b04dd85e042be21e689016cef047f9b176315904bf362dae0a6d0aeb49f36599a16b49de6c59245ec20a5b059d8212410d21fa912e6c2b742b2a0c270aad8221a439b1f070f2d820ea5d9b1fa90aca4db36125e08c504674eb363dba09f51666821f411793ccd843482b72599b1edd067a82ff413e938cd9c2682002519b1e3f0436824fa419b164904b382d9c2f36155b0a9d87aec159217b10bae831225a9b16490f6e8754c2d8616d306948567418721e391b26c55f42e85264d8b88858c2749b0801040e8312410920add0ee087824155a0cf49c26c5b042b820c389826c754c11760cbb0bcd8216c1a0e0bc704838565415ba15b30bb24b63612f2174e9ac6c592417360c5b0bcd8296c17b60abb0b18822441591268d8b248754c18b62a59052d87974591b0abb0eb38e802491b0c530b0d855cc2a960acb1f86c55e413092f0d96e888d442b9d270d84bc8255a761b1f5704bc87cba661b0a490be28757c10e616149a86c5bc413c6168914a28314a621b1f73058d484363f5a17ce9f06c5de410092e0d8a9d82cec3e76179b052d8556c144e09670fe38799c5469240d9b4a88d42701b0a1104a187762601b17a50569480362b0e0b870bc385e6c14b61e5b05138259c3f8e1667151a4b7d63ee20ba50f42497d62dba0abd0be14a7d62dba0cfd0bcc487d62de615f30ab985dcc2e36082b1fb28585265eb1d730ec548bd612d63cf58ab985bcc69eb1fe10b68493d61a0e1707044385e6c14b6155b05138259c14ce0c27151a4add63dba095b135a8556c1906088312bac789c117939758400859243dba1d530bf4830643bee0c1d16f282b2411760cbb0f5d85e6c10b6155b0a9d857ec178e1e3b05b382124180a0add0f048598c454933b58b0a834942e913db58f0585d225b6b0a9904024d6d62c920b9b062d85e6c14b6153b055d831246d6b1e29056449ad617360c5b152c85e6c14b608670eb388092696b0c1d05fb492d6616a15570b3c8755a616b1e7904bc834ba7e6b0ac90f2e8a8026e6b23d504ab49cd67ec2153a9d9ac5b74199e1d370547858bc185e1ecf05e785f3c168a0c3d109acff5416d22e3584b58ff542ae61eb11d224a8d63dba1fed056e88094586b08830641822f2486b0963045e4e0d6183a0c7106244c0d6171a15ce901ac56c43d113fd58524825ac3ad6157305b987fcc1a16375491eac79e43e9d3dd584b5875ac2ae60b7304f58226c688239f91f104fb562dba09830be14db562b62175511b24eb562dba36951fb2875d42aea08230ade8ba5249ab1595068387c1c2f361e5b18e2820ec2c6137558ba48bcc411e2168895aac7fcc7ca2369491aac7ffc3fc215410f20832742b9939558baa875d252ab1f691d2a885562ae616f30b158d9562da226558aa0875d274ab0a490f0585c6c2e923f65142a8d1563be61f730bf587f0a50ab0a491e2885b44155215410f20875d46ba2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9eb0fe18770c3ffe1d8d0aa187c742c4a2feb056982a6c3ee6170b17988fcf47db12feb84328238c2c2a29b117984afae2c361e1b048d855cc3ae60b730f0585c6c3dd61fcb0ef58bcc415a61fc30ee1821943b1a16150b128550a79d7096b0b8d8818a69d70a49049882cc42bf128eb852989bb42bf120eb841d828c27ed715ff0462895aa6ed7091b05b985a2c3f96326a99b5c5e6c158e0b9c9eb5c289c2f360d269ab5c231418a5256b8b6e8260c2bfe17bf059f821cc2e0616a315b4499ae2dba096b068c830f264d70a490fff87f141292154904748cc3270d70a490412875e260d708a305fc481ae14921f2912e44beae169a172c9bd5cfb8c3d9e23aa9dd5cd2f451792bab841382b7267573c4512ae48eae2dba3a8b05298586c3c36091b058d855cc3ae60b730fb982bcc3c16178b0aa582cac195616ab0b35825ac2e36099b04458232c3b560a6b0bb587bac3f961deb0b058a4ac3b2e17770eee8f5145e62087912e94a4ae50562a2b1b15875e4747a30029b15c292412620d3106444a8ae2bca342b139982adc158a08b69a15c75e45e6209f915454a0ae2dba1d371c25827743dfa09990acc8eb2c3b861fc316e585f9c5e612dcb852485f9c7a960c410644832143ee216150ba4828cc1a4a2b229d65c29e4102a09e50bf3829243ffe3d4b0620832243ee216f10ba4859447e7a234b056985974186635450ae148d2e16a6394a9ea5c29247a32354b8b4482ac446d1394b852487ffc18821641064487dc42de217490b2885d347e7a1ecd0f8e876342b861ff505464e12e2dba0c3d17c5821e4102a25d297c5c5f9c5e6225d30ed28f7e42c821615062087ef419120843195885a1415a62bf11a2082c341965368b8521857624d1715790ac24ea2e57a6388a9545c585c158a0a169145c2b747917095d1f9a4b22e2dba096b0b8d8d4f2711737730bf38c00c3a6e0c2f0b6e8d42c5e621e0b0ab98586c18a616fd057189cf26a1716dd140585bf42d0a0ae3130588ac4640a360b8620832224c1716dd16a985c8c137a0ad3142487c6c18421d730ec585e6250170c530b0d8786c12360b1b0ab9875cc16e61f730f058552c159616ab0b8d876ac10361fcb0ef58582c2af23af30bd28e40c15a53af38524858542b0a08330fb885bc42e92174d0ee4820a43d12164105668f7c410c53773852485b7411460aa306178b78c76662db317d985bf476623cb106298586c12363fe30ab982dcc2e36099b0fe582b4c10ca16150659878942df20c89069887aa41802174897d9c5b74187a156b0eb98762c17321f9906108fce25b6716dd0572857944e6624b30ab98586c18a616fd061e855ac3ad61d7305b98762c1a161f9904808bcc249670a490f058562c5e620ae10b708240466321d989399ca0cc14913b33852485b746dc60ad30bd282b8c18a6161b0f0d8246c2ae61d7305b98782c12d6164b0f7587f2c3bd60c3d1ce487f0c77a6161510198a0ce12620b310f7c480ce14922f31067085b843db22b229de9c589456452bd3843c8205419ca09e50e9b830bc6da525d38b0d82c6c2ae61f730ac58582c47c617989b69c29244ca608a30b9187f4c2fce300316a98314c2c361e1b058d855cc3ae61f730f058552c1596088b0b05855e42b0a1f7113c14b54e2dba16fd0b42830f412d6156b0ab9875cc3fe61d8b13c94994e562617e7180185b7457260ad30b8d87c6c2ae61d730ff98586c3b160c530b7e85a144f271799061085a2257270a490b6e82b8c18a6161b0f0d82c6c2ae61d730fb98782c2b16154b056585aac3b56081b0b05855e42b0a1f71067885bc42e9217990ba682ac413ba08630f448590476271e1d05664ac4e5bc6361305698b84c15c60c53058d87dcc2c16213d0f8282be419112e139a0985b726c2716dd0f8d8db8c3ae63fe30ec58314c2dfa0b989a09cff8c18a62a3d0b7e855ac65ea0b989ff1c586c163615730fb98562c2c161d9911f1c30841242168896f1c7d2c119615730eb9825ac2e361e1b10314fb8e3a6e17e712714db8e2dba171b044d855cc16e6161b0eb58294c57ba0c529271c30bc784623230f678e58c5e621e0b068585c2c537a157305b987dcc63da161b0eb582a6c40c539639b318294c2c3615730aa5875e474793663845182a8c7f461d791931c552c1696174b0ab982dcc2ee6161b044d82dac40c72a3d05694fe8e149226a306298586c163615730fb98782c2e36099b0b0582b4c4a7a1f650f1285be4196617490f54832224d4716dd1e518238c187a34a304b54f28e15a6171b1a51c55cc3e9616eb04f587fac67d21ef904f28de242c4a1fc31591c76342a8533239810822ea464709050f678dff463da343d170e82b4c2e360a9b0ab987dcc2c36170b05298314c5e621ee31dc14f08e520630030f678e30c14a6161b0f0d8246c163615730eb982dcc3ee61e0b04b585c6c47ba088b0ef58582c5e623ec30fb285c9472393ec38b6e8cb0c3dc60ae3061e8a0f415a532c39246833942f4a0ad31f9e830cc3b8538c398a18314c491a161b0f0d82c6c3eca0ae50bd2855cc3ae61f730b8d88f741116160b05698a50e3fa63f3c98a1c29242dba09e30f7182b8c4e7a2f311dc182b4c10661fd30b91830f412d6156b0ab9875cc3fe61f0b0b658b7d44f073f3d0ba44ee0e149216dd0b8d87c6c113615730eb982dcc3fe609eb0b65875ac5bea0c3d0ba4826f4194616c91e81821e418f20a790fa785d3c2f9e09cf0b4782f3c12ae0aed055887a24174208610ae78253476f93d03841182f3c3b1a2503854e8773a720717d30ee14a40e2af2154b05a585d2c2ae60b730bb98586c11360b6b05298314c70060ad305718c00a700717231ffe8c00e199e0ac504674fff62dba1ee313824dff6149229bd179889bf419f208f90f128294c2e92161b058d855cc3ee6154b0b05875e43ee20c88937ec292442fa237d057188ef42f4a0c530ab98786c15961d7305c28222c3ee21749192e85ac456f93b7d905e8a2f256fb084119bec78741851237d8ff7875e42a96) (ReplayFast.packedGroup 6 0x1deb1ea282b3c528d3e4f85ac8993c2d3a218e9327c754c3ba6308f0eb2833342b2a08a5129b824dc3f1e260f0ac74c13e10021edd0b6182c5414e632010ab38fc5c10b61fe9040c854f419f616a716b24e63e2ec61e5294c7c863c2e9d318f9c1b82b22431f308f1b478aa3c109d368f93ce82f6c7702313a9547c20043dba16c30b40878f42a7a0a8304fa826741869308f8f6e8754c2d861dd31507875942b2a16a510b0828c42c62279d13268254415221e3d0a9e8213c186a0a830b5a82bd24c1f32970b478b7da541f16490ea98774c3aca1e5d0aca82b742d4a0bc710b085e6c146208bb1ef64dfde12ce0b670bcd8556c17b60bc70f5d88a025bef3f171900894dc5e8a37bd1b6b8815c6bae2677127b8b3dc45ee0cbf05f6878fa45ef1ded0ff6831fa59ef169304398a3da49ef087f0ef687cfa51ef33b70b0d8786c163615730eb987dcc3c16154b056585aac1756096b04758232c2c162f3105a68bb5c742e0ce504f28a9da4cef160f0ef68243a54ef16dd15db8fedc187a25d31c3b8278c50ed3877903b8a1de3af20d1913b6481de2de20b849fdbc5b8c3a6a09fd0b9685bc47fc52bb79d6b880da676f39d704b5855ac3ad60b6b0ab9875cc16e617730ff987d2c2fe617ab0acd8226c2e9609ab1d9b82b4c169a1f9d0671832cc1a5a0b2d0fb285e9418ca0d2118ab87bc2766f092504518214c13c61d7913b68d4de3a8215f8929bc59243aa6298112328fe5c14b61dd3062d8759469f61595056e82ca42aba2161056489e74706f08bb04d285e6c180d20379bde8815c6dae0ad30b8d8226c2ae60b730b0d875ac73ae35d7856f877b42ebd39d78b6e8bb5c14a60c530551899425daf3a970b6e4db5e2f7e1ded059f4eb5e2dba1d530fa985ccc3ba62e971fcb8def440ae0ce30fce8c55c2c3615730f058552c2d560bab04b58266c169a0cb306968f4ec3a6a0aa3061e4c55e6d2e096b0ab5875ac16d615730eb982dcc2ee617cb0acd8342c1136174b06598bcc419ca2596902bcc25c127d3f97989d85a7411761eaf0bcd82f6c51793397857187dc410a60c89057c856124b2f3a170b0a8b45c1a063d3b05208bd725d2f169d056f4da5e2dba2a3d1d4bc340c3c060c3c994bc2f9c3e2e0a97040b8fc5c3bda32011dd54a25e6c561636984bcdef43bda0bbe9f8bc259c3ace0b670bcd8296c2ab60bdb062d87aec79d92d178524858547c2e0ad30bd2831943af236dc9f0bc228c4eda08530b82875e2742f2b5b14a382d4c17a6092504518294c2c361e1b048d82c6c2ae61d7305b987dcc3c16178b0ee5825ac2c9608cb0ed587f2c3bd6160b1a758bb9c2c861d8d04114bb9e149216491e3387fdc182e166f04ac8bcc459f6161504308569414de2a67069782a442c620bdb041d85e6c3cb608bb04b387c1c640215950b5282b2442c217290b7685d2414ca096f0b588e99e2de20c889533c790c2c3209d89133c25643bb13c678b6e87b743f861dc305c687e0c3c860c330421830f42efa34c71ad38283c3bee160f0bfb8fd1c3c1d35a797988b3ec2c2a15a514138829c664e320104b38759c16ce179b052d8556c17b60c5b0f5d858c44cf63ced054887a3a414f08010f6e8315414aa1f5f0b6f877b478c933278f6e85b0c744e375b10138296c3c7a084f052782e1c164e0a830f6a877b413e93a278627858fc2d5e0abf0ef689194517a15950b52882f2504f1db11813c290417f120278f6e8dd6c14b60c5b0b1389574117a0bdb0bed820ec2f36085b0f2d87e1c140e08470f83877d42b2a3cc7068682a743caa09d51c28878fa798f0a91064882692698f1edd05f385c5c3e2e0c97040b8fd1e6eb60a91052d858c42c4e0bdb0bed822f42f36085b04ea87e1c108e20e094a3c754c64c62de3153d8fdec5cf63c470ec68774c520e1733122c4f11e5cf61d8d1483855cc3c16096b0b8d8266c79d60ad30f0d8246c3ae60b730445829ac3dd61fcb0ef58770c1402218704ce8325a430f0a490b6e898ec5e6220870aa182a8c3b7a3d3b0b0a878942e920a5d06598f8f415c61d789043c29243ffe16250b0a85e947a760c650ebc85a8c2e921f1d0b58830a415b21ef89483c5f2c2dd609eb0b0d8770c14a60c5305518550c2c4a17e70500829242dba263b137d82b4c3e36089b064d82a6c6dc61d7305b985dcc3ee60aab0eb585cac2e160c3d0afa8bcc415fa1615122e876a41352098c937dca8f411661d6b0b0a82dcc1a162f30967dc26c47a3134fb85e38209c2f361e5b045d820ec79d93f7b8b248259c3ace0b670bcd8296c2ab60bdb062d87aec146216310aa882b241922267b0ec68b9ee4cba28dd1e75499ee189e0cdf1e764a9ee3fee0c170f9b8c2ec477616a30551879bc7f76157304f58eeea7f7716dd04b5830f463923bbb8fe187634153a166e91ddc754c14a6161b048d855cc16e61e0b0b8d87f2c3bd62f31056985ccc7a761dd30fe18585412ce1d8d0b1285e6c2cde28bb9c78834ba61772f3b0b5185a743cdd2f3b85298246c16e61deb0fe187634133a166e9e9dc29243eca17a506328866a72770ce305718587a627716490ea9876741666239d0564498ee141e1df70ffb8754c7bb615730b8d8f3ac7db60ad3048d85ccc16e61deb0ee18290c188617f70f0782a4441b616309eedc27ac2c361fc3052985a8c121e1d8d054e8783a7db716dd0ea9825ac2e360c3d05698c7242e661fc30ec68783c6eb60a5b062d8957441b70bdb0bcd8259c71d1375b8fed8afb41922163095adc8ac464b6355b05fb874dc6d35355b852485b7415c216e119cd855cc2c360a5305518a5a4187a2bf1158c4c96e124a08a305298586c3c36091b0ab9875cc16e61e0b0aa58232c3f9634eb0bf38d66c17ed339b8f2585c6c15a60865045c4d66e14922f310b0a876943f4a219b8ebc85d242d6215f89b4dc5b747a3609dd05518a6c414a62f310b0d8246c2ae60b730b8d87f2c3bd60ad30ee1821944932161514f88789414a230989e8dcafac14a60c531e7585a8c2ae61f0b0be5831ac2dd6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x67a1a890855fa8f4350a10b4787b743aa64da127109df0414b60afb0fe38bd84f4420adca6d0c20042c921d5305648d6d411760cbb055d87aec2f36085b052d8556c2a760bc7067d82d9c10920c49056e829c42d3a178127908268415425ca10ee98759413662aecae50c7b743aa60b830bc1876e2a943179905c2592862dba171b044d855cc16e609eb0eb58e382a1431649399082b241176179b0623958829e4308011ce88263c10e621810bc085ebc3fe2512104b75cc86aa425e213be058c862c921edd0b618557414d225dd0aac8c372aa430b4f043996484153a6120ac90c77c417e21d8f0f2794486465a3a2cb090c5b0c10923c15059d5788614b60a472b105388672da156505b7558862d860a9d0ea6518862e8a0c52bd10c2e0c2f0650c0b510c5924ef820ac9045d87aec2f36155b05e382d9c88420adcba10c3044185154218b5582eac5f554421b8c08754af0431edd35e08754ad043164904339cf047ec150218f6e8754c2aa61e530efe8248c2d660a92bbe0c200418b60b3b0424831242be22040b5e0c788c12461e52b9e0c592414ce1e67052d8556c3f8e1f3b056e821a4109155c18400859243dba1d5317b08296c2c760b3b0b3d8769c14ce202d0424831242be208690ef885ea43ae20add0ae082f1c2f8e179b042d879ec11f6096705bd8774c2c721d592c60993063ca60953063e85d8ab1831d53050982acc2cb217b8a860c59242f3a095d0534879fc1772163505b78903410a2156b122087a32b6830a930f295ad06100216c10eb882a743d2163418b24875ec16f6179b042d822ec3a760b070564915065d9a0848bca0c78a418915941869485922d283614124a0c24bc3b8a0bf6a8a0c255467fd61418f6e8754c94826f810f118248c111e17ff04b98307475021e533520c296c14cd4a418b2487b743a7a0b3d0eff87c3c12e60c1d1d408296c18b60b3b04248312461da24ff05ed820ec2f361e5b045d8209c799a0ac8b7c0c59243aa67c0128809fa04141e0a3f0b6f825cca60229811bfb8b71414b60871059d8299c417a0849051885ea4159208bb0bcd82f1c15ba71818b4e820b43ba616b30f295fa068502097319008323c18fe09670eb385fb42f360a5b16e282f6c2a760c5b3140cc3b410914281a4408323c3b5e0c7f0bf68a6045b8a0a5b127f8316c1676205f19ef52206a6022981052d8316c167647010bfb87abc5b8a08490438882f461d94701ad808817c17ed5b01a180893fc5b8a1e9d048754c0617da0c1d048750c062c927101048782fb4417a2465145e828c42b2a0c6905648c1342d3a3304b880c307467bd51018b2487b743c7a153d05a78293c3bee09730bf68a6045b8a0a5b043882cec417a23250424828c4840317a905645f00610021edd06668db7c57fe168104c0878f42a7a0b4f0efb825cc183a298116e28296c49fe163b0eb88ef34794a397495ffcb7fc17ed33ff8b1a890fa47ff1eed0589876b25bff16490f6e8e3fc2c7a093d051f825cc183a298112328b71414b61595059d821243f5224ff119282b2249ff1e290b244e3fe2c92317f0ed7825cc183a298112328b71414b61595062d82cec109230ed0fd482f6c2f3608bb1b5a4c5fe10021649103f8c80412ce1d6705b385e6c14b6155b05ed8316c3d760a310b188993411222d00903fc86fc1122163105ed85f6c2f36085b0f3d8259c16f608a70ece8754c667e1dd30eac8b532437f08010b248cf7c183a09ed0eaf82ffc2bfe1d7f05c6898fc5a7e0a310b18899341522373f0aca8827c1a0d373f8b24831a41592336b045d4ccfe3aa63f171c308afba5a7f16490ea982f6c1076179b0f2d822ec12ce1f071d6e82b224c7f383f0edf825542c6a3eef0fb7821e45ba2243f984f8d2b2707f0a9105a1858c417b617db1f7785e6c10b61e7b05bd8ed0267bf164914c08b714779a0a5b05648d634167608bb04248fb7e2f360bdb18764db7e112a092f1dcf87bb4530237f7125e8296c2c760b3b0f2387d1c6abe375f050787d345cbd375f8400859245b8a205f0b1487a04195e08a50eb84d57e100216810f47877dc2d4a08a50eb88b7125cbf08010ea98817c2fee1ea50b528774c42c216130f2e828c44c9a15ad055085e0240bf164916e2821242c52249f18764ee7e1002164905fb83074530224651bfb8b71414b616290b1d824ec16760a6704248927c146216310bd482a842d821e091512875c2493f1d53059988582513f17551a564c27e6c2a0a74904fc5e6c7e3f0b9b045d8b4026e3f08610eaa859d2763f365d05694ac7e13d61deb0ab982dcc2e36091b05698294c18a608a3130f82294115e2a1f04d74987e15de15ef150fc5b8c5915321f8b6e8250c74ba08230bde8854413d5381f84398deb41045301f8b5782cbc3b5e1d8d0b51821cc77df28dd05294afbe473a1595126a87c1c12a21e5b1075497be2ab208fb05538c37263df0bc714408d3ea7ddf1ea511ce8d6346d1d26ef94c0891946fee0a5b062d827ec17f60a8704c382e1c3c8e0b470b1382c9c14ce3b6f1cb749dbe2cfa0c049db7c5a3c69f62a350ae748dbe2c921d530ee98759444de15949cb7c59243aa63e4f1be78774c2e661d650aca828944c5e3baf1137cfebc2f8e0827042d8796c140e083b04d2824a42c613faf8b2482b741652155d18c74eebe100216490f6e8754c774a0ca505648858411760cbb1cd2858c42f36085b04668336c158e0bc7067d82b743c3a09b3105782e744aba1fe9040c856e2415f08010f6e82a742b2216810b6082704185a0b230eb1822f4599a0cbf0f9f82a7c167e2dd10b1f821cc12863fd89317c20042c921e8f05578d3ec15ba0b290f2e885841462163104a885e04138227cd1e324df3e10021d5305e9826742d1e169d05998c4ec3c661d9d0aca822ec2cca179b0bbc8336c17b616310ac885b0413821ec10b028b714519e298f063c8833a519f160304fa8b742419f08cf0497858bc769d374f84ac88ba413d53b4f843987b3c5a9e159f0bdf8a51a5a9f16a305298246c16e6) (ReplayFast.packedGroup 6 0x88304a9585263b4a0cb8a0a4c20042c9209670eb382d9c2f360a5b0aad854ec18b61ebb062482124e493178105f8989262f620ac8a124c2924124a20810ad185c14174a15f905d885d2288931edd0624854ec2f360a2704b39de24117a32010ec885f5419a21de120f05de262c9208bb15828f0828f131ee331085ee262c920b9b062d85e6c14b6153b055d90e2618920849043882fc415914d898ff083032eb1315450ee285b14138a62110fe1827ac3bd6157305b985c6c1236092f0f718238c14a624e9047755a262e8a08c5055b8bc04116d5a898b718338cec114a899f0e85652e5131ff10bc054a2618921e2917b050a262c921d53055d876ec2e0e1d670ee9875943cba25c10aca8f874159148898f6e8589c14ce6089845e8254c18fa1e52af84c5e6c144d6f098fb4833429e1308010f6a829c419ea47098ad085e02f61315630b388794c18921e670aad87ceac6131785047287612fa13179b0a9d5742618c21f690444534262e660ad2ba84c5b3caa1317e704e79c8228a13647131385e4262c860ad2ac84c55cc165615f4a484d3ec43f7a7b5116458264c2e4617e5047287b949a217609a34898642ac1316dd3d9887f0c3aea09eb0ab9825acb96172098b6e92dc43d0609830ac18760c2a9e09ff0aee877742ea61f530aff82f0c10e609eb0af5877ac2fd615730eb982dcc3ee61e0b060d8592c1156081b04958246c3be652f10fbc823147ed60ccd3778875d42aea5cf10b1a85f5c2cfe15410ba08755415da15d90f5f879346fee50d1129b8d5a42e1d6ef1843087e84daa2170f0beb856d42fda50d1042087934141a1ebea978c77bcb1e21d752678855d2b9e327450aa085b4299e316350baa8218c2f260a530ba28304ab1e308610fd085c3c2fae6d510ada858d42cfe08410520827b42bb20a0d0ad787afc114a0a910f268ae4296e34bb10497821cc88e26a7126b8975c63c6a7b3136a8535c62dba7b310fe1827ac2bd61deb0ab9875cc16e616ab04b5876ac12360c3d0ade826f414ea179335d8831043d9a0bcebd38c5f4c186615ccb538c5b74896264712108989c62dba7b310fe1855d42bd61deb057e9bcc2a8e37b310aba591c6f6623954a238c208c13d615eb0ef5855cc3ae60b7304b585dac12567ab105e793ec6af621755053a55ec62dba15b505209fac419461fbcb5d8c58b42e994bb18b6e83334b9c2633136589eac4bd6279b11fb28208c4c8a09eb0f1a88542f36316dd0b8d8226c2ae60b730b15875ac2aea7eb18f1a830f2bd6346b11fb285c6c2ae6162b38f0875d28d6371e11f8c5eac62dba08730411899147e3209eb0ab9825ac3c6a5cb18faa830f2d96316dd3f989a2c410e642112258c5b742b7a7b310eba5a2c62dba40b1061e825ac4d821d6aa058c310ca3c17f31bd98878d42ae96f318eb982dcc1036091b0bc98d5acb8217b318b15824ac2ae60b730b8d877ac5e8163318b6e9f244f6a20b4f0eff85ffc146e46311fb285c6c1136157305b9858ac13d61d6b04308323c2fda50d10f26876fccc627751061e598c618860bc2a318c29242dba1fff2f6895744104609eb0af5877ac17d615730eb982dcc2ee6154b04b585c6c119608ab053585dac1036092b04158218415a60c8f0bf6943443c9a1dbf3ba8830f42aaa08410620829043c1a1fbd044e98e443f4609c90f7c858542f4a1d78aae8d63442dba69d10edf8310c842169d18f26899742dba096b0430830f414866940af68d6344eda208612ba85db462dba082304f5857ac2ae61d7304b5822ac2ed60861061e8323c2fda50d10f26876fc2aaa08410520878343fa61fbcac68c7f0c3bd60b7304959dd42a1a33a8116e28296c10e20c5b059d882f4c50177518f1a9b542aea31e430b2192784d2817b518439935442dba1fc30ef582dcc1256091b062982bf4daa31641053a535462dba469130c882d4c49ba42110b6e8a864a2a209bd1df7545462dba082304f5857ac3bd60beb0ab9875cc16e6177305798562c2f161e4b0595832ac12d6164b0ae5822ac14d6092b048d820ac6d2e0a7506298294c14421f33057185ef43f3208412ec898e443c1a15f50b4696e4472ba3299184c834943cb15b918524825642ca2368b0f2487c92c7230a490fff820a411395d91852487ffc2c2a2af90f2c89484e322168d0afa878341392089cb8c8c292411521650b0c8c5b7415a6371d0ab9825ac59160c3d05298d944788146918b6e85c6c1136157305b9827ac2c361d6b19788208af92317e50ff2823943dca08613608823142dba51110411827ac2bd61deb0ab9875cc16e61e0b04b58266c111608ab053585dac125608410b208310414820a750f1a830f43f7a172304c98b22c9a23651106595d4467502261104245944614921fff052e85d2418521f1d0b8682832a223250306218590cc4221fc304f5857ac3bd615730eb982dcc2e36081b048d82b4c10c608e30bc9588462dba4211861e8997412d55c118be98218ad82316dd051b821042c820a410fe1827ac2bd61deb0ab9875cc16e6096b060d85c6c133608ab0bb58206c12560a750f1a858d4187a79e1157c87ef4c2821e4d0edf884843c1a170d0fe987e8c15a61d450409832caf3c30a4306219850493c31e4d0edf5c7862aaa51e1854e876fac3c30ba90ba45078610021edd0624854ec3a760b3b0bcd8216c14b60b9b051382d6c140e17070bc0822f42b2a2ad10be0573863ea228d13ab091384bec154e185fb83314125d44e1843987f94142a6b610647523862fc216d104f982dcc125647610eba57d863f423cdd0ab98782c4e8a341923b0c550468aa16d0adb0c7da4d6c30c61170c875d42c56092b0ab982dcc74aa09f318a05358663921fc2bab0c59243dba1d530bf687a748f421f3d04918348c2ffe176f04399e184159277c10ab28296c3f8e5261056e82a74c2421df105f899e841a3d52618b24821a412ba08490abf854ec465a179b1d1685fec2c8a0d1ebc30c200411760abb0bcd8296c2a760c5b04248312414e221810bc08347c3fe2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17331c0f87e0c1286787904575d1e64e3215eaaa3cc2934c8f3175f3d98829d2f0f316490ea9876741a521dd30f1c875943ab140798b6e825ac2e36099b1314830f2ef731d530ece856743ba61d650b3756ee611460aa3239c52ee614a60c5305519fe62c773161b048d855cc16e61e0b0fe589d142c2955b98b518294c7f221eccbcdcc74dcff3238dcb4dcc27bc19463beeb8dcc29242f8a08250acf833bc2d4628eab75cdd4243c7e093f0b1f8a1b451c146b98fde82fe43ed61773066552ae614921fc304f5855cc3c16171b04cd85d24f4b20ad2ba5cc7f0cb8b264b9922c827aa89731d530624854ec1676179b052d879ec12ce17070eac85654de731d65150053ce62e8a08c532b48bc042ddd4739a6b098842f6731d5328ac90d643c661e52b99cc754c2a760ac704338312490721e52b69cc59243aa60b290f1487a743b3a1595392c85d8c3ba60a9904b28f832c273155704a187b5afc7308010bf8826843b721764bb1cc754c2a763e410bcd856ccb473096715005a8e6f2821648a51cc5924e4731707052d82cecf281423984008f8745ec26821052d858ec167647d906249516415026a210eb8520e63c66082d05ce540e62c921e290f4e831243a761f3b042d8556c2b4e1e671cc751f6610021edd0ea98316c16761da70533922242f020c490f29828f412667928baecc2924aad276590ed78253412860a371c8a8208c142209eb0ab98782cbdb3174913a293b663f220cd0bb6cdd364ecb2356b231092b6414b67cd934ac52b6618b60b3b04248f5b43be208eebe6cc5c1c2b2a1e6504ce8307ae9b36b59052d85c1c2b2a15650f32983648c420cceb86cc250c14222af8b06cc2924aad21f6f04a688084146e174913a287f0c10a20c11195685faad6b30c5b059d8f5b46d9a0c53049750d662c926959052d82cecef8208490fd485654160e085b0b6382e72d2b31d530b838759c75b951598b248299c3cce0a5b0aad85c1c3e764540bb2cd55a4149a1dbeb32cc592497927940bd2cc319494b15a598aad87cecf2814a59852e832cae4b316490e9d8216c16f60d290f1c571663f860cb317b2827aae8b30b1d0b19551662c920c490ffc8794c10ce179b242cc2e6c117650599eb682b22c0b308013bcc85922ff331f633ac48d974145e5498bbccc2fc43fe20ac9045d82aec2f360a5b0a9d8316c706a1780b1ccc59241092153b0bcd822ec2c8e1747056487d3412ba15acbcccc2574179a15acb4ccc20042c920d07058385c1c2f36085b052d82e6c117615a7059d8299c189208490f299e4a42f0215f1056487ec410e21762be4cc21242a76179b0f7d85fec6cb15499b7b482c54112a1e2f244c5626618927be90424522663f9e08010f6e87ffc96321fe9060c8253c12e6320105a78559c8f12085b0ec787fec14894b198b2485b74d7d2432904b98c80412ce1d6705b385e6c14b6155b0a9d875ec18b61ebb06248212419627ac93df495fa43afe0b1f062b9e524bd9217e30569876fc187a096b0eb5855cc16e61f4b0be5827ac1a1608230fc185f4c14661e430ed79c06417de68199eb687ec4159170198ea282fe42bf20a190b82824e42c2a0a9113a2828daafd34789310885b8c2c3d7be98b249fb2443016be98fff977a4105e0973040e832fcd6526210aef4c5b742d264789310882bf42dc608e30fe19ecc4e5d23201040e827b42fda0cdd04b38559c3ace161f05df85e6c10b60a5b1bd682f6c3ff60c5b2e745cba63ffe0a7f0af69eda43a7d7ce98ec8879a2b9d336cd0bf3963a4128a2ded2874821645e1a1f4eac74c20042fe21df1106685e02a1d3080104a28b7b42d420a3104ab5bda63c5e7768a7b4c29442e917769b9b487f3c3ffe5b6904175eda6bae21574adb4c2074183a70a90ae75cda63f9e6368a9b4c2314b51163698b47975a286d3174905d288202bad350a93ab490ca29ad30ac31dde5d5a6f2d26210aab4dc2a4197d6569ba848207a8ad33021056e5e5a62dba177d057e87f0c13d617eb0ab987dcc3c160cab0ef9999a4b4d21ee30497599a614920ae10f7082a32b4d370a90497820043aa616e3047182b4c17a66aa93bd49bea41092153b0bcd82e6c2c8e174704b38774c2f9e7aa90f2e85e042b5a0a710fa65bea62f9e080906675dea63aa60c490a9d82cec2f360a5b05cd831ec2ff6174704b385c1cb2921dd328d485d5c2bae0965040487974f55209451dde829643d724288a8d4c20042c9227450be78333c10127aa904b285e042b2a0b2922245eaa63cba1f3505d65aaa610021d53040f824fc101208490a9d85e6c2ff616870ba38259c3ba61e5d04b282eb4128a1da1055a5c2a63d6a7508a854d6724a2527d292794994a2be530a5b062d8c3b29e5362110bbe85f8cdb924bc904249eb242f9d6b298b6e82bf4f6620a750b20855d286531fff04175f4a615760a5b2294922229a530c7104675d4a618927ac90424594a6d2520c48a294c5df4c42179298538831c42ec569298b6e92f242efa4210a894c20042dba62110bbe82bf491127b31052d87f6c157617070f639b72497920c490424930a43f0217810bf88207c3f421574a614c20042c921fff381485e042f6277c90564877c43c3d7029840085924154215f10bf882b242eae0a290fe85df262c9248c90bd882b245ec21df10f2685d5a97931edd0a9d87cec2f36155b05138799cc1116dc98f6e82e6c12b6179b0aad8219c3c4e6088ace4d2524fa920a5b055d9932418927cc904245fb263be26248af64c5b74f29217e30569830f42c8634c504b55eb26100216490ff89c922959308010b2498d24149a48c93a645f326d9920800ae64c56cc3ab96cc98b2487e04e99317810af88dad2c9931f3b2ba48556c11061e6704a9523262c921d5306248212414e217b1056487ea42b2a7749859982e72ae931edd0a9d87cec2f36155b05138799c117a0c8304a958d262c922e0d29445f5263dba0b9b04ad85e6c2ab608670f138b0d412a579498ef198842b293094d14c05a5262c9a236ca4a4c299c9112) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b958b2487d242d927de50bd987ecc10e60c1529f290ca4ab2a092ea6cac2b44eb2b0841066855656afca6a150617932542b9d59958fd8831242a761d3b059d94a542f36085b052d8276c3cf61efb04b387eec3bf608a70ad387f6c2e0e0a47204a54a562a761f3b0bcd8556c12ce1e67298a53256da2a162f0f4e82b3c15a617cf05e787eb44b5a09570f26945043b9d409584008754c2d860ca50b318258c2b2a1dd30ace920149a8a17430eac82a04da7153158ea992e147c3a67c5150057456cc620c3cb68ac5924d54a59a50f148754c1892153b059d87cec2f360a5b0aad8276c2e8e1fdb05238799c7c3a15950ece8774c978a1ff126a2568563f422a14b50ade054144e16270f1385e6c14b6155b0a9d8341c158e0abb04ad8312495920848bc0ada8e42a760b3b0f9d993242f360a5b0aad8259c2e0e1e671f0e99f942b2957e59f0e95212cfcb1edd0ea987acc3ba64505045e878cc970953e5a1f290ca2c7cb16630ee950f967c3a7564bef2cf874e5c95de5acf2857dc3cee1737045b8a3747baa08c51ceb56796e74a76e505d787bbc16ae75a505975079651ba4bb8bf72c59342c615ee59c0c821aaddcb0a7d0aa953b9618f2174ebb72ca374adcb08c525dc59b962c9e093f0ecf825fc3cee70a8a572d93043db972e5b8e294714cb4a4329347287a74d9cb64e50ebf824fc12da0bbeb272d6394197e1fad063f5639614da28ccb472c7a74eeca46650ecf825fcbeca756525b257d9610f20c79053c99592eecb1d5f05ff9d59496ca0879063c829e4b2c94b658b24878a41892153b059d85e6c14b609670b8395592eacb158d2a425559682ca1594b2b2c25bc2bae716504d7565963ede1daf051b9c596129a333f1ada8da3a82cb16493d329e502bccb0c57054b821b42d2d76658f7a9599619ea0a7d061a5199610da0bcebd32c59243aa6153b0e9d9d8e42f36085b0526825343cf60b7b0453876743ba61d650f0e834a43d3a1d592ffc94514df4a57a52032c57fc2cfe086d0bdf5be962bee0a770436879daaf4b7da539d2821b42d7e096f0aeb9d694135d73a5851b876fc3ede75a50ed75f6963d5e0abf04eb879bceb4b0851101098692cb4b6aa52cd29ba942b2959a58b8395c9414b671a58bd882cec189161a593a29069612860a113b5257a965ab2086eb752d9a943f024f24bb52ce45419a156a58451858cacd4b1d530ee98767486515aa593a283342d54b096720a485e6c3fe262a58a9d82122854b16c30b48822443a996ca58f1a83232994b1dd5045e5d296129a0956aa52ca3743f2564a5852485f14104a0cef0b51857e2914b16dd0bca87e54191960a5b7928573a814b0bff043f825b43e7d6f2584b682f3a9e4b1d530f599ec92ae4b0801068388e042e0d7b2584008754c844a08490a9d82cec2f360a5b05cd8591c2e8e1fdb0b838291c2f0215950eb2856cc2b5a0bad0fa687a843e6a1e9d0fff85b0c19fe16ff0acb875dc3f3e156f0e9f821e451a20bd70fe8828c41922154ca112c20042c921ff10bc082e6c2f36153b3ca059096100208670f3385e6c2ab60b9b0f9d89602a04b0a270b138789c2f360a5b0aad854ec1576095b3a9459f163aa60b3b25e48296c3d662960a5e2c7b743aa61eb30ad992f2412a60bfd05d65b7162e36099b1a345d71614921e0b05d585d2410ba08acace2c2e942b0969c584eb87eb42bad71c5ac8294716de8a4328b0e2d5214f58a72850ea9993142da67c8505099a664783a1f4ebd62c2004150217b10624854ec1676179b052d8276c3fb617070523856549a8a40c4b262d03149d0a08010fa7983142f020c5b052d89402c18b17f13dc2503163aa617b12b4283122de8b0801232282a042f620c490a9d82cec2f360a5b04ed8259c3fb61707052385654ec726e4526a2c5924f90a0a130eb2993241a52159d38a285d443fa171458b6187532a28b0a49067087b84192e7c05040b5b91654021d52a722c7b741a2609530bfe879128c8b16490ea99ca14ef0a16d33e428284cd33250390aca87ec412ca1d650624854ec3a76179b042d879ec3df61fbb05bd877ec114e1d590bbc834a42b3a5ff916da5de163aa67b8510c08296c66397b85b6c287674e7096b858fce97162970b2d210f6e5ce163aa650850ee9821c412ce7d0906245b6163aa61fb10624854ec3a76179b042d87bec12ce1dfb0bbc8774c2cc60a04a0c2c5d5467fd7e85840085e0460321e08a742c754c109256858a9d99a162f365a38a342c244c196a1dacad42c2cfc54da17d6a542cd91414e972858f6e828f4f90a1d9d23825f2162c921d53332c87acce4721594aa42d28e42b2a7639351c5e21617161ecb2a505a216149209f3068597b62a10b1edd0ea98774c8e0a09670eb3828f42f360a5b04d38ff328e0b08010ea98774c12ce15670eb385e6c10b60a5b0a9d85e9c18b62181244482124e5120a92a282c318c19061552ac82c7ffc49fe0c490a9d874ec1676179b042d8296c3cf6096705bd8229c2e0e15953c0292814e40a082ea502c753c86f172058ba293012a40b0943041188be43bb17c0584a18208ce8f2160ca602c754c3b3a1dd304b28333a880b094d0ae75e016151e43793dfc90ca2900b1d530eb2859943ba617790f1982812bff31edd0ea985b0c3c720c390a998d9328ff30ab90eac5efe6ec72158d2afc821e418f277b905fa8754c3b3a1dd30eb287564c2f20d2eaafcc5b74e3f20b950bca85c7c2bbe17df3d3c5c7e62dba41f906118efba83f34cf9052485f14184a0c5f0ea9876742b3a1dd30f4f825943aca28dd0bf78756414a60c530f71985e4643e1f2ea67cc2924f6f21d970bbb8f514e15209eb0bf582cfc2ae61f732ca4829343c161df30beb87afc2e9227450fc891de63fc20cd0bdbcc5b743aa61d9d0ee985cccec1209dd3cdc50de63ffe15f70eaf82ffc2bfe1eff062b830fcec72158d2b3c9d96417ea75d9225c985e62c921edd0b61876741a5278791b26830e2acf31d53043c9bce43edd7a798ea9951e411be1d9d0f4e8774c15be) (ReplayFast.packedGroup 6 0x75c5044589d14e84162ed849790bb62dba08730fe1827ac3bd6157305b9825ac2e36086b048d830bc187a1fff158f82b4c2eda16e30fc98228c119d4f6daeb68754aeedb16490ea99b5b4fb5a76750564822ec3d76179b0aad8341c16ce15952eb6c759474d96d6d8b249f9b43f5217a933e687b743aa616c30aca90d641a0e16d30bcd879ec4bdd7e6d8400859243dba1d530b6182b2411760cbb055d85aec3d76179b042d8296c3cb6155b061d85eec2bf60d070563878ec19f609070b53827ec2af60b670aac982d42b2a16650eb2878243ba60a8105509f8e43c6630110661828f415316bad9268919d4151e5dcd0f0a9c6b488597dad8ea9859c48b5a77c1052d82ccc2c0e09a4a2d6c5924159208bb0bcd8301c805971ad845287a948a5a0a710400859243aa60b5d0fe6942b4159208bb065d82aec3d76179b042d8296c2ab615870b5385e9c3ece0c5b10c082d9c2f021dd30ad09b4b42dea1db312088324aa15b08010f6e877c42be277c10bc08296c17361f9b0f538239c4bba179b042d8561c2f4e6d2d0ed98324c180624110b7a5b4b63dba16c30561890443ffa16f4a296c20042c921edd0b61982d4158e16c70f638271c2f36085b052d8796c11761e7b0b438761c2c761edb0fbd8329c15921d590eb89ad042be215c10ee0858e42e860a3d043e9d4d2885b16493fe682b241176179b060382b1cc16a402d8b3895f32ff9b67cd3be0859c414b616072be6c5a74134967cda5e68f5b417365bcd8bcd9af36158e60b4a5e6c754c166660b504d28571c2ab61e06aee6c59243aa663413a66856547bb20d07058385c1c2f36085b052d82e6c11761e7b0f7d82b6c14761fbb045382b24b1321d5921ac9d9d47ada177905e9878cc3c3a7c5523c692dd4d89a36cd212a5d3362c921d530ad287ea4159208bb065d82aec2d761ebb0bcd8216c14b61e5b0aad8336c187617bb0afd82b1c3e4e09070abd82d9c3ab21e1d3e2a92dd4d89a5c4d0b4e859c43ba633050b9994c34e74a08732ef290534763e0925059282cba829b424d1d8f8590c104609eb0af5855cc3ae6154b056587a6c2c660b93045187a4c4d1608eea126de8d4118a1eeeae26d1e3490996c4d852485f14184a1d5f0fab87a7c3e5e087328ea5a136b9921d52a426c754c3c3a0b9d0f199f1542da60bd325ba85d945e021f851b66989528f1b0a49067082b842dc20b490ecb8315c15ce0a97060b85a5cbcca08731e36889b2ab1b16490ea9854ec3a760b3b0b9d85e6c10b60a5b0f2d82e6c13b608bb04dd831ec3cf608fb0f7d85fec2d0e16470ba38289c154e0ba704b385d9c16b60adb051d87eec16f61dfb05038751c2d8e092704538569c2e0e1787056485ca4ec1a08cd36da90c3486b215950ab2878742a661d5928aa82a3cb5ea530d862b821cca289430d851287854c16a73b5233a82a3c14925af50b7082d243b2e0c5705738325c10e651d5291a8205c4bba6e0d8b9987874b269760d84008754c17e2095d20fa9d9d42d3a396d0ee99de24d7ea2f2d0bc0829c417aa700d20f082644114a17d9240698034f7ea7998a406c7c4cf931700d920885cd42de9600d8f6e8754c117a41e1044c85f6410720b7d0bba82eb4f7eb16590559856e2d7eb08010f6e8756416a20a813d5487cd43d2217130f89826b4117a177905e685f343b9a16f50b3e821f42c0a163904d2507d63aa61f4d31cc982d4173a09ad0aca85b4c2e6a7af58f328224ab5eb08cd36da935d485ea52f58ab2982d42b2942f585248754c3ab24675305a90d642b2a1e650f0e854cca2aa4b7530da85f943fca1ee53bba830943eae1e9f28ea87cbaeeeb73a50ba285cbc2f5e1757060f8214483494b758b6e8560c2bfe17d70f5f856bc10e60a113e02535d614920ccd39da919d4ecea0a250f0a959d4184a0c5f0eaf87d5c3d3e77d5043982314a3aa6f54bb3ac5a7486b15675851287854b4e94675861f821ccbd495a75852485b74f0ea09830beb87afc3ade0bc31010821442fd6174913a287dcc182222acbc3ad86d43fca1fff203a876fcc1b25ee50676501d63aa65235231a8774cb16a17330aae878742be259350f3487b5c3b2221acb9dac754c2aca6321179685654166658b4b6dac754c18f20a7912688555c2aca63211796897742b2a16d32c5a982d2c36b08010f6e8754ceeaa0a250f0a9df54e16a0b3305ae982d43ba658b50af88bcb43cd21d5939d287a84114a64d50b7a82de448226435045e831f4185958b5840085e0414e26b34b85ac21cc816a60b5bba48754a816b08010ea9948d48c6a1dd30b99855743c3a5535179685e04d66b0bd50616974d416c608a50bfc826442f815d358f6e828f418fa75358b5a85bd2aa6b59350f6b859bc10a221acac9ac7b74763e16430411827ac2bd615730eb987a6c2c660b231645830b42efa4ca4a31ac2ccc3aa57a358f6b880843f86274511ac82faaa46b08010ea9859c414e20b790bc0857c4c86a0b3304d2590d6100216c30f5289774653a155d0ea887a842d421fcd0b7a8311448220c9326b45df5610020a490fe2830943abe1d9f0fab87a7c10e628dd386a8567ca3aa1f2f12ee987542aba0a710bc0857c43cd21d910ea887ebc52e21fc2a8eac2844a40961d58400822943d4a25dd0aae9eb5417aa64d50bc08bcb43ab17ad5840087b74185a0b2305b187e4c147a0c7d0fb18278c2dea17ef0b5a85684f93164d58b6182f543baa1e910ba185a642c7170d584368314c14a616e30b518c87cdeab0cef045287cbaeeab1d5321ac8565417a615a50f328e5b42aca1e330a9985de43ab251553caa8567c3abe1d9f0bf7821cc10da5254bcaad8954e74a57a50502821ccbca95155840097fe414721ec10f4857956149216dd239c88b7413ba69b90ba49d82497721e251c9d98ee4ef295255946e8e8b2c4ab7c55212adb154e7497c55affc8e3343d216c55843994154719a0c712bd29f6948e72301f150c9a6e414863e44a82ac7a443ae25ff9060295e9415320cbd239c5de562bae09d704368a374edb1))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17730b8d8346c14a60c530be98aa72f64766e5369194c8cb50a7323ad448e372a6471e4d17b09d4445b8a3b912f945b48eaa121e3f059f858fc50da6eb904119648e2c864738b491c20042c9216dd321185e6c2a760c490424832c417e21ff1056482aec14b60c5b0bc0831c4d8460b95042a85d7c15be0aef04b6956e2d84760a5385485bbc167e41e4b211c5924117609bb2de182b22d0470be5046285d14151e0acf0f6785924e3860a5b055d876ec15925bc33672954242b9d5bc3840087b7417e2095d042498e642a76179b0b438591c2e8e0ba70fa6826b4180669c30f5082ad2d3871e6912e09ebd2e3870801062d82cec1892084923619b3943fe208090bc0831c411dd46c3aa8493ce2f5870a490f5a93df411020c81069882cc43a921777057b857dc10e656fd34618295c2f1a6d8333a1829dad187164904a6965245b8a7511052d8316c167630ed102f82f6c779a3f60b3a1c7d4414f228dd31a194df4149a55432ea182adac6871e7737d296a2418a55d438b2494094d54a080934a15550e2c927d8328129aa94f08669438424854ec3a760b3b0b9d85e6c10b60a5b0f2d82e6c13b608bb04dd831ec3cf608fb0f7d8591c2e8e0ba70bb382b6c16f61dfb050385b1c124e17070bc39d8341591784384008592417e21ff10564822ec1576179b052d854ec158e0c5b062482e742f020bd30638822dc3f8616a304f587e4c2ae60ae318ae5f60e3cee6fa51d165b60e100216490ea983334e6fa577d052b8293414f20877146e97b94fe060a5b062d82cecef820c49042482b242ce20a71045d87aec116e21810bc085e6c2ab60ab70ff88341c16ce70030f3b87cdc13c64f6d3bb687e4c2b2a1ea504518774c3f861733325c5fc0e2c921d530b6d8776c15761dbb04bd85dec15f616070b8387b1c3d4e1d67047382b24ecea0a250f0a92ff4156e70030f9b98c845e5a0b330ee985ccccc060c490424859c417e208b70f3b8278c3f2608a31d8f5980e2a761d3b0b9d85e6c10b61e5b05cd831ec3df616870b2385d1c144e0ba705ad877ec3a8e09270ad385e1cec1a08cd2c5a5c00e2dba1fff0428876943f8609eb0ab98792c159661490ac285bf413c60ae30bb69d82297fb1d530ef8821242a761d3b0b9d85e6c10b61e5b05cd831ec3df617fb0b2385d1c144e0ba70efd8751c124e17873b0682334a46a463537068774aadfb16490ea982f942fca5689046285d1414b608b7055b82aec3b7617070eb38bd84b2920ac90ac68293414ae1df10f32821dc2b2a08a5055285cdc3ba641a50aae9f3a29efb162f3cbe5ddf66a6e09f8abbecbd8414b60c5b059d82e1cd6fb0c492ede82122e6fb094d286854df610022f61125e8296c12760b3b04c382e1c1892084922bed26f4e511797d8400859243dba1d532b5e8bd8414b60c5b0b1d824ec16760a8704c382e1c2c4e0c49042482dc4bb7a65bd1dc88c3b4937a21810bc0875c42be21ff10ad082b243dea0cf50f5d8e78414fa155b0552822f416ce1dd30bbe8d344151e173333de95ef62f1a0956b3dec24bc10e644dd256e98fb4f1ba7609362e82f3ac77b0a1f0b0f9f6f610da286caedec200414e217810ad087f3419e965bda4de916f610021edd0bc085684ecc949bd840082a043b822ccd067a85ad417e208093d648cc8c749956bd8400859242b1a0a4d04a69563418920849065882dc4dfba0a2d05f887fc410120ac9045d82aec2f360a5b0ebd82b1c18b61781053885b042b820c711b668d344173a0bd3049785b7410e6663d311e82e5410aa0b170aef8237c15be0cd7057787fbc2d46453d056982b8ca949453d852485c6c153615730fb985bcc2b5609eb0b858273410462745068e820349db21748b31ec567cd89a64a50f528232c12721d730fc18b312c47b0a8f0617960f49ac2443d066787b8ca94a16a30467510f63ffe5ee50bb6560f6199e683d85e78773c119e64a1146e85a8cffbb0ad3057187e4adfbb16490f6e8754cd75a776d05ac9fc74acba6341372e90d7418e234d131ae85e6c187615fb0683856542b4a1fa90eb282b2415761ebb052d8556c13f6162705b38774c17a61e330f0e8c0443e3208bd0bbe9cb74a5ba6add849792b762e8a0cceb96ec21cc125d52dd84979e37489ba64dd0ecf8567c2fde28dd04368a8b2c9bb0a8f306e51376b33a0adebc6ec59fc7a8a091f2032877ac13c623c4b06ed3d74143e0bbf04f19ae14763d4f5db5ae8e4ecd8ba621106298328c54322050b5aedd82415a6086d325085afac6bb48590b2450d76100216490ea9991743f5215f121ac856542a660d07058385e6c10b60b9b056d828ec2f026b410ae0824e2dcbb16490ef88599479d1565d851287854114a1ea51a68859246d9a0a8f244e931743be20ac92e2ed6f3411756c5d843685f3a98bb645d0497821ccbf39645d840085924159208bb065d85e6c10b60c3b0f1d875c415021e08afcec59243dba1d530b94821a42be217a935e685e6c18f608fb05138259c2ece1dd30b9991874118608bd065e9167415be42eca2ced66742e666e9caccec5b742f2a08550f6f87fbc10da09e31d16889142e596e9dad4e8765c2d2e0a172f328a374a6d2356aad4ec29243f8609eb0af5855cc3ae61e0b0b8d87a6c185e2b1f0ba482b4c10da0b1d0f9185afcd13b16430b19522763abe1d9f0acf821cc10da71b8bf8ec20042c921d530666859c414e24a1d043487ea43be215f10bd49d9d4ef8235ad0bc0828943d4a0a5b0f0e87e6c12b61dd3057d8239c10b6155b0b99829ec3c4e36cd1a6882a3cc7da1edd230e8230c117a0cbd2cf6518763dba17b90ed98280c2cb14a1d8400859243dba1d530564822ec19760abb0f5d85e6c10b60a5b0aad8341c19f60c5b0b138860416ce178127b68565455da0a250f528db343ba617330461822f43c3a0cbd05478d344b3da63ed852487f14104a1d5f0ecf85fbc10e609e30fe1856146f2209eaacf6c5b74c5da1795042a82c5c187e1edf046f8335c3fde087304f187f0c13d615eb0ab9875cc3c16) (ReplayFast.packedGroup 6 0x86705b398f943ca5750b8ba29cdcce0a61fc304f5855cc1956610b0577822dcf415610ba5f992294e9727a0b0fb19e52417c67b09065e923cc3ced7a0b852487f0c13d615eb0ab9875cc3c16178b0f258266c115670f30ba48233cade64bf33a5c87d8cf2920be306829ec24197a44b311e0923cc2bae1e5905df94c8c148616bf0b08833541a3a1e0ca5f9c7b743aa61f9d0be794094d54a605935d98774c1092639905528598c2a761d3b0f9d8244c2f36085b0aad822f4fde71efb0efd8799c2ef2276f0aa955bce3aa654f32e2c87e743e9e17cf3552981643ba60849055282cec14b6170736d9855942b2954f38fb19e52417c67b09065e85f3c91e741b331cc5c3ce2c921d530b949296415927949055d87aec197a0a5b0aad8ac8416ce1dd30b318233a96e70a4d3a195cdce12e6320105f78259c3ace0b670bcd8296c2ab6153b062d87aecf2e776730624565ce4e1a1556b4b9c5b7412d60c3d0ef19b712c2e70a49055493652fce70b853c4282e4418420ad0bb39da0642c9156738b249df0410e20ac8bd39cd1044632339ab539c79e412ad4a73bdca87d3ca4e71665372e85654109226110b835b1ce94660a5b059d8299cf4656473852e87e443f860ba91132827aa90e71d5304dd856ec2f36085b06838559c4ac16fb38589922229f670a490572831942e920ce1057083342b7671f690f845aece3aa66aa51d365cece2f4a1584a9d9c5a8c3f2563b3859d82e1c8c657db38f2382d1cd3656db38b248b2343aa575b38a9d874ec2f36085b0b238751cd36708cd0616526ce2c92334504ae87674159141b38f6e94094c0b23e1d045e9ee543f626d850b898345418921e5d0a9d87cec2f36155b0bb38799c44295cb38ac582b2c2f321e84ba59c5b7414a609bd0ae1512ce10a20cb8bc59c58dce16660b32459c7f948fa570b3844485f94151160b39c0c8302a81670cc52b195fcce2c9249d30ea95bccef72a5322a799c7b7497a6095b3ea48556c1a262574ad99c20042c9264c924a49f5249a656333b6e4820042c92488925e4934ce14b60849062482aec10e20a712c99c2b242be21780a499c7b74a9a641332652827d28267080116669534c17aa1ef53b19c22d42f015633950c912c47e314633a5e99adf2f4670c4904389a882d46754d30aa9528ce2c921d53055d87f1c3ace0add0b4e87a74a3a54c33a5e99d0ce2c922e0d100690f4c18920849052d82aec3f8e0add0f14821a415917fd385a98790c6f5a1dc2a7e9c5cd43e6a08bd0bea85e028fa70a151fb285c6c57d22896a5e9c20043cc21d610bc058f4e14b643d38b138299ca5a55dd38b248754c144e16270bcd8296c178e0abb0eb382b7493a7159d04ce9474e79420ac8b0e9c589c14ce5ed2bf69cfb7c11755ed38f6294b4adda754d30f7a53b4e16461652bb69c334c3b2e17771ea28d0545e615ad384008add495a716610ab085e02a5a71edd2a69925242aa61ef504fa8300c3afa08bcaa69cb0d43db964d38b6e8314c14a616e315625a34e3dba1d5306898784cc1a708bd06318774afea71db11d3357d4e17ee0b45066753d4ecea6090f0f3682efacea7086d0eb68343af6a71f690bd085a22d6a7094d123252d4e3aa67b3905ce85b4c3c666252bea9c5924d0422f61052d8316c2c760b3b0fd38312410926a213ec9820042c921d53211c9f14c17e23d6d0ef8821a43ae20add0b6085f1c10b60a07212985b4c12666253a5c282a4a84a755c104d25f14e2c921d530564822ec1976179b042d82f1c3b8e0add0b5685acc3ab97053bd619fa4c2b1a2f61052d8316c16760c49042498e4ccf2716490f0a87ea4ab260ac906268213473c2163eb1c9c5924db267d938aca8ef3465b96d93902f82e342f1a16d6aac9c59243c2a1fa90564822ec73c2179b05ed8c3b4c32716d70fc687b5afd277a93049757a4e149209eb0af5855cc3ae61e0b04458ef12f527087324b183334c5260a8f38899c84ac52708010b248754ca04a6aa53dc49284c2a760b3b0bcd8296c117609bb0ba385d9c148e2f61056482fc412ba396d0f3485a743ba673132b108794413a2178105389f44ae6271edd0b89876cc3ffa0bacbe89c7b74117a083520f05344e3c6a1e8cba89c27ac2bd615730eb985c6c3d360ad30b2195a92e22717cf05368573ac2271f3f0536825fafc270b3f0536859fadc2708bb055d85e6c14b6153b0624859c414e2218104775284e70820800b909c58bccac64c12b109c5b74172a17950b8f8577cc8f14c138ae787b3cc82554138f9982b4ac8270acf3c095104ed09a1594bc09c5924efc616710624854ec2f3608bb056482a74ecea08a527729a58aefc7696323f194c8c69a147e38617821e418f234d10e9b8233cb9c677c13b3a9388414b61dbb0b0395f343d4a25dd0b99855743e9e15512144879a4563e0b710ef88570ce5c60ad30b218228c183e16bf05298278c2c6a161b0ab995082e5c7171b1b71855cc2c3e161b32d15738e100216490564822ec19760abb0f5d85e6c10b60a5b0aad8336c17b6153b0683833ec18b60b6706248212414e217810ff882a8413421fd10ac89f58c9eda09b921b1c5f642b297d638b37825bcab4665a2a6b1c2b4c2c8608a31fec5958e17ca0acf0ae787b3cd2c71d3738545258e2dba1d3736318308c144616230f9f821fc814a17930f0d8346c3ae617730ed5834ac665a08372991826fc12aa1ecd0620875d2d8c7682305479728c14f21ecf05678573cfb4608010b2496e8cc846179b0a9d8312410920bf10ff882b2415760a5b062d934a42f015ba38fbc9908c2f360c3b0a9d98e8e18921f810eb85f68ed9ca0c2f3ad194c8c12ad75a3a0d182f3aab47163524d15968e14a60c531ceb8228cd3470ce3158c5268e1a36177306959868e3aaa0a74a0d1c5f3cb5460a5306298773c19c616e30b1a82554950a2c8aad51c346c2ee60d2b1caa94a8e2c821635053a50a8e10420c2105c25728e2dba0acf34919b394f6460b950bca8577c2ebe0adf0f6f829d450da162b06958208c2ae6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xae30be78333c13da6f1aa11dc5b742d260973060e9ee54ffb60c3d0bbe878d4c346162b0495855cc16e6171b04cd877ac8cb57fdb8ea9825ac3ad60b6b0ab982dcc2ee61f4b0b15856ac13d61feb044d826acc34615b50b1a85f3c2e9a15c3062082904d54a1643056985ccc3ba61ea5253996e2c119e0bf91d8982e8abdb70cbd062185554cdb60973356d59b6e125e471b05e782904d4356adb860e9ee543dba1f81062082904ced60a750b1a85f3ca04a6425045e92e1412260b23235c8233c2ac676caa86dd3d6c1886155533b5875d2beb7091d0f51858ca9eb716dd3535858ac12560d2b230d855cc16e6177304978782c1956096b0b8d8266c3bd60a0b04b9830f42efa415b0b4487a2414920ab115a087aa415524d12a0adc2fdc183a1dc5232d9b6ac18b60a5b28758570a8cb77b950ae18590c15a617330fc091c143d4a4a7306678778c19661f9d25f994d2c2f9d645b8e9b85b74fe360ba1364d9326c13ba0cbd06218555414ea0b37056787f9c2d9e1fcf0f17828bc2d1e09cf22758255c10c215e905fb87e041882084105209e66c7eca171b0ab9827acaed5799b8f6e8208c13d615eb0ab9875cc3c16096b04cd8222c11560a6b0bb5858d43f7a17cf0591827b49212092f04b987714a04a64251e905f26e3bca25c51fb25b26e159e7b30a64dc2b3ce1363f650b8d8226c2ae60b7304f5875ac9635709b8eaa829d4c13716dd0f1a90842fe370acf2c7557c6e2fea0bc2b78ddf1ac5e0223e5190055c6e151617cb193551c6e2fda4c1b3e3556c6e14f20c613c5952c6e2dba6631061e878d4c345431b85ed87f6c2f360a5b045d82cecdf55551b8aa38751c168e179b042d8296c173608bb0e9d82c1c3d8e47eabf0dc984418915e1b85248570c13d615730f058322cc3c1461bbd9882f94fed55a1b8fb18794ad4370c433e0d5286e2dba1e35061e9886e188615c2a10dc310cb2457c1b86518da62b83717ed37d55b06e620a0bdaa60dc5924640209670eb382d9c2f360a5b0aad82f6c2a761ebb062485a3c10e256730564831bc2aa21f5d051859fae13621e88a3f5c20042c920849062492324c35573eb8b6e8768c2b460c3d056987e742bc60cb2a6f5c55942aa2095d0f3482eb42c264872acf5c5ccc8cd569eb8b8387b1c83d571eb8b2487d242d4a4412a0f5c754cc99616d30eb29ccac173976eb8524859243aa609ad0ed6825743cba1f6305648774c2d920bd30ba49296415a56ceb8b09879743d5974eb9b2482922a9d70a470ea6928ca89d70a790fd0963aef6626a6ab475c28547eca3cf50b8d543ae2c860ad30b999932afed7696b0b6e57dae1886212104a087ef2eed722dd13a255daecc621dceb3b5c24ac16e61deb0ae156daebad65c6b0ab987fcc2c56086121b5c7a2416821d74aeb5c2184b2d6092b069582dcc2ee61deb068d9d2cab2d71f550eba5a5ae2c56092b0695855cc16e6177304b585c6c3bd60d1b06299e9ac11c6466bbc848570af4d774b3061e569aef72a7052b535c75543ae94a6ba46485e02e4d716490548830c42aa22340be35dee54f5255c6b8b6e832ac12d67eb10546551ae3cba1d650b09876caf0d70a430411561ae4cba0acab435d02ccc42216dd3d9887f0c2aea1deb057e88f12df575673062453eae3b8a7432bbd5dee54f58557ab852d8316cdb5547ab8ff69eeaeb5a6200d31e98ea02975708010eb38fc5c14b615610b308ffa2bb577f33056e5b6ae10020a6104b085e02ab571ec50ae2823ba8b5717fd3cd5c558c43b959abb6e582b22d357095320d58554ae357095327558554ac35708712c99506ae3dba1d530b098244cc1a54eab8f6e8754c3cc60a632355c22f414261dd2ad55c7b742c4e0a6704a98554c12262240a155c292412d61d6b0ab982dcc2f960d0b179888b62895708990b8c87a747f9968ab85248ec7c4042502b0fe185d2413d60beb0528855cc2ee6178b0f25820ac1172161505928796296570a5b26e55ccae2d4a1594a995de4242f85632b856b825343ebd7d2b8b6e877ac3b3617c33d2c8310c3efa0c3ca295c292412d6156b0eb5855cc3ae60b730be5827ac12960d0b0425858542f86174919588294411717a2ba5448754ccd0a0d06a515c292410f23441101092ae413d617490f99855cc3ee20a51128a590ae2cc60a63046782f3c3b62156d04aa88d92a0570815116e8bcc2805708611fea5ff2e19664fcb15f48266a9f970a4906598566c3b361d7305b98242c3a961ecb0ba487dc43e1273b304d8855e2bb97440504ab5b72e663a1d52a6e5c2e1c87a615ceaae5c23e42af165cb927f8b7128b9716490ea982b243ae249cb8f5d8556c16ce3a6cb0e5c592415760afb0564855942aa20bb8bb65d8164c73156cb84338799c2f36155b05cd822ec3e767528b965c25cc105d52cb8524878942e920a5d252c9a5cc3bc670caba65daa94640154cb8b8887f42c9976db30ab289772f19709fb05fd85de4180948cb93a29cd2ae1972f310fb88585417520c512e598346413620cf90f84821842c820b350fde83234188615f4b9a5d85ccc8e5534bb5d995c942e9e1f4f0f52856542aca6db3052d858ec16761d7106245652e187a694b84cc82e1413fa0d2104f85852e154a5b8aa0a5c754c15761ebb052d8556c56420b6731f25992e2af273b304c28248413e16a4b84729fa2c3d2a1f15356e859243aa6618b0fbc96e2ccf16161f0fce9d2e43ec6730b056492b6414b61d670ee98598c3ca608670f3385e6c2ab61f3b31ae59e2e2f9e1f9d05f19d2e2b7171edd0ea994094d54a60590ee9821242cc6153b0e9d87cec2f36085b0aad87bec3bf61e670bbc8554c970a2fad06025862e199e1d4504675fa2edd161d4506675ba2eea1608ef25459c14c163e320135528587c72766b84a545c7b743aa60973378587d8cb8b21f9d0b0f94094d54a605904898774c109208bd05528598c2a761d3b0f9d85e6c10b6155b3f795bc2e2c921d53398582b2495b20a5b0eb38774c1666099d3d9c5cc2e3aa608bb0f5d85e6c2ab6) (ReplayFast.packedGroup 6 0x76d30ef582dcc18162034bcf3c28547eca171b0ab987fcc406951e78b248754c3dda228abf73c5e0451021f5ab773c5544c3f54ee7b3738294c2b623d18b373c328c4a1215b1188c56b9e171a3a71291352b9e171a16352a3854b9ee9d61688b173cb3ec14a608a324c38f3aad9cf0bcf0ae7877b4946554e7bafd8573ac9cf55cb0ac25139e149208a304928590c2c66171d21b45439e7e8a0bf6b073cdeac14822cfabfb3c3134109a163eb7b3c773c109a0956bbb3c76343b9d576784e29deac6402096705b385e6c2ab6153b0f5d9841ac6cf171b1728901e2facf0c710fd898d742f360c870ac3916f2cacf426733fd5159e138a0c490424831c43f62635d0bcd82f6c190e158705e39699c14b60c5b1876916f48ccf1e950f8a93c9ab4cf0abb0eb39841c64025426a933db41cebf562679798880d284cf169519008b71410923edf04b35d19e2c921d53055d858747a8178678be7821b4d0cf28dd29135219ed54a6ba70ff882fc42f022c1d0564822ec1976179b042d854ec3c761e8724de83122d74f1d5304248cd142a761e5d0bcd8774c117649b2b6d3c20043dba09f527e987bd2cb4f1f15064a9869af34f16490548825e4fdca3b910fa48a3a2c34f1ecf0517858bc2fce1d3706179da9e3f9e6d0725639cb1cbba60a5b2a69824ec1676098705c382a74d64e362d0497821cc894e54a79b6683314ea4d44a7ac539a89c179d58a784009bc9c838e1e5704eb821241892522704369049ade4f0bf72793c200410922b910f8885e042b42090d067a5ac9e125e087311ea9749aa64f080104248ae443fe22f84ae93d589cca4e36cd3a93d2b745e020bf6b293c8b74d84e080104eb892d43cae084906249f89c824f457d0aeb5f89efb7a086d04118790c14864738ab13c331412ae4a2705e75e89e14621ea10bc05a89e3ada5226a513c75b4f84e5227852987c8c19464738be13c56c42f423d18b613c2fdc3c5e7826ba13c5a8c938d54278b2482b7410d235b4bc13c9d14145e1dcf0fe792b1cda0e28dd052d824ec1676098705c394f1c2d8a09c5054e8333c119e0bcf0b519271c3f8553c784008212418924f0905e79c71c640249bd0bc0886043fe20ccf0be7821b4745949c7a0839141ae38f6aa50be7821b444d941c78617824bcfe8e70c713a29c9ecd58d56c78ab982dcc13d61d6b176b87f0ad58f2cc1052452b1e3ace48c6b963d721cda0e320104b38759c2f360a5b0ac38589ce40d54c7867a8561c170e179b052d8259c918f320128035c31e2de62d510ab9825ac5dad7f478685880845fa22ed6a7a3c25ccfc8e6e46aba3c80844e8967478b6e85bcc13e61df316a8855cc16e61f730595832ac2e360aeb0bf5857d4d1f63f650be1823f414861f02aca3c7b742c4e0a6724a49534c1a2624350aa95f91e2c92161d0ea95b91eec8e4e4784f482fdaec8f4c470400859243b020b810b9887cc411920cf704fb831dc3c6e0a4d0ee28b8343f114c478ff38273c3dba1d533bc387cf43da615bf0447829343b8a7821043385e6c17364bd327c3c5674d0417787851799e1aaf0f1dc52c7d59e1e2d1e538706078783c149a5dd32a699961aa70f1dc50b67963ecfb0f0a4d0ee75761e14921d6b05b98342c62821748b2c3c303c3e1e1df728c38783ad30f096b24c3c55cc3fe667eaa8c3d721cc80e0bf6a0c3cda542b9d7e87954e8214abd0f1edd0ea98798c14c62014ab43c2e1c87a56687ad5591a1e14b66dfabd43c5924401a43d3052d82aec3f8e0add0f2e82574b3555c8785269774ca00e6d07052d82e1ce40d44878b248f22c3aa55887840087b74a00e6d072ee98296c2f020b870f2387d1c194208f50f6a82754179e1f4d045e831b48d0a17ceb983c754c2ce60c730ee950c1e14b608db26035741ed4820952b683c316c54b20a5b055d8759cfe65450784f5877ac2ae60b730b8d8246cffb951078b6296262c20f09c53cb95041e13d615eb0ef582fac2ae61d7305b985dcc3c1608cb048d820ac84921f92b903c20043dba09f50f7a827542baa7633045e5301e100208e1054087d82c80f4bd305268316c14b65006b403c29243f9215c905665401e15761fc70eb3976aafff71f2b0455855cc3ae6171b0af58d882cff7094d32e59a30af7f777ab3e3556fee4cba0caab5fdc59243ffe165d0b9488512c7f715a9054650fee2e066212befdc7ac41a3a0accb6fdc754c9bf71d671d365d7ee95a60800aafdc5c742c6565fb8ab9833aa8bf70a490b8d82a6c2ae61f730b7985c2cfdf561fb8b5282b2283f76dcb17b05fbee15a216d10fc8898829df70bb30439877943fca0c15050a8fd942e360c9b054d855cc2ee61f730b7987fcc3e160a4b04f58312c2e1648fb0ae75e3ee13d258fb95ba930cad1f708510546523ee2d9e1e2f05178273c125e1d37059b87f9c3f9e168f0ff6969ecdcf65dcb04ab857a4f75615c50f6287714119e0ccf05fb99fac14920ba11d408296c18b60b870b13924cc179e1db1064487dc42e920841068e830a2dcf734f505248310410820cd10fc88cdf42e915a7baa3d971ecc4f6727b84208214419a1627b85248e5044c4216d0ae3dc25643e9e16791c0685d3aa8f7095716c68250c1785787b8621878743c19687b850787c3c111e0c8f0efb878dc3cae15e904a691eaa9f77094d3dd55deee17360c5b04ad85e6c14b6155b04338759c3c4e54d33ea48554c9d5669eaaeddc7ad4cb756dbb8fff82e3c2e3e71bb0fcf596ee3d9e0a8f2cdd5e6ee722a16d0acdddc6ec865169bb8a9d87aecb83571bbb22d87ee410f20c79040a8305419ca09e505f28d3443a6e0b37056787f9c2d9e1fcf0f17828bc2d1e09cf0ba787d3c2bd250db05d0974ec10c20bf70ee285b14138a092f06678233cfed636e3299d9868c2dba1e35061e825ac18820a410ab987d2c2c36306b108e8314aa6770c430aaa82a8c14823698ae9dc21842dba0bf72f6d908ec125e7f6b238d82f3c12aa0a750f1a830f412d61d6b0ab982dcc2c36089b05298314c3e4616a305698233c19c6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x46cfbfa790ca2f59f1ee305718b22ad59f52273da852b3e2c9208493dca9105ac59f1fcb05b98302ccfd55ccf85f8879a2d99f0bdb041d85e6c3cb609670f839e33ee60e1594ac67c2e34f662674ea467c592418b6358d052d87d2457d97f4f8af492d3c2b1a1e4d0bf39c6ec3b9d674f8b6e855d43aea1e3505a09ff9a969f794f0bf39c25aa69f1649060e9ee54ea222dc514c09f54c14b61fa9062d9fb4c1591794f85fa9d43c2a8a0be50ff282cdc2d9e0a2f0f179113c3d2a09730539879cc139e08010b248754c3f9e1dd30eb38296c18b66c4f04f085784862d6c4fb2279513ca9c1744f866282fdaa89f168f36d55913e2d1e7a36a227c7f3cc31e1fe725c782314139e778f0b4799e3c958e0a5b046793e3e5e024adcbbc7c5a3cb9ae678f84f685fb4171a0bcf144f85f3a971f168f049783074958e6d07052d82cec14ce498f04e79b6acde661f15299385f3c171a289ea4c7c273cdb567a3305e75863e17ee0cc505a287d14d51d6e8f8b2482f1c104e179b0f2d822ec10765a8fa3f382b22d51f770f0ff392b1c14b61e470fa38299c139e092f0b47859243dba0ccf046790c3c16266fb30f298254c2ac60bfd0fa688ffcba6e0a09398588d02ee1f630f0eaf82e34f66208612573875d43afe17550576831fac61f1eed2187c2b3c2f9e086125735b43e10020aa112f05d43e2fce1fe7059b9e43a8a1f1dc50fc45e43e8e6e1fb9043c831e4102a0c1504e785a3c3f9e0a2f25db975dc2d9e08010e9b87d3c159e1e2f0ba782a44efee4bf7049787e04c9ee179b05cd822ec12ce6dab0bc082fdc12a20c31041d8796c104e51e70be782e342c6a1575278b93fde153a0bcebbfbc59246402431705b385544b7ef155b0f5d88d0297ef0801367b8258419820bf731738233c114a59f7061887644171a73e72c8496daab3ef1edd0ea982f6c2fb6083b0bcd8216c3cb60a2704b382dec3e0e09390ea182d0c117a1dd30461875942b2a30031a8685f3c3cba17131dde5b3dec9ee179b05cd82e3489ed64f785ed9adda89ef0801052485b74db56178105fb87f04bad673e70ab982bcc16560cab04b5857d4187a5b6b3652856a42ca16b778400830c42e421781062d8296c1576726aaebbc5b3c3c5e4f9731f38c804c2ee169334a085d3c15224ad705f692f9c179d61778400859243dba1d530fa785d3c6eb60a91052d858c495ae175b0b3d8589c17b617db0bcd8216c117609bb047d87e1c2ece08470453877d4133a159d054e9fccc3ba60ac905e7875949b6e15510540879a497ce0bf70ef8856243b12461d379b8b4fa976f0ba13edb85a4c2d9e086134a05f6de3c5e57373adb87d3a9b6f7397279b5d6de100216490f6e8754c2d9e174f27cb8fc5c6eb60a91052d858c495ae175b0b3d8589c17b617db0bcd8216c117609bb047d87e1c2ece08470453877d4133a159d054e9fccc3ba60ac90eb2855443cd24f3705408218417ee1df10ac4876248c3a2bef379bc230cb62d4f37a22b888b4143957378fa785b3c609d47378fe796cdaf66f4c37266b56cde159e5936b59bc794c18b279aab99bc7b74b55616132a35857f491115d378f6e879742c261ead04a982ff4911145378f4a9e8dc64015937b21b82ecc3d2a0973266b82e84dc6e1eb7261b82d7adc6f168f2b1b8273cf46d5637ba1b9f0dc986e1dfebd1bc592412ce0b67162285e6c2ab60bdb0f5d9ef9af86f7437190085ffc986f0b8d341b5d0de3eee16f71900590de83ae0ba13ceb85b3c906d6837a01b9ed42906f09cf051785a3c3c5e7fd6a01bc21ccb5cd7fd7b68392b1c14b60b3b29eb87c54192a0b8d3d988218417ee5327295185f3aa7af1d531bfb9cb5c133a0a9d056e8774c3cba17cf05e782e34830979d7aeab9135ab3af6dab3a945a75ef04217fea4ebc219c2f360b9b36d593e1a83af16dd266b8fd942e36089b0ab982dcc2c561d6b05c696b5e2aea596b3f5852b5e788a1630b96bc2f1c104e179b0f2d820ecf72d5cd7b6d5878bcda0d4cd785c69d35e9aae5608aa6bc57dc183a1636a26bc5f9c696a6757396e93d5c2bee16370bf69765a81af0a5306299934c3e4669a2a7abc24bcb5ce0b8d3da859d5e101e571b0eaf85fb413da157304398567c3b3e096b1bb59934abaaf090905679555a9aaf1e35120c855d2aaaf0a8f0b6e9b15c2fba09830ecb85ddc2bba1753059f9995c2bfe0bed0bdf82e3417860861290b5995e10e676d31ea2857ac3bd61d7305b98206c1816091b04308e51414a56c578bf3858bcdd2e7d970ae75915e3b1a6866a22bc20042c921d5305cd822ec1376096739cb85e0415921dd306048e7029f2f08c7066385e6c14b61fdb3dcbc28c42c621f1106489ce5e10023f1f0b2458e5e2c16310d32695f65e10c26d96aecbd6b9c14ed6d97b2cb832042bee48b328cb5965ec32e719724cb82bb495ce1d7ea4cbdfa5c18fd719784399465e171a686ab0cbc30fc171a43fabf4bde79c9dce092eb74bc2fb43dda6097258b55a5e2c2a0d25123051a5e2dfa1f98bd4bc210418820c89047885d241a3a3964b14bc5bc4d92d4297850a8bcc4682a7216b64bde25c7eca72170ef582dcc18164896bc4bc5c6c2ae61ff3244bc56c4191170978ee79425e3f1a71bab04bc21842b9d40978ae287b14119e7f53066753c5e2c560d2b0ab985dcc3c160a0b313356c5e61a23ac5045e52c5e2b9e631705c6991c2c62f4ae705df50c5e3d2a3201360d830c2da2f5687052d85b6c3fb60abb0fe38759c15ba16cf248bc20042c921edd10068add494663ce50bc0834a410621ea1067a87bd4c82e0a7d05138fb94186972178ec687f0aa42f09eb0ef5855cc16e61e0b06059899a982f1d8d39915d05e12a234bd05185905e3fda6ed2a20bc7ea4159178178541823d2b02f15b11e8c97f9c2dba0a5306518c46418797fe7861e97f9e12d61d6b0ab982dcc3fe60d0b1f0c51f9e19220830bdf3c28c42c621e51187852f9e171a36d4b9f3c7fcc2c56436ab1f3c259c7e2e179b145d5779e3bb2094104ec5379e3b86) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16270533b5004b6c215ceea00d2524a9a66eff0aa96900610021edd33ff8773cbb7615cf127a880342b2a1d6520fd8296c150e162705339372c929254d30aa98258c2ac608bd0601823d415820c34b3ffc567466b947ff84b18598c8d555bff85248585441021e25056985d2418ba7fcabeffd93fc99fe6b7f2ee992b1c14b608db05338273c3e9e4c070b3c9534c9292174f0aa985e34ddfd5eff8f219d162ddff1edd3e7f90bfc119e594704b18558c117a0bcf0bbe8244cf3ce786b1d9a50bfebafe2f40be7fc5fac3ee61df3154a533fe2f1a085116a882b42c9ff6d7f387f513fe10021edd062a8295419ea1f5eb87fdadfc958e0a5b05c38273c87a61f4f0ae7859e4189a29550ba782044572a16d0b5bfc7d3cdece1dcf0b3c85d3c12860a113cdd575fe930e171ab6bfca344139e4b2b2563995fedece1dcf10108b544c4f5697f8fa8944bc2d1e517f8e9b985fe2c5e09cf223f5f9fe2c920b61067a8f1942b0e1d8705c385e1c192a09790bcd8216c14b61e5b045d8259c15b61fdb0fe385cec15ba0c490f148f39288ff60df0aa2832542e2a15cf04a69337c185e0acf39df5fefe10021d5318f79d05c15ba17810b4e82f54548a1dd31666879742d6973bfbe5f9439cb2920a5b062d82e1c883e494122df82fdc2d8a0ccea2dfc2fdc138a1dcf0467984fc6dc60879063c8339413ca1f4f0ba78c7bc4f3a0add1a5e878742f3a0bcf26b185a8c15c60cb305298be4413357cbfae9f82e84ebf60c5b125e9b41c14b617cf0ee79b39ca42e1e1d390b8205419ca2e353b9f824bcc5ce350d18015dcfe2b8a4097046787fcc10161db10ab9875cc2e36099b0ed59cfac19aa15ccae9fd652414b60c5b054382e1c2c4e0a67220f9f0fc3b9e7a3f0497958fcc27f72170ec68a37413d646210529855ccf59d563f98019dd9cb7723beebd1fc7b14a9a6493306679b69c179e17cf214b98a5af87f0879063c820549bbe092f0fa787b142b8a64172a69924cc63de0ccf0467828d413ea6da705e782b743caa17cf204b876c43c3a179d0b7887fcc101615730eb982eac3b561f2d0ae687d8c9da54ddf84008deac14326edf0bc082904c5ce30031a8687b743e9e17cf3a0b9b69c3e6a5664b76fc7b743aa616c30fa785d3c4f3a17110bed8216c16f608a7049c854cc759a097d0ba15737e15ba6cdf8b4e88a9299bf0c2f05679237cb2920a5b062d82e1c883e4b5ea46fd539cda0e4b5ea86fc5bc4f12d60dfa83791d7c3f7208790ae793d7e129a1f4f352f9317cebf5475fad2f94d7c2b9e6b5f84a696b4a96bf1dcf39afc76349df5535fb8af825e4babd435f852d92b1c3b9d5d5f8ae782534401a43d3052d92b1c3f026d16bcafc202416267c993d8498e62e2bf4fbb0ae75457e2c927b892509854ec2f3608bb04dd82b242aca155104ae9733af4bf1e4326845697ed8be15ceb52fc54e44ddd4a5f9bc29097ca4bf164104208783284bf1fd31d8f98e445bd16c5f84a69e17a98bf0c5b052d907ec5ec21d65118e5e17eed3e0ba105b09d7ec17361f9b062d9b41c54b224bd0bcd8216c14b60d070ee3928ccc73e759f049782f3c3b9e0873322b58e7e2dba09830aff85efc2e1e087326f35d67e149217c506128757c3d3e1d9f04398763451ba0a53062985b8c643e1f2f1d869c7ac5ec1769f85679027aad3f1edd056e856b43d5a0bc70be38582414120bfd05ba85e6c10b631c5045e87e1c108e2a50aa4fc5c6ca8266366a24fd28cc14b60c5b31d95a27eda0e4ac7052d82cec170e4666a04fc24bc185e08733f0f8294c2c36091b0ab982dcc3c16171b0fe5877ace42e1dcf368382a74958e79a705e78296c2e9e0b3b05c39107c6e6a466705fb8bcc43b867fd30569937bc79a17e1f85919c7bc3b9e5dd336839cb1c153a4ac73cd382f3c14b6174f065187c8c2d46163b059d82fec170e08cf22b382fdcc03e441f840092b5c2b3a090d0f888ee44f44e0cf4b00fc5b743e2a373524f7937bce7de29b1061e8bcc412d61d6b0ab982dcc113625b8b9f7c7b742efa08bd0b3e878143f02159d04b8537be14921f650692833644b0a0a510ba48ecc4613149ef9ce488312e3df646f05fb87634b7f628dd390b9915c982e4297116e96ee484360c5304f5857ac3bd60beb0be78233c2ae61d7305b985dcc2b161e4b0b3585c6c111615cb0455829ac1816082b21b78b6346e6a37852db78b3741a4a4d61184c8ca6414a20c21177256dbe1492161516f487e9415a629430ba450dbe2c9216dd0fff9ad4cdcde16150ad2893742b2a39a5164583294493e0afd0564828c42e521d910b2e87a32dcdf0a490b6e8289459ba15951d8f935848e726391057182ef4199e1e0d0b3285f243e9e30990f928294411b27a72b237c7634c8ae5bb905e79b39c119e16713f0d541be17ca17e50ff2823943dca7caf0ae782534125e0c2f05678db3495ba0cc505fb9439c5e0277ab052d8b6346e6a1fc7367392b1c15ba1dcf3bb3878742f3a0943390b827ac2bd615730eb98562c3c9608ab0bb587a6cf55e09930f919d2e2f55f16dd0b1998d9c13ba08d50fde9bb3c3eb21e0cbe57c5a4c2b9e0a4904a69eeac401a5ad335979ea1c87a60acf16c68dcd42f9e0a5b367392b1c3b9e1e1d04a187634e42e2f150f2487ac41a225e92b597c2534b1f65ad30b079a1ec401a43d304bc8296c2db61fdb055d87f1c3ace4ac7056e87e04922d492f843482ab43c11512f8f5a858bcbd9d412f8f2692b1afc5f16490aca8f8741592095d0f34558be3dba0b1337d98794c12a60bfd2722876b416f215630fa6508be19421780be17c754c11760cbb0f5d85e6c10b6155b068387d9c16ce1595399b8bc72e05f1e4d36838ceaac05f0b13359b9becaff9f1649055d85c1c3d8e0ac935e7879943be225dd0f099f262d79f08a50aca9d9d4a2b243590f3282d94959e614b0a9d92d4c2f360ba6b2e7c230c15666332bce7c59243fb60abb0b839872c159215510ab290d8c3fa15ecf861791b3add9f08e50ba285ce4468a1f98b367c7b94bbcd) (ReplayFast.packedGroup 6 0xb72124a0821cc51b9f86184aba61859c81d861b723824bb30c30bf539af82924e42e586b04f5857ac3bd60beb0bf5855cc3ae60b730bb987dcc3c160c8b0bc5825ac1836171b0b258232c1156081b0f4d820ac3be6274553a08256591425a6b3dca85a4c2b9e1f4f745085d3cef76c5a1047287b95fd420a490f2483044188216412f499e1ec2e3a7f99056985cccd4966b850b329e57c2f9dc5a1852485b75b54209dd3fccb06843eca08410b20833443f221749041485c949b12088d3a5c706861492dea17f50c5d243f227594ef50c29242c921e4906088310414825e93068e85c74179e0ba305fca1d04119e6e13485094163b54316dd061e832f41886aca10b0aa4a84182216413c3d64a8614924fb30ba482b4c174a0bd32fad8333c179e24152d996b28614920a250fb2949cc199ed8a10ba487e449196617305d49f9cc10ba1fe2ec50c29241052525ef450c2925614251d4e450c292539825c7b5850d06941a4a27e4c850c59242a761d3b059d85e6c10b60a5b045d85b1c2e0e6bcf056473c86128615d8c790c255c3f428720db90c3254138a494105678233c10e656e4c390c74dc159ea521050a8fd9442aa171ad590cd34574420ba15f108255dba4217e50ff2bf485b9828321cf00bf883fa430acf1a2ab2483ba431d370567a24851a421dc57a90634872a42f521cb60b7304da0ec840ca90d63ec2b9ea5219a2abe4844e8ac920fc90c782c1a16157305b9858ac3ad6c340e490decc46ca98921850a8fd942e3615730b79858addd0234f56e60bf886da0e1dcedf10c5b7413060cd30bbb85f5dd3820bc3059f827ac2fd664070ab987dcc3d7e1e0b0ef9ada037443a2210aa2832543b8a09c50617ac88410e64940d910c74dc125e08cf0567907934443c5c10567b70830443082b0bb982fac3f85dc21fae0830bc3a6eb7c10b6b93eac893e77ab051b8275c3e2a087346e087b5dcd021ee5046282d5c6e6a270d5d609c85c2aae61391f20827ac2bd6179d0ab9875cc3c3a158b0f25822ac2ed61e9b3d578328c3e466366dbe0fcf05d7824efb146eb8f042b9e449f04979489c179ddbc1bea98785466b9ebc18ee78573ccb4e4fab3bd57cf062fca1fe50f72b0f05c7834c330ae768f06148270d8e1e0d69ac3e2a15cf46e08773d4e829cc128ea8dd3ce42d8dc185fa9da9beb83e9c17760b3b0412ae44eb21afab3038b83164905cd8d6d454b2179b043498a93d38316dd04c185ddc2fae0bc304f5877ac2fd6157305b987dcc3f421e0b0495877ccb9e21d74f760c74ddad82cec1b6398255c3f42647105e775b074d8296c18497821ccbec1a6c1851b8d8b410e66acf3a6b6eb06138a449f06249f59c1091aac18b928b34395830c65062e82ea3e58308010f6e85b0c18aa0a550b1e824f4f02e1f5efe60c77c43cca0c44ee60d2f4c2b9d9cc18ba7859e43e9dacc1849793e3c6d998cc18fd2822e3e983ef410aa2858bc69a257bd6c60693068492b8c0e260d721c77c984c1904096ffd71830be30569763062dbad0c104c185f5c2e1e0bc35ba087da5b881d0c18567874dd01820956d060d721c149adf40c060c2fdc3ed29f40dfa0d721dbe835dd32a6967d062f42f440f7a0fbe042b1a974151a063d063f5e0851045c6dd062fae17a10b8765d0612ae17a105fb69d065aa2c741842891de30e830a490b0a82e942f4a9b418ba482b4c2e3a689ce5a0c344415620c28f9a0c76942c2a0d250592928acd155a3419a68a0d0386835ad70b6e60d061492cd410498834c43a921777057b9e2cb9a83b5410b17a4503ea8309210fcc6d5062dba0983066985f5c2e1e0bc30fb4827ac2fd615730fb98782c3be6dc411a7a87f959c825cf11f8c645071c8217e50ff2b79043cae080f3d98b6903bc830acf04abbc6053c02ce41bec38573b1c83a6410fab8795cf6625dcb2cb59633b4c83fc4104079ecc5b4820a153bb5769076482160f05268783c8bf634f51fb28d153648316dd132a965ac2aea16d10f1a885442de5fc418fb482b3de881dc418ef585fac16e61f730605877cd9c01f4418524bb8042ae61e0b0b8d8fd943f8617eb186c87dcc2e921df3150a7a106153e6dbb0f4f72106125e1dcf0567821cd5d01d041852487f146619e0418b24822942b2a15650b3282b242ef21e7105027be062d1e0acf7dc073e062c4e0a6735197de0610021edd068982c4c117a1d7d047a832842d69fb818e9bbae0377030c4d2d8d76e06198a22b106447ae077d020be50bf287f957b020bf6d9c0c5c1c3f8e0add0b248754c83f62f610ad9894737b030cc505a287d152d02162f04e78255c125e0c2f0b24bc604119e15cf06679651c14b64ac76080995fcd6fe1f4f17b082ca54801f18186268d15462822954c8c0c296c14ce155304a98258c2cc62414df40c58bc185ed68105fb7ba06189a3654d740c2134843622dd1c8aada064e8a34f4eb40e9a052d0317a104ab79a0610e66866d340cd344100216dd508087e0576020ad7051b821cc6f0a581711588755c13ae4a33052d8316c100e17816c408bcc43c160d0b0b85855cc16e61f7304f587fac2c361d6b054d8294c72060ad31b4b8e0c410c5d8818b6e98b9c3d12168905ab82ac416e2df010f05855cc13d61feb0b0d8294c7206383119f477c06149216493a7585d242bae17290fb885d5c2cca085904a287c4c6e6a39a53d1582b2376031f696580824bb36030a490ba485e346281cb018524821cc6f0a22b1317387a242d121d410f2082ac5220215730f0585e2c2e9209590554823443de609f30af9877cc3ae60b730bb987dcc2c9615cb040d8246c105617eb0529881ac72061f251b458cfa32203178d77007840676620c3cd080e040412adc101a5638ef9302031f693eff8273c99fef600cf00cd15469e9ee018b7987fcd9c0316d10f2087a23ec031f4f0bc6aa8047eca171b2ebf855cc119e16f3520085b44114a17e10ba76a8070402e2010ee799fac18160b7304f98d3d3c4034ff70ed8982cc3d1182018467a9004114a0ca50ba78bd8414b6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d6d1c1a85e6c3c120cdb05ed82545026315910fe87f8c63aa637f7396b82b74133a22a4d718c5994c05dce318f6e8558c114a2b210b3e9e32b2c631eb56ae8858bdd461c63184f585fac2ae61f730f05877ccb549ea31861782b3c3ffe88310fa8829e479c2092f5060874dcdece1dcf116ead1844e8a17a124a082fdd712272172f72a9d0413d60ced047687d3c2ae60ccd051685e2de0620959052dba284d3d6174ec418cf38517a1f031840087b7418b60b3b05438261c170e162767c092524189208492a69b5f442f0215a10b7a875f41869d7d1840087b7415021dc10b7a8300c2d69fbd1861d854ecc20e0c492464875c357a31e770636829db17a35dcb049795e1c17eeddd1052d82aec3f8e1d6736739479d6ba1ddd1862d82e1c2c4e54d324999b69deba30bcf5ae8c31b42f9dd5d18b49bbb443f720879063c829e4e94ad9d0dce8c34643f79d9d18b248754c69a21f4f0ba78c7bc975648cf190089e7415ba0bdb1a5e85e6c179e08bb04368f22c2f9deed1e5c8bdb443b1a178d5dc87db47ef220bf50567829242c5e1d3706178a37445baa4d1582882fdc3ada2f3175c89c85c12ae373504f5857ac5b1a15730eb9a08841286f3410ac585e2c3c96171b0445829ac3d36bd517a8882945ba2233b4d268c5b743ffeac510f36875b45e6217cf05e7892f58aa2320104b382d9c2f36155b05ed87aedd72272172dfdbad8412ae09eb0af582fac146215730eb985dcc3b22158b0bc58792c2cd6096b0b8d8222c11560a6b0f4d820adb622bd510f2cae44467368cc10f9c8f3c416a6165d5d88830f37aa30a490b6e8250dea221f936e8895a5c19721749345585bf414baf5412f0d715463aa66ce7052d8261c170eeb91390b8255c13d615eb05f58dfdc48cab8110ab9875cc2ee61f4f0ac585e2c3c96154b04b585c6c111608cb0455829ac3d36082b6d888333d44a23003046785a743ba6173304b28ec7c2b2a16430512822942c2a174f7a88b744344a3d1110f2cae4443d2608a3255c8ec7c3c4a3cd0d628c2fdd90a277ab0b6282714199e08cf6228833355821c45185e794ecc15c61ee3341e82474124a7513390b721472bc2e5e13c3382f3b60a316490f4a832558b82449f05e79e19cd54a981135d38561c3fe20bf10bcd8b0744a81f7918567858bc3a6e0c2f7dc882fdd772222dd3c137ee473722bb918ee7b704412ad9b918fb4bae4668aa17a1693072e462b1a094d0526bb84521220acf0ee7830bc2c5e1d3705248a375712237351386984e4bdca72172dfd880842aae09eb0af582fac7baa82210ab9875cc2ee60c8b0ac58792c11d6171b04458592c11560a6b0f4d87a2d0d221d6d2815bd4443f26dd110b0a82c941a4a3b1f0ba48238c3e660a51194c82ea412420cb8c348c29259cc28a916248876942c2a08b9069293da315231fff4e4887e4dba221615059285d64a93e3b1f12628235419c6176cce48c7ffc3d2685110b0a821943a720ad31645827f43e461d350bb67124772221e9342889779b7123721770b0827ac2bd615730eb98782c2f16164b13a2b22832123162f0ee7bfc4419a617776f887fc463a6e0acf4f8877c46185e9f11946ea3c4412ae17a17a3063c46bb96721704f5855cc3c162745608882fdc2d8a09c55f086ec463dfa1e8ced88c29242dba1da579a0858543cb208b90b9c8294413321749061e820a42f920c43056a87833ba230a490fb287e9410ca17492afd82b4bea230a490f499097d0a2216150fd2b2d042e9185118419834949571b911852487e4d12221f650fd282195368189118b6e88d148d2e1738e888c250c2c4a2de912748d66b82238a610bd09deac17edbe1184678333ce84eac10f708c5a543d2a320104b38759c16ce179b052d8556c2a760c5b0f5d830bc159e162f0ee78a3743a6e72172ee5a29842f420bf72bb39441cb8366aa53c3398ef5582209eeee08d14dc153aa810f608c247475a1ac118fff97b94e42e176d04f58278c2ae61f930b8d8228c15a617a535c26e0463cf24bab3fdf66046100248670b246a04610021edd25639cb1cda0e5dd3052d85d6c2c760b870f2387d1c883e1f4d0f8a832543cf2689f27a9aaf84117a2ccd0efe82ff42baa1dad0bc082a84133a159d0486885841061abe1840087b743aa60c7d053e859f419ea1f350bc087c442f82099d0ace885842ae208313c658dd9412ba569f056e87c4c630995e18b4a9d32bcbc3169519008259c3ace0b670bcd8296c2ab669baf4f0fa584176616950f4a8c80412e609670eb382d9c2f360a5b0aad82f6c2a76158706938316c3d769ae10ac685e35cdc20ad72897bcb03cdc3168f637069b8614524200e370eeb8412ae512f2a736eb8612aedae1bd1b9dd9b35c3162f0e9ba2b8355c31f69797087f0b15c30c2f69707cb86198a17a16e2074b8759c20879053c8273d79c215cf2f678d34379c31eb50b47bad84ebf634d0d670f8d84159e94e1056b944bcc656f2c0ca70c5a3db1c284e13afd8255b09c3b8e12f678255b71c354e70b6b7638701c2090935529841cb836d0e12897b03856ac1d0e1851b82d5c13ae08c53c3370386129a6566c070c2fdc125e0cc547b08218481667ab12284988431ec3b7610ae77dd862bfa0cc2dbb0e2d8451ba421b73408294c104615eb0eb9822ac14d64a5f75b0d772c12ae3ced0fa762d87a6c20a4d04a687b5ba6c309573d1b8773bc6c30acf453082e84139e17a10b4782fdcd54a58992e0d824bc179e4add3c336d586109e160f065f9aa94b13261072e0d8207c2dde1e3f0ea29e19bd2c3697f7a60824242c5e57bd04e785a3d42c1916185269531bc2c3574753a06858756420c2f1a68a3c843a6ed4617730679862f360cdaf730c2b3d14c20956e730c2b942bca0a490b6e87ffc12222af9048c85d04187a1e0d04e4823a4195208a90f4687bf419718a61e1308d154eed6d261856887e444cbaa2618f05a6c0384c30a151fb285c6c153615730fb985bcc2e160ad10fc8a6c03e8c368eb5a30dddad3c01d46185d082b3df0c2) (ReplayFast.packedGroup 6 0x7b956ca46b526159e95490be78773c2c6a7b317124655263ffe0a2d0fb687eac2ae6171b1fb297b93b29316490a9d874ec3e76179b042d8556c1176164705138259c2ece0adb0f3382b24119a396d3b3aad92414e2d1b139cb8ca750261b6498f6e8754d6de24635045e8774c14260b5d110a6e9262dba1fff04c187afc17861deb05b9824ac10d61f6d0b1ab89263aaa1e74d124c30bdd89222d10567858bdb8931d3773b88255bd89322d10b17acdc39893fd896024a512445a20a9d5c2465126db56d7890fcd8316c497a1e5d65c46e126185e1dcf0b1782b3c3a6ea048e424c200416761f890f90820254fe20cc111006812766620956e024c25cc3b8a0a9d0ea9a1e25af128f891d3685b0df6118f898b248754c12ba97f0ebc4c754cdb560c5b052d937eb8f13e9710ee961e262c261e5d49c49b6ac3f360c5b125eb2e2610b60a5b0ae8856ec4b82d888c9c4e74243e8e0a6761c4d74dc179a1e52fec4c2a3d2b1216950ee282a75c512e1891168ba78566e2eb716df86562713120c5f0f2fae6243abeeb7155f86e6262c921d530b61825cc153aa3f17a4462626185ec28970c4825cc153ac188f0c4c2ffdb6e2abf0e0c4c59243aa616c37a44b7a26db560961053082e6c3f360c5b0b2d8256c2f36085b052d8796c2ab6153b0aa38219c2b761f67055d8759c946609470f13857442fa208cd58f878a262bfe9b7155f870a27b91209730539879cd05e1dc898b248754c2d860a9d51f8b6fc5e913a1094f84adfc42da6d889052dba22410e20ac94284822ebb1131649055d88513d1130801049d82cec3c8e0b47053387e24119a1f214e04adbc54fe2241504b282b0598119f098400859243aa616c37e84826243e421fa953f882b057612169d0ee9bec270a120966dd84c5b0d0a121edd0b238289c12ce17670466ab02414b60b4705339f6cd6de24eab190a7f427da12450f059da742614b6ac08f684c20042d860a710b38a9fc4114217214c8482d943cd209bb4284c5e6c188e0bc70ea682b7332136dfb052d827ec100e1fa7053382de5f982082d7084d2e14b681a109840085925741216690434ab02414b60b3b04fd8201c3f4e0a670fc4829c42ce2a7f105bc82284188a082d28106e8263dba1d535204856cc2d66ac09052d824ec16760a6724448254c3ca617fd0ab1887753812082d0fc46702610021f210f046b0262d8654eae604c7b7412760a673ed9922243c1245ab04a96902610021d535ff8b00248a1e1f2153f8a1fc414c61dd30ab382d9c10b6155b0f1d87aedc5e21e08e004c2cec14b60b5d25196ffc62c9208710538859c4159208bb0bcd830ec8b95b7f18b248754d2fe31e9d24e582b234fe308013f7385d830fe30801056091a1cfb65dbf1e5f885afda1e21dbed5f8c5c0dd3c1cbf1c9f885c0ce376fb717578a9dc327e315f77578828db47e36dab04b08298417361f9b062d8596c12b6179b042d8296c3cb6155b0a9d8551c10ce15bb0fb382aec3ace4a3304a38789c2ba217d10466ac7c445a2b370d8f8c59243dba1d537378826256de208bd25c2b8bc42d3a4eab3f428774c16ba09530fd4890436de31edd0f319bb941859e6f18b249143c10e20ac97d78c5a7416ba69590f0a879a3d5e3b3311b4a825ac3ad6157305b985bcc1a16a2f0f178f25c42c91a2f18fd0ada0385e37f4f0feb60bc7a9e2e5e105e287adc14be095f05cf82d7c2e060a6d73b8b93c3a9e30ba10b67a93c3c9e37f4f046b693c63aa61dd30eb38296c18b66dab16e8ba785d6e2a7717db8b6dc536e28a60e878c5c0c14dae9e0f078c754dcbc21dd30eb38296c18b6dcc0efb8cda553ee3096b0eb5855cc16e616f3068589d143f429771ad0a9761bcee31fa1453069dc65f9a0a36e3b8c5f3c14da092efdb8c79dc14da15f6edb8d844c17fd9b71bf09857fbd6e31d5f05368767b96e30a9f453085b5be6e343890b246cdc62c921d530fa8944bd12e20a2f049782fdc2d1e0a6d04b69b6ac2f9e0bcf0fcd8316c497a085b052d857442b760abb0eb3ba5c43ba61e5d12e088513d2e31d530b699b7eb92e31df110a2625c62d1e0a2f0e9b824bc17ee0acf0439829b412da0b8d2c3585f3c179efa713dfd9ee249426153b059d85e6c14b64a330ee885a743d3a7788fd38c5514192a09c50b628233c199eb2710ee787935fc61b271852485b74e42e5bfb116e827ac2bd61deb05f5855cc3ae60b730bb982fcc2b16178b0f258552c12d608eb0b8d8266c2ed61e9b0415bfec58362cf310b0aa22c4195208a9268987a34187a266b04da8310c15461fbcffd8c2b942f4a44e7056967ec616da5ecef7d8c2aec3f8e1d6728f363ec6f7124a12fbd8c75b5cd01b7b18ec690a5cd1560b53251569ec6100216490ad085e0413821631041d8796c104e492f056e62ec62c920b9b062d85e6c14b60bdb055d828c54dc21630fed8c59242a760b3b0bcd8296c3fb60a310b189b43c2f5231c4ead8c592461da24ff041d82b243cb6086915d56e6c6173630212a13666c62c921e672d2c9a083936308010b2482a842be25a8ee8d8c20042c920b9b045d964cb83630a4904e285b142b9e08cf0667825b414da0bcf0be7beac42c86092510408228c2c66171d5a5885d23f56308010b6e82b4c8a0e1733057182a8c19660c3d0bce85df4dbf60a5b0fc08316c16761f470fd385e0411261ff10ad685f342f118cb18b21bb043e9632f45133b6d2c614920ca9045487ca43d1a4d1304da9826c126a5cb33c428310c2af21e935ce8622c61492174904e4bfcc416a616430b1987a4cd2962c8aff98c5b7415a6450705719992c1546594ae798c29254e6217490b928789415a60ae3332569cc614921e490528822e419721e590f4c82664164a3299255c62cc63dba16c37bb06ccc63f42f460e998c22642f81933184008316c16765c1b04248312419761ebb05388216c2ab61781067d82d9d4a61b53184b9a5785cbc26ce4f298dd6cc1891a531a7b68abb38a631649055d85c1c3d8e52f50564664c618b6093b059d82124c6ba)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17310f9887b9c136e1fb70b3b85adc196e450f1b4a875143c6e156d0ed8bf46610c25fe6de8cc7d342b9e369504b5875ac2ae60b730b798342c159ec5190bf382185f231c5198bf3bc465f23316cf05fbaaca5ddd26dab04abbefa545e21dcef88cc24245e620bcf2fa98233c2ada6986e08cc29242dba1fff0f0582cac1956166b04b5a6ca4187a08fd0546832343f22165d0ba4a6c042f4a1e2510fa6e8662fceb21905d08573c166e08610400a306417edb219859b87b3c185e162f0ae782b3db89216cf4e0cb5064d2fd9c198400b712417ee6dab460cc2125e8331ff10fc085e03a833156d67a4879343b9e0bcf420cdecc42dbae0191fb285c6c1136157305b9827ac3ad61d550f3a878d4ba29e019b90b857ac3ae6176b0eaa879d4c1360cbd06218ac84164615637bf4c7ef41a3208ceebf4c7a94719a159523fc87f438fd31d5335528774bf7d316490ea98774cb7ee0b66f5f4fbec58092c3e904048296c13f608070f2387d1c14ce562ee1f4c754ddf6224bd052d858ec167609fb05fd8791c3e8e16270ed38299c2ef21f4d2e9bbbba5a3d23e1d4cf499a14178d99e98b2482b743b3a1e290fc4b21242d5a4ae4e8f4c59243aa6cae905649a6ac3ba608bb0bcd82f1c1666d6e8f774c200412ba0bf12287826b41182422eeb74c20043dba1d53056e878cc56421e530b3e85ab4180a450f0460875c395d3164904b382d9c2f36155b05e387aec7609a2e98626bcca4de4982e98f5a85f9c3d9e0bf70400827a509d20ba105b0879843ac21fe704ab82cdc2f02df694190613a62c5e1fe7059bb63a78b820c2f507487d44159e36cd2a5395d9c14b61e956080b0f0341d3095728378db343d2a5766dfb4f5745d3c1df69a5e982d854ed1ef6985138589c3c4e179b052d8556c17b60abb04ad8f3b34ed33d69608071da62bd224bd3afd7eda63ed22034ddb4cf505b6d308bb055d87aec2f360a5b0aad8219c2c4e0b6734d564da706d2efb0f1b4c92f5df6275fb41b4c296c170e16272a699b69b3ad34a33052d8316c170e16273afd924cb6ad3963174f0755a62e069fb0cab4c21cc2e06aae0d2b4c788453e9c5698b17b25a30ad31edd0f2e8584c3b6608c311208594b52d391817f34725a7ccd23f65044d82dcc3ad636954530785a614921749055487904b765fe69ba3392b1b7cd3d66974348580c12a60867053385e6c14b608bb6334759a79c820c617334f01a5d721a6698bd0b49a38cd317a16934b89a5398234f50b79877cc2ae61f730bc585fac3cb2b6a8e934c250cf9fe17c2f134c5b3c145e1fcf0ba78f5048bf634f50b79877cc2ae61f730bc585fac3cb2b6a90fa7b91a6a1d617c2d234c7594db65c469852482145198226213784761a750d22ed77434c5e853c01a869c834825ab90d316e50ef287f9443eaa068e834c792d20d315737034c5bcd40d317a11a7a701a7ce523694c034c250c1422bfa9cbd4b7aa42ae6096b0b8d8bb5c722ae1a95154b9aa5915197a98f72b7aa42ae6096b176ba8f053c01bba984b9a66c43ca59ba9840087b7418aa0a5504ef82f7c19be91610faf64ea63cf6097b0abd85e6c14b61e5b0a9d8341c158e0c5b0b5d91fadf7a18da98400875ec16f61f7b0bcd8216c3cb60b9b045d874ec160e09c72535666a610da8ca8f4d4c5d2415c6617344d4d0a8c53ea0b84d8d4c250c1422b2a970d4c5b441482cca90bc582565e552cf20ef54c27ac2f859ea985248782c2f161e4b0ba4879651981b6a984288ce6c2c8617c2f354c29243eca1fa5043285d2415a608110f21acaa419a20b390eecbcaa645f217c2d954c77cc3ee617eb0be178aa6128617c2d154c2924164a0d250ba485e4419a208d90b6c8ce6d995323190be1632a62d46e4a8fa54c7e741965b4a98b24833a42dd20ac8f254cecdcfd0da4a98f0595b1c1a1584a98b6e87af42d7a0bf8ec54c200413ea1ef50ee091c23915382210b0a622a63f225d86f854c5924a4e61df10bf887a94159297c9055d8296c8fb1bf298b17b5ca3be531649056498e6412ba156517968244c156a09aceb94f7dc5cee19729908682f3bce53096b0eb5855cc16e616f3068589d152ee19b298b6e8560c2be9ab29b55294094ad9669aaf994c33342fce16cf0517b3125cbc2ff494f148580c2e060c750bda925050252d3490b1782a3c3a6e0c2f47d882124189241870be782dc410e20a710ab582dada3621d730bb985e6c2f5609ab043382d3412a61f630b96604a62bfe1d4f762487e84146d9e29fb14830bc2c5e0a8f7624b3d23ec5316930ee29b1cc86360c2f0547ba784176a162f67a487d443c9a1d370b6e87ffc159e1dcf4aa485f3db7921fe5047287b943f8609eb0af5855cc3ae6096b0b8d822ac14d61e9b7fe498cccf612177d0467830f43a8a0c430667b00a43f02525f0420829044302089d157c8296c2d922d8d3fe785d3b805309a30f0e858cbff931edd0b6187d8cd70a0ad305e9a5f24199e1d450467859c5119197c98f098344c482a5e872382829c4106ae530ede4ebb2410920c4905b8832c410e20a7168d885e6d73921de5050a8fd942e361f1b044d82a6c2ae61d7305b987dcc3e1617ab0f5585c2c169a73390fb1822b410ba2b7d15a06e7263f8609eb0af5855cc3ae616ab05d585c6c11560b4d7f6482b4c3f3a08ad0fb19cce3fd931643399c87d8ceb8a171d292f6bb263aa6153b0e9d87cec2f36085b0aad8259c3a8e1e6776a48dcd45b1a3dd510108250c178609eb0af582fac2ae61d730bb98792c1956171b04cd822ac3d361e8b04158fd959cc2f8c91d8f82f4c164a1dd30b0a87695ba220ccf05918c093f1931d530b99821943f3a1dd306598298cb43588c98ab183124eb66173b69a4829f43cb61dfd0b9385a0bfe930a8f512485a4c3b8a6c7363a4bdd239e930c2f0567b7123ee930c2f0567858bc3a6e095775788940b8e931e4d5ea48580da69208490624821c414e2d1b10bcd8219c105a1552e9a4c54ec3e76179b0aad8289c12ce1e6738d56f527d3c2ba490b17ab523da93) (ReplayFast.packedGroup 6 0x1df3513078be62dba0abd0b21b04642de21f091428a898339f316f10ed28df441911ccf98bd0a298319f30abb0b838759d695278ceca7cc550c137a2354d27cc259c3ace0b670bcd8296c2ab6153b062d87aecdb566faac47cd7c24a9a5f0f9842687da5d0d1d0f984248312418e21fb145d88fb7da361ff799798879b43c1615730b0d8294c18a60ce30b7189cf36ef31e6d0bd097f9c15623fd4d3bcc5b3d0ef1c7798439a45e30ef38b7905d98265412e63ce148bc87f3c2c0672c6c5bcecde4152a8378d9bced5e43f9e72c70b49821cc2c069178c1bcdd19dcaf20a5b0b49821cd22f20c5b05c38589c2c067206dabccf3843f9ebf410497795e6e8ce0a5b2b43824bb0af31d6d176b825ac2ae61ff30bd0880d352f30b9b3e84821241892b9b10f4aa2ec322f31fcf0f6782a3c159e09cf7f3ced9e42a8a0be50bf287b94198a168f0b67874dd05d1b6798b1785b3d4cf196798f3685e859601a679d93c87ee414f20b376bdc9b41c958e0a5b05c385a3c69a28079523c6c9e62d1e8479059bab1e3c4f316dd0f058342c2ae60b730b0d875ac14a60ca370806b1e62fcebf690af4830bc12ae1d3763dcb9ee49feda479bd1b8c804883d847985d085f9c185e0a497fdc878c412620d31403c8295c2f1a60b32dd9858dd40f309e9368392f4b00f315e929337fee6153a97b9059bb5ee5d3c26d0765dc9d7ec3cae1d6d04eb75ee62bd20956cbdcc5e3514c1e7b98bd0875b4b02dc7b98ff385e34139e8a6105d082fdc13d2168f5fb472ee697a6bf68c5dcc5e35d721f3b98ac69a19b6773081d05fb74ee6a25e0a56c9dcc586c3c3615730eb985e2c2c9609592ef3776e6ffa6adb905697b6e618421f98d6dcc338c10caf4a8c6dcc57944e8a1e0b0585855cc2ee60a4b06258899b0b730851631885f0b73731711060485e0333731f710f0885d235373170374f082db412dab37104eb746e63c6a6ca52f8d879d3437316930e9ba056414b61fdb055d876ec12f6177b0b8387b1c3ace08e76aec8219c18ce1e670bcd8216c2ab60b9b0f7d8591c2e8e1dfb0f9dbb8e42c060b37615c74ae62dba0c3d0f81997ec12d5c2b98bf385b3c2c5e0acf489c87934b3ae15cf0481830bc3d9e1dcf05fb8da5412d6156b0eb582dac2ae61d7305b985dcc3fe6162b0ad5827ac3b1616cb0555879ac1436159b06858226c13562f311fb285d3410c2bd390fdc821e418f20ce505f287d3c2e9e41eb781c85745fa7208cf33f5876d4c99617330eb287f8cd7f6d8893f1787a3414120b7152b482e14199dfd398ab1b81037a730a49689c85f0c2c860943056985d3c2e6625dd3343856943e9afdd905e782554fbf616750ba4828d4f4b276eb040982dc42b620b450544744e7c5522d8cc89ccd345c27315cf509cc5b741606090304ab830bc3d9e9f71061e7b8e62fce16cf601cb6f643f720879063c82054182a0be51a6887934b3ae0c2f0ae7858bc159e1dcf2edd87d3c2e9e0bf77eecbc0e4174215d10524b6224dbf6169d0b949a565f5e208a505b88233df07259eb0b8d82a6c2ae61f730ff985c2d1071f8398524827ac3bd6157305b98782c18168839daec85d23e07344876c4485a743d3a15512a659115b807308010b2485cc43e6208b104db82edc11ee1ef70fdbb05643f1216570f1b9fd3c2ada167705ae9b7ec2c2615acedecc58bc3d9ee9e169ec8573d9e9259d7043082fdba7b30c2f51ecb3d2596e1a3d9aceb8573dbbb2fdd985e7855b417edddd9f6ec9b7eb3bb31f7115a07b7663aa616d30f2e87a743f024456daecc5ac43e11d5d98bf382cdc159e15cf0b67ac365e2b20c2f0f67858bc179ee9e10ab682fdd03b21fb9043c831e43e9e174f4fac9932b03b31edd67a4879343b9e7b316bac82e84a04aab29556c831f48356e9590afebab643aa61dd305ce879743b660d153dca7ab663c661d52d56cc20042c921edd0ea992e143ca6b5590b098ef042cfa1dd30ece82f4c1592095d05f8821243c3a0b330a9d85e6c2d0e16470ba387d34135adf29055a875643d427ffb0f349497c1a2a0943051c85d3b61b36dfb0f6e8584c3cba09530f29b622418fa0b651208ba5633eb31edd0b09951ac12a61e530afe831f5d2b1d7598484bcca4179e09550f3a878d54ab23f65304d9c85c197a0c4304f5857ac2ae61d73045585dad6ab20b234aac97dac3f7a0b9d0f86824642d923e1d4f548b6344a021f4edaacc554c970ae958caacc2c8c2cc6f7e8d2acc5b742e36089b0ab982dcc13d61d6b2e8a7a5663dba16c3045e8f5ac2d05f1598ea98580c12a615530b09878cc3ba5c159853cb9dc302b30c5b059d821ec2cf61e470fa38589c3b4e0a677f8c87ee410f20c79040a82f943d9e0b377d2cc20042fce34d10ae7858bc2d9e174f0f26b116417ee6dab06248212556524a130ff89eb242c061f4d0bc0a36a411767b952e9b85c442f3693a963f482f6c1a0ed7e8e22ccd344185e16cf0fa785d3c3c9a1dcf0430ba265d3c2156d05e796aad5c62ce31674cb66642d3adf995fccc584d8711df998400859243dba1d530ee98259c2ace0b670bcd8216c2ab60bdb0ebd8311c3e4e15bb067d85a9c3d768b316ecc822f477828599215285c4413a20ac90bc0825742aca2aed0f34776662c921edd0b61828f417fa17fd0ba1a1664854a09d1056485ee43f524deac2ccc592412726ee70fe8766662c921edd0ea9859f456421699321585c455d321dd304b382d9c2f36155b05ed87aec3fa21551225582b235d330bcd2e9b73a6610021edd0ae882f454d320cc10b3e85a634d331edd7e4c828f4970a17fd0afe990ad653273370eb28339c5b5a17b8d94cc754c2d861dd304b3bd2642f361f270ba17f2663dba1d53045e92224778216136c4c8e9b5e93309670ab385e6c10b61d7b067d85a9c12728b310f0a85ee3b1330801045085963d1331edd0b018da54b55609530aa982f3c1226156d045e9a61c12c608ceff8cc7b75743216032d558254c2aa609130b0982c4c117a0c6304b187b3c2c5e0c2f0400859257a32)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc2f64d2f00943c5e168f04e7b46977c4a5a6b0b0182a3dfd4ac4c159627fa963d9eb2c52e43874dc69a209570bf3a82942d920a4904978773c10e62ed704b5855ac3ad60b6b0ab9875cc16e617730b7987d2c2c361d8b0b658342c1136174b13a285d2469ea80690ba785a943d3a0bcf425285f3cd3d60a5b059dab304189299a90fd88233b094b1d533552966942b2a15a50b3287594199e4add0ee9985cc17a60ad30571a26a3414b092f0e9b8773c10e62ed704b5855ac3ad60b6b0ab9875cc16e617730b7987d2c2f96161b0b4d8762c2d960d0b044d85d2c4e8a34f5403485d3d0a4a0801629882f3c14b60c5b059dab3041892084905b8b14942f9e99a90467855e418e22f010bc08333c3f8209e3554271497e8320800c292f24946d9ab925846787f8414820c4148929a213924b16490b388229418927675139a644963c4a16150f7cbfec470d5812585b98342c4e89be25d51282a3df44a1ecf7b12a58939c4b08bb0b56915a3ec4b158d6de09fd9cc32596258ae78d3442fce1d375f948255bf44b7b952bf2856342fce1d37489c6a89696e6d825350a85925d04a5b337a12831241092d4250af882b2415761ebb052d8556c2c4ecf8105b393aabe84b153b447cb4d23a84b0801053885e04173677bb0bcd854eceeda0848ec12d4094a9a6ab28f412f14c414b60c5b059d8589de0620c4904249534db6d27ac8e012c7d44151e1e2f0f67a6f142b1ab381262f89194ea222dc5127f8296c16760b876de285a3d81c2205f33c985653b78b0b8d227f66f162d1eb1c569e2bcf14cff6b2c4f9e2c28fd2f0a9ba8e9e2c20043dba1d5378e2829542caa1581066f87934133a50071bfb891953362751116e28a18442c293850ee98296c2c620a31049d87d1c15221551367588dbc684a1e08f8e2dc0bc3b9db1c585fa8273ccff6b2c54f629ee556e8a08710b01b4d2418919ec5fd62833348636a4f936399546ca2bed9497e228312410927dad7854a3113f58bc531052d8316c1676167b0fd38299c1892d2c504246cb165ba25a6ae962e0b14145aab2950dc8580ca69d82c5dc6287855398a5c5d2c4c67317998a645d0452a64c3998b1d530aa8857c48fb26bcd0bcd823ec12ce58c10ee9824cdc211b8c584009b975a18a15650aa8857c4d99e17810b6087f43a18b16490ea982b24c8ba08bb0f5d85e6c2ab60d0705b3856543aca1dd370848318c8295b7458b2487d24f72a160316e895f9556523e1d56a2aad1414b671a510c06ad163aa6ad45052d824ec16761da7062482124b32a17b10f049ca14c18a16d31fe6675163ebe632b3f3f6b51748d28cf8e6a2c273c2e9e67fb0ae7a5e14125ea24505e782555928a08a50b52b14c414b6163b059d98e8b928b92452939b14c467be0ccf052d8316c1676087b0b3d8791c3e8e16270ed38299df4b208490be7a5ca416e2163528978580c1206369504a9825ac2ad61f630ab9875cc2c561d8b0b65859d4170a42a30bcc649162c921f4930e26891749f280450f4ebf1162c9276750564822ec2f360d0727b685653188bd4450ac687b3d1089d445d9c08f874ea22249f36878296c1462093b0aa88782513f2a845856e87975f70988458b47a4115cf0a67fb0ae7641163d6a978540228273db50980458ea9831e42e9e09cf049785a943d4aa4f90ee99973cf39e0a5b499865e163d6a9c84f3c2d8cac414da78585248d52dfa318785b675bee163aa6bb858b4e87a7595d21dd2f5c2c25ac3ad6157305b9827ac11363f65390b64e163aa637f712328c583870b0a796b9460e163c221e0cfec2c2924174687410f1285d243ee29684e6c2dc85cc1665bfb04f5857ac17d615730eb985dcc19160a2b05958266c111608cb0bb5820adcd0a0a490b0a82e942f4a17497c1c82b4c2d62171d0582830a412821ef8f742c5c6c1136157305b9827ac3ad636950fe165a1613621f08f342c7d94124a52cb056961a16a25e369504309a61bb50b17ed799466a16168a1f4504776aa1653ea6308e542c2424ba122b555f7c6ca17fa321eb1201564a16168a15b12ff368a17cee23695063ab9ca3f90b7a5f2ef36f2163e8a67eaee42c28b543719c858b49821cc2e060a8f0b17830bd490a1fff041787f3da109a485866282db5110a9885053c831352ad19885852b82b9c3eaef0853d9b622163ea2d568f842c29e5aad234d0e842c573dde0a15e904f48279c2c6e080f0f2b829e53e0b0c4d73b87bc162d9ee7f90fdc821e418f20a790517878bc139ed7f9059b85f9c2d1e1fe70ea9ba78412da0bf763b882f3c12ae1f4f0ba7b07e52892702f5bfc969ac122a17155402ad014d9bee5050bcd822ec2c92169d0f4e8f7b4ef11e5058400859243dba1d530ead82f6c2a761d7b0f9385a743d3a1dd35502b622415920a5b065d87d1c2c4e085b067d87d9d4c0a095104e885e04bff20a710b5c876cc2e2608bd041ab4cc34c0b08010ea987f442e2217810ff885e242f9aac04d502c20043aa6155105f8ba0143fa217890edd82eec2e2217cd052d8796c2f021f470b7dab0162b5a09ad0559876842f71b4058fcd8316c10b60a5b0addb6014dbf6d8890aa889703b00b1d530f2eb1e23d00bcff904006a0161002164904b38559c3ace0b670bcd8216c14b6155b05ed856ec18b61ebb0f4e82d741592cff98aa8879a573721fd0dbfcfefe45179d7f98bd6a87e469a1e7f985fb87f9c166e8bf8c3fcc30c5f7f31d5305ed820ec2f361e5b04b38209cb9bd8bf98f1785f9c159e09cf05c6b77e42f5afdf90b47a8ba3fbf3168f7994be7e3bbf3a1f90517ba7842fda4471353887e8412adb5f98ab5875ac3ae60b730acd8226c76e20ad2fcfcea7e5d3c2a9b904b6b07e413ada9f98fdf825b585e189f985e387f1c2f360a5b045d82cede6e1a1f98fa89fd3b83f332015a9895eac3acdbef98524824c41a62bb81052b6bbe61422094342dc63be615760a5b5b7cc233cb28e0ccecb7cc5b747a0217c3067e82af41879faf985248782c2e3617a10ba482b4c2d62e2f90be185fac3ee6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f696434bc3e54cd2a06945eac5b742de61df30ab987dcc2f1617eb0f2c897d5a57217c3067e8590c72b9edd584ab9b91c185ef9d5050a82b944e8a1e0b0ab9827adc552085146b27e75610a2e16170eaa2d955df2c7410f2c85bcc3be615730fb985fad6d51e1d58b728779443ea4778c0eac30bd8daa9ed50fb48255b3daba2d5372382fd5cdaa1f4f05fbaa69497a677bb0ba779b5612860a1146dc71b57b1aaa2d5372382fd5b5ab92d505d087d3c17ee4bd33bdd85d3c8bf63f6558d464b563e9eaa2505fb68b562c921e570eabaa694f1f6640725e987dd417360c5b04ad9f5242f360a5b0aad8219c3ace1e270aa993aad60aac530ec6ac255d31ab17a1667c8580d92aa0bf55434b21a5a4d216dd0f6e8d3d52b4a45fb0b7987bcc13e615f30ef9855cc3ae60b730bb987dcc15961e9b0605820ac2fd61f4f0ba7ad5551aaaabe506679a7ac14b6162767c09252416461f630489a1d04117a1f65065e8258c187a08cf067e878953bb20b84c6aad6aac14b6e468daaac5f3d2caa0bcf72348296d9f0249490ab18298c3cc608cf120aaa154199dc955f32a85bcc13e6157305b98782c18161dcf5d2a82934bba616890f44ace04401a74eb052d85f3c14cecf8149f2925232cab0c6d7db47995615a21f915130855cddc02ba558ee782934bba6b38110068296c14cecf8124a4a4f942f9e0c6d27fb689562dba4cff042882b442de61df333a3855cc3ee6178b0f2585c6c2fd61e590f9c8fd9419fa17c3055eb4ae3f0ab0c0b05b9827cc15a21f9151306a1562de209b12dd9621563dba47ff0ea96c1563e923e1d56a26415780aa0a152ebf8fd9380ab16f10ed2b3e542ae61e0b0b8d8bcc4c59e84c0e7cac7fcc136270b2fbcac7f94f3cdb7958f5a82e35462a0c2f0bf3874dded2a0ba149caba785172afdd929a7b72152e518b95feec82425f12ad72934e264e562c0609031b4a825ac2ad61d6b0ab9875cc16e609eb0ec58252c2b36084b044d8fd9410c21fa104ab82fdd5652c9950f2685f3c3b9eb2e564d287d3b932bb38162e08dfdd3362751116e28296c12a615537ed8b56c449fe1627102f8e785f58a68d31de68c133ed2b8095424abea55b90a24bd6d4a9b6ac2c06ab28fd4afaa552e52e9e0ed4aece04af56534ef54ac580c6d2a0bcf0be7a5ca412d615730b15b1255670226b5052d9b6ac167616270533821241892d0f9102f8dfdc12a61553127f8ef34d1a6645ce24ac793596298495e1c28255bf12b16496e42a6f9556526aa535d38580c10120bf13dca82b24faa61e151826854e5a3498095df8ab545417edbf15feecba7842c06369505e782fdc12d61d6b0ab982dcc3fe6162b06858bcc5790a928504678333da62a17cf598ab2c563b9e09550b1a859d3662b1e4d54b474c57b90a0b132e83ace03462bbbe5508a830bc2fce0bf70430874dd4a2a91156e42ace0414b6e5156a8ac255c3ed2c568f28aff8c58fc9a5158b018da5412d61d6b0ab982dcc3fe60d0b1798ad05414b6b381709c8793504299115f4f0859b42f9da11585d0b28557c2a17e74f0a6f856145aa1b96df2678574c2a0bf76d0a830bc1492e1390498834c52c2bca85052b79856a5ce5fe6d30afa785b42a170f0b1ba8a143cadda158b368575c2cfe1e7761c2728563ea217e7420a87934185e821574f082fdc2cdacc14c10acda5417ee1dcf04b5855cc2c568c15660ae86e42f9d8c158b36858d46e3db4158533a1f942aa6166d0ab1af214119d8415852485b7567020a5b0533adf95d3c21603048182c0d0fca155304a9830bc17ee1d37061e8298c3cc61563120aa6a14119e5fe7201587b250d09b7e5861782fdc2cda87e5054eb1f9708321dcec3f2c580cb55617ceddf2c2425b509dbe5a183ace0337cb0a2d50dcbafa357cb0b130b329252414b617072544b14c327cb1edd34d58244c12ce08bd0bcd875f4178e08f5065682b735bcb9ae505d085a3c159e092f043982a3c2c5e0c2f4cf2b67930bcb1f014bc287c5b73cb0a796b72767963d9ef2e4ccf2c7ad513ca09cf7d728d34313cb09cf7d7285f9c3a6eb6e504abb3b943d9e8ee50fb48773c149afe797772e15e49fedaee58b79bb3939dcb0cc54772c2fdcc80e1dcedb72c255dadcb084d0f67b9b97e8c22ed70eb5a049445e9fae584a69d7ec7ad2b380cd72c5a3c151eace50f67824bde5cb97850ae76cb962f8609430b218796415a623c1043287e7418420cb305f187e63d9cb88a905686b3963d6aa86552b2aa3943b2a17170edb87c7c3bbe1fdf0637a6ea4147e9a65043c82135d6c9a8e5f87282fdccff60956f872c29243ea20a790497bdd943f8a0c250b8f8317c3cbe080f2d358bb5c2ad61d7304a5a3d03eecb0c2f060087b3c2c5e1d370fa782fdcb4d616032e438773cdeceeb65b8639fd1c4e8ac740c5b2c5e2c3f16084b0625855cc3ae60b730bb9827ac12961d6b064d85f0d2df27908d6b2c2b944e8a8d65848582c2c3ae6177304a58312c48c1a5658497821cc198a17e74532a6994159e1ecf5ab48580cb90e162f48b2830bdc2c99165843c87d3bc2cb2ed704b5855ac3ad615730eb982dcc13d6159b044db39963e9e09570ee79772cb2920a5b062d82e1c2c4e6da70be7876355b72532acd32c20043dba0c55052ab5e9314cb0a790fb4b09943b2a1ddf0fefb9e953751c265ec3287b3c2dbab5690b019721df0ca1d830bbb875bc3d7e084d1f6a85fac3ee6d0694ad2877cd88d1f8658b17ae197cf4a1dceec32c5c7c18be1e5f44326a1962a720acf503262196198a1f695ab4b41045dae3e510be56819610021edd7dd28765418aa0a550eef87f7d37520a3f0439a1e95cf4ad7a5856b98cac78c9e7a5853c821343ed2d868c3d2ea694141dfba58617a66942c5e17e705fba36943d9e092f0439833157ed216032ee58255d67024c5f77b49a97c14b61e6d05c39b69c2f9dcda5d3bc8773b1b4b0a790fb485e343d9ee5a4cad2e41a43c15e5a5dcd2aa1a590d2092f176bbc3e3734b1dcf0526a9de3334b09090b17b2693534b) (ReplayFast.packedGroup 6 0xc568db26c7f9dac9b0acf0bf3bf6341212d7b94326c20042c92a08d13869a9cc12ae2d8d054787b3c3a6e0c2f5c268573c401a6b5f2b43a830517a20a5b74b085b6c3bb61fdb055d87f1c3ace1603056e9245c13ea0a8104e0a023414d21750dc26c7ad5509a1dcf0fc6a3e33509b0a9d05e7bf765d2c216031b4a825ac3ad6157305b987fcc1a162f310430af215250a08cf54b48333b1f1b1dcf65c6a36d414b60a6763c6821850831c78d8b01a1f942aa6166d0ab18233c3e8adcf5434272e37fbb2e9611b4a825ac3ad6157305b9827ac11363f6571547f637801aa08d0f8a89c34d4e61fe7054787b3c17ee958d7cda8573b2b1b1eb505c68255c3fce0bf75df2a7235fd1a0a5b062d82cec14ceb68d36d582125775215530b01ba7852e52ce252ceb7fa363f8e1d6777d882b752e52e9610b0189ad5811a2024db46c20042c920c5b059d9b6ac189208496146a2a34106217a9055085e042f623764c546c59243aa617db042d85b1c3c661e2905ce70a36100259410b60b46c53cc21590ce46c200457225cd720978f114da0e49d70f6887c4414b61781059d82124a64ec9b10af8a5ca43d766e8f74b08556c15ba160305b388093211b4941059ba82363fceeeb4e046db6ad3361808de53a820c3fe1b1fe70f6785f9d5e1a0b37435a6bc363d8a15c524a08d3442b9e0c2f0e9b8233c199e1e4d43428773c2adaab0d1b4a831d5ec19ab0d8430bd834149216dd7286827ac2bd61deb0ab9875cc16e61e0b06798302c1256e2490f1a826d4187a0d1904d887c2533721f40f286c75542dbace0d0ab9823ac2e36621b061e878d42b861e750b21878ac1a560ad30eb985dcc3bc608cb040d8282c13fa0ba304d89ddf43e0a1f08e706c58ac94361e74fb06c292412d61d6b0ab982dcc3fe61f0b0685826c43e121f710ba48784466f9aa0d856782a3c2fcefff50aa287f943d9e162f0ff3b08362dbae40d04c18760c11ee17d71f6a857a42bd6b9b50eb9825e42c9666cf0ad779037af72dc856206c5f3c2b9e0b3704abae6d43c9a1dcf689c827ac2ae6096b20c3ba7852e52166d5df282fdb801b09e90af48795bffeb162f0f67830bc3a6ed7b90ae787f9c166e09575bfac79343b9e86f50f628571492820ccf0467b73d50d0a166d0ab6a27d44982eb853d98821850bea17b31fb285c6c3e3615730eb9827ac15561e6b76fac29242dba1fff05e18310c187a1e3568dc879d42cba17f531fd617d7dd0a721766c282fac3b4ab7b10bb98789456b989f5863a8da543f6a0b0304b5875ac2ae60b730ff985f2c3e561feb0b4d8342c11363f657ec2824944102164343a082e943fa6838515a061bd7b90ab79516c68250df9ea0bf75df2a5ca4a12e369504b5875ac2ae60b7304f58226c7eca17c2fe7ac2425ec69bcf5d9428da53b9eb2f31214b8342c5fa24186e67ac2924119e0bf70667830bc3a6e1f69667cb21a52b4ae0690ab985e8469ea95b50af985dcc1056a0f50b0a826c43c4a23692dd9683d6174a17a57d7c603d6149220810b0a82b4c3c4a7d2b0ba46bdd76ad28bd563a063dd73982e6d505088250d63527c9b1fb2829048bf58775850aabbe55ac9bb7585d087f9c3ffe72cb2194a29d4151e16cf59baf29d412ae93758fb4a99d43d9e178d4cba8f504e8ce1ebb052d8556c2c4e0a6724a4b3e0416ce54d35eda9a6ad10aa0bcf0be78233c18da1db145da665d7736a200d4d3a8773dfcd25dd3052d9534c130e0a6724a4b3e04153a93e57bc082f3c2f9e0ccf063685bc4f6a60c0b05b9827cc552aa2554e60699d62b1a0a4d046eae6d43d9eda758ee7a69d790d2dbd56934a730394eb094d65da629d6151e1ecf0b679391d746aabb50ac687dd4bb968a613723ab1d4142a45fb1fb26b1d79f6a0bf725e9b4ed417360c5b04ad9f524199e45fb1a7a85e6c14b6155b0b7987bcc2be608670eb38789c2ae61d730bb98554d10aa1e0b0f4d820ac164608cf43a08589517aa9cc0e7dac25a415ca15e513a2ae8d43c160b0b0ab985dcc14960c4b55da85634dc8edeb52e3d6aed7f36a0bf6e5dac57a4b5a58bb58bc6b96d3e76b1f712ce26ced62c4ee9b4e9dad2f4d936a0c5b058a822543d2a0a5b467c6f6d6152a3d4167c0925243d7629052755636d6e8ce4a32fadac57159f02885524a4656d78b6a1ff2f2dafb8043d12c5b58ab9be1530b6b0a955db47e6d63b8a78fadcdaeb7942d26162f775a7a6d79f0268d324a4726d63aa64bd3279982e6c18b67d490bcd8296c3c2608670eb3914143ba5deb58428abbe51ac9eeb5854787b3d9d6ba635043c831e414f20815067282f94139e0acf435ac5925c96a34d10b4787d3c185e174f625a8773c15221e4d20979c0bc14b65cd70ace82fdc66ba3b910f0a82294186208cf0aa8a1a141592166d7eec9f0bc2f9de4b585fabe2d5896b34d10b479c57bf16b1eb50fc6830bc69a217e70b4787d3c3a6e174f6f9a82fdd9a8a6dab062d9317c14b6dc856f449a7abbe6b0909559abd8d43dbab381052d87d1c2c4e0a67759abf765d3c286850b018233c12a615530601890d3d66b83350ea96acd669a2f63559c08296c3c8e1f4705338754c2d1ed535419afb4d5d3c2166d0be7afe657709ed358b01a1f942aa6166d0ab1a1a14119dd5358fa6bd8d567020a5b0fa38299c2d1e1f4f0ba7bb8d5d3c286850b018da54119e09530aa98258c114a15630b3189054667e0bcf066782e852509ee358b36bf7650f0a17cec71ac59b5cc29f6358b47b72142f9e166d410aba7834c6b0acf04e785a3d7469fa358f4eb2ba3746bb795451a85e34606a4fbb04ab728d617424dcac51adc57c2b9e17e70e9bb5f542fca1fe50472bff5417ea0c2f621a8255d5df208516a1a822e43cb28b6570b0750d63c9615730b799d65469e9c43584abb6b54168a1f450ea987d3c199e08cf2ca38599414b617070eb3ace042b2a0aa50ee98784d7cd1ffd584ab93d1c168a1f4545dc8580c3b9e0ccf04678293552d1d7d5c0eabb754185ebbd504ab87da42f42a254ddeac255db7ab))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa11d0be7824bd639a1ec50ae28333d20aa08cedc4eed5a4b29237f70b018296ce58e0c5b05c38589c3b9e6da70be7876357a3a092f45e8bd6d4c3a6493304678333c179e1da50b78876c5963a15e517988782c121615730eb987d2c19d616cb6016a00b43e05cb1da04ba73e4a1be1ff30605878942ae60b7322958782c3f9680f4de8ec5a4c5dae1e030f369fd1dc8da096b0ab5875ac5e6230030ab9875cc16e6698704f58762c1296159b04258226d65c9c91ddb0e83315423abf690b019cb1d2c3a1dced08ec2e84ebf6c769062d85f3c14b61e6d0eb3ba78464022ed7109a9b39b6c3b092f6b0ec25cdce99961d8662afda42c062ed770b2825ac5b1a157304a1827ac3b1a17c2e50ee90742a8a0be50bf287f943e8a0b4506628273c2c5e1fcf0b67824bc12e6e74d0ac682935c83aa6351b9aa73054cd21dcef20ee3be47a81a41d84e7b10762c5e16cf6bb6830bc3f9e82ed5ef6b1fb412d20995054a857a47a820abb0f5d8296c2ab6162705b38255d6fda092f6ca6bd6d59f0249493469b69b36fdb169373d2b96943b9e158d41bc71fb7bbda1f510fb4a2fb42d26e7a572d28773c2b1aa778c5f6c24bc12e6a0c11df28773d4cd29cc14c6a87b142b8accf4def6c21cdf799dded9b9a8255c3e9e5dcb2ca48fc5dded20a5b19008316c130e0b875cda8787570220bcf7f7685a4c10e6bf690eb68a33c2c062ed70f2a825ac2ae615ab7236891446005feedfde6824bd17a2b5692a6987b142b8a936904fa8333c119e17cf0f2a85bc43b62962d05728bcc43c16090b068585c2c2ae61d7305b987dcc2b56159b0eb582a6ce7d615ccc176c7ee418f20a79040a8305419ca09e56bdcad5a42c0609570fa785d3cbb9659491f8b9233c63deef6913ce9cb1c14b63201056e8d2f43b9e0b870f0e85e74179e6da70be7831b49ebeaf6d04979025c77d2773ed7b6cbb5c12d6b5f90ab985a6d1961d76d85d0b65b43ea215e904a69d7ec6e6a0c2f0fa787f3c18b66d07125e92eac14b61dcf0be78c80567026ce7063687875ef2ae9e1109a8bb5c125ef56d040a83394ee7df56d8f6285714199e08cf0b78876c52c5a70b317988e8543fe5d96de8b687ee43d2a0c951b9a87da43f9e0c2f6f36745b6185e34d104ab87f3c3ed2d66d04ca82a55bcdbb66d0b49821cdcf4a1dcf0526bbb958ef1b66dc9ba824bbacdb9c6d0497825cd9d6a1ec50ae28233d54dada6d8ac68293599ea1dced536e29b4109accf4c536c773cbba654d3054e82f3c3b62178d4adaa2ed4b7660b710fc09621b38db087373d28773c149aa679176b825ac2ae6178d5772791b61492dd2d0bd6824bc5dae1e030681879b43ada1d930ac9825ac2ad61d6b05b5855cc3ae60b730bb9823cc2de61ff304c587d2c2f960c2b0b4d8762c129616cb0555879ac2b360d0b04258226c2e962f317556bbab51b5a0cf10fb88a7d42e92adad43a0828bc12ae15e90f178273c2f9e2dd10ee79772d8ed2dc10d6d6c7d943c4a3f0cc6d6f16b43eca158505c29572c2f320c210f84716b614921fff0b0a85e94174a0ad30b2e85d25635a16b1181387c23635b0a490abc98c242f32a569061082c843e120bc90b1987b0c3d19eead852485e85b55a5bb35d5685854174a09b10ba4855e42b92630952b482343755b1f654d5676ab63ee29b00cd56d939cb765eaad8524854e43b4a8cad0b0aaccb42af229210b8487dc416121749069285f245b1a0b190fa085b55cf4a5972c656c29245dae0d030f36875b42b26096b0ab5875ac16d615730eb982dcc2ee608f304c585f2c185609eb04a585b2c2b360d0b04258226c2e9616155996855e4524217090fb882c242e920d250be482c643e8216d505fab9e9412ae15e905178b7443c5e09cf2ee585f3d8ed2ce64d996c292441021e250b1282b4c2e921e590659856a41171dd2d8524824bc5dae0d0304b5875ac16d6157305b985dcc3fe61f0b0be5856ac3fd6161b06858226c13562f316b1685bc43ee2174d0ba482ac4bfce1641771685855e85a1725041482b352059ee2d8fb285e94150a3f3d056987f4c10a5d62d9b0585a232c5b0a490ed8832243fe6080b0605855cc3ae60b730f058322c2b160acb0b8d8222c11961dab0fe5a9305185a17a505d282b4c2e920b1d0ad1aab042a8215ccc616f7f341491f42d85248bb5c12d6156b0eb5855cc3ae60b730ff985f2c2c3616cb06858226c2c2a20810f1282b4c672e1748c816c2b4c10c60ae30429700b63b6284a8c016c5b7419fa17e305c277f362c2a2081103b8789415a6a569656085d236f9b42a314fa881db2f9b0b4553c279f37d3c224c1214b859b50be9fbcd85d985ecc2dca1de50ff2828547eca21f50b8d87c6c11360c9b054d855cc3ae60b730bb987dcc3fe60a4b0b15827ac15561e6b0eb58312c2e16092f72e6c28bc3c5e84cd6b6682425039ae9ccece6c57a4616aeeb4f4e6e87343ea215e930bf9772d639b15cf04e7a75a5c6d2f5d0d0e6c255d839b178d667c6073610c29ecd0fa883135b8919ecdebdcba7842cdafdd905c6bb7d44a05b6cd84ae8df83ad9bb2cd0f5a9391c9282eeb57566beb36139ed64d04ab856356fe9eacd862687e8451a216d10bf0a7303659baccd60069250412ae82cd2ee5bf633059b08010f6e8315414aa1e814ea28283b599b494105fb8273c2b9ee74d04f485635b0c2ba3570b0971eb099b09c31b4a8273c830ee0cd24a082fddce9a09e92ee5b6185746af9d547ba783379e9a5dcb04abb59342bd29d6971b482f3c2f9e0c6d204b73d362f4216d105688c505c2d1d74d8b78856c5b701e74ddb2687d443fced94d775a85f9c159e0a8f49a6874dde69aabb50ae77cd36189a0c2f0f67b0e13269b1f697ea6874dc185e1ecf47267f5363d9e15cf0e9b830bdaa9ac10137b38296d66f20ba162a6755362f42c54d052dbf9a5b4e9c54dab43acdd43e8a0b455b7c7653612d209e91ea09d19c3d760a5b0aad82d9c159e0a8f0bf387b3c3a6e0c2f05fba39342b9eca3526e5aced4bea69374c726c313418c2) (ReplayFast.packedGroup 6 0xfafd85fa8213528f9dafd8fff855dda97a0b7ed57ec331596f9cafd8f17b73f315fb1edd0497825cc3fdadcfd0b9e9a75c111eb63d04338a20497a5dcfd84e7a2af339fb1fff7fbe87ad541fae4fd0f1882ddd43f29f050b2b793f614921fff707e824c41a621eb704bb875dc3eee16f769dca87e58b7aca8574f0827a42c6de0fdce3e90ca341fb1fff0b80b91f42b2dff7d8bf3874dc2d1e877d0f1782cdc139e0a2f4bbe7ddf63ffe0b7f455e823fb2efb1fff0497a2af4105dc77d84e7a27730efb1fff0e9f87d7c2e7e153f0fdb822fda8f9cb7d8b49821cd2f0a43294e3e878bc139ef1dd0b76877b42d9e17cf05e7bfde52cf2f3b904ab857a56af9f57d8ff6824bb6afb0873066282f3dc4f22f312c0b82e8562fa373516c685f3c81ae161b0ab985c6c1336ddb8d8bec754c2f9e40d70b0d855cc2e36099b6ba68333d78fa32016e3ebf1f5b4fa1f4f0b328afbc144a08a5055285d3c3ba6173305698790d2771da7d8ea98d8b4eeceddb956dc85d3c15a608a534a482f4c10761dd30f2d825944b49fc7d9d0b8233b78fbdae17340771f6c1ce3002ce3ef91f42b9dec7d8ed885a8c14a61e1b0eb98232c604dd47dfc3ebc77328fb24c1635e791f743f20957062685f9d8709f87d852485eb5677a1e17062f82524153ea1f94bc287d5c3abe0a79062687bb417da0c1d74208767c2b3e080f05fa89cb4735a1f6906308a6543c56092b0695875cc16e617730ed5829ac3dd609f30505a59543fca15b12470a0ef3677bc3bd053cb8ef3277bd3b90bdb78ef669a2512f0ae770ef7db7a15cec1dec5b74104616d10aa09e9c529f1edbdcbc2a56f43b2ed5bd0fa883135d381d5bda89785f5b2b7ba1f962de85f9db379c5bd8524824c41a6296152a6b766f6125e0c1d05fb8255c3ed28e4cc4dec5b3c125efbcd04b9a3af4121208610b36b5ee5bd7acc15432677af62a8a1ec50ae28333dcf9a08cec75ef003417ee1dc57d66b08350339e6bd84e7874dd8d7bd73d146e82cddc57a0a2f0ff3bcaf43efe153f455ec7fb513b9f2bdc95eab8f43c5eb1dcc95ec5eb53a79e2bdf65e8225c2e7e08bf0a9f832fd13bab73d68427b2f6125eaf3d485eb92f42efe1f7f6a5ec2c3c103a89dcf25ef12f42f5a953ce25eeb8f5517a1f0f7f1e82e8416c2f4610feb6a2f763bab63d044782e8416c2f461061b642f62c920cc90bcb8215c2bce081d6b1e82e8416c2f4610b736bcf76e7a1fe70f17828bd13b9b73d8bd6b54f3ae7b08730ef287f94142a3f650b8d855cc3fe6092f059b82925067a08975e9e85eb43dda31e505f6824fc3c7e7a97313360cf63fda1fe75e9eeb8f53c7abdecce9ee54f5e1f2e93d2897b54f4125e1fed0ae7754f6198a913cca9ee94f50a7a092ed29ec7fb4e37631e4c29ee5e15a10af4b1040e9d13ca44de93df87cb44f43bda1fed04eba04f4146dd13db8dd85b5b227bf7b106298def4b5122056c09ec3315ef61fe3d8517a27756c7a08becf1ec5dfc3efe89dcd71ec7ffc10be165f0aafa1f736c7b1e2f6b1ee8f74159e162f061787ffd047a0c15651e8245c1a2e15b743ee8217b947b4329059b82a3c2fce1ecf0e9b87f9d7bd9a23dceb4aaf442c6d823d8fffaaf756fba0879053c8339413ca0be50417a3f743fce16cf6bdc82cdc3d9e0a8f1a688a60414b61dcf0bf387d3c18b6098705c38589d6ad24bab18f78580c64026da7056e85f3d7022179d05e7abdb4125e82ed484663f763fce0b3753bc6df763fce97dcebeec5a4dac3997dd8bf390ca54fbb0b376deea1f763d6e178f044fa2773b7bb0a8f0f67874ddbcb9abdd8fdc85f9c166e1d37054790ca43fce1ecf44ee68f76166e1fff6eee829e4bb96082eeeeec2b3c2dba1fff4aee87f74107a08d30fcbb67742dfd95dd854787f9c2fce1ecf0617874dd13ba4328eceec74dc2c5e17e744ee6a77615a60ba31e9d627763f9ef1dd8b67ac7777bdade5d0ac68573c129a0a4d6a6e855142fca08e5716e824bc118a17454b6e9772c3b9e92dd7f4e65b76e89e09e956f28c80412ce1d6705b385e6c14b6155b0a9d8316c3d764bd330839626411dd92ddb863b1d03c5bb09735a6e8242413d2b9b52ee59b91d71228f75577c8214516cad43512306d3775cba0bf6ea6ee43742d2609737c6e824259cbaa41cfc6ec2fdc13d21dc55cdaaedd412ae1dcf47baabbe410a2877557ba64376125e9f5d04b4827a417ee09570ee7a8a7548399f5de1aea557417ee09570ee7b9b941742b569176b825ac3ad60b6b0ab982dcc2ee61f4b0be585a6c1a16089b0ba589d15f3aafe9d0fa7aa194138ab924e1aec79cc14e6320104b38759c16ce179b052d8556c2a760c5b0f5db95752abbb86504ab795778abacbb905fb715765dae096b0eb582dac17ee157305b985dcdc1e2dcc13083a57843e96161b044d85d2c179e08cf4cd485f3b7cbb16037236779771cba09090ae7ab977943ace5d8a9caba731cbb4e47532e8573d9b4a0bf7503c8773b4cbb0bf540ce85a4c2b9e080105fbaae742a8a0c950b4a85b14138a0ccf0467a417412ae50e714c08dfdd6ad20a5b0b018bb5c18b6163b049d82cec130e0b8704b5855ac3ad609f50f7a855cc3ae60b7353d8827ac2b36089b0bc4b39943b8224ff3fdf875c320bb0a490426bad95833ab569176b825ac2ad61d6b0ab9875cc16e616f30be585a6c3b1616cb06858226c4e8affb11a7a882042c2a0ad30f12ba6a3573b859d0426ace741742b9e4d9cef1705233a1603176b825ac3ad6157305b985bcc1a16274563a087d3dfd3aa06519008259c2f36153b0ac383125b1520848c2cec255ca1cea97948ce8bb5c12d6157304f587635a27229811308b0383233bcbb90bf287b95b1d1c19d85d0b9b93033b49415b0e7fa77398209430508b9b554952bfa8d74ec5b3c185e162f0fe7af7b5053a09570fb4aaa75453a1dcf0526a9de56c3a0ba10662a71b3553b1545514e8773c149aa77905d0a71b42f1aa254d14ec2135b0d2dbd4c14ec7d442bd2094d648e85514192a16955c4e82e858ed2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17cf05e7af3d538f9bda3c6d1b2f0c117e088f0ff6a810c2ffd8da38fdc821e418f20a79040a8305419ca09e505f28573c3fda1ded0b768d344185e1e2f049785d3c3e9e5dcb05fb85f3c179e15e925d58c8058946a0a3246789e7417b6083b0bcd8796c11761f0779518bb5c2ad62e3544fe875cc119e1d8b0b65822942b2a16654f918333be5470a490b249035c4b3a161b058d855cc3ee6154b05658582c406aec7d0467855e4114a159511ce8599415920ccf0b64afc8b8947a8a3206b8deac16361f730b05829044069a8a3976b855ac5c6a89fd0eb98c00c3b1616cb4f916828e17422135101a8bb5cc72dbf238ba48278de7699f2384f1adf33de470c1d040eadc8c167e2dd14e3e6dc8f2f0a092eeb91c5f9c145e1fcf0b4782cdc3ffe082f559187f9c3c5e34d165e16ac8e3ea215e90ff385b3c3d9e1e2f65e187ee410f20c79040a8339417ca09cf0b17ad48c2b9eb63d6b01a648ca1cdb523cbc2be48c125e1695048a87715c2464940fc91e5e14125e0973435a6648e3d9ef0230aa283254152a1695048a85a3c166ee1238ff3ab88c145e43294f11aef0c14f21dd6cf11c78bc69a2d3c2d711c7d443f9e4329051785b3c139efa230f5a878bd17860879620e7e88e2b9e97850617824bc2b8a1e2f45e1821e418f20815060a8339413ca08cf0ba787d3d0d0a166d7eec85f3d90460b8d4a11822ec2f360bc77f86aa113284716496211855444289c423840085925fe1a87f90b88822442f02b6cd05647208e497a158d7f867c08f2f860879063c85a3c145e1fcf0fff820bc166e1fe75be1a5e14125e09730b678d3443c5ed9ccdbe1c573c3c5eca1ccbe1c5a3c145e1e2f059b90ca43fcecbc2dde1c7ffc132e157705bf87dfd97871fcf45e1c2a3c2c5e17e769e1c30bc2d9e85430f5a874dd93861ecf44a1a5e146d2a16030eb59250416e6089b1fb28273c125e097305c6bcd0c17ee0a2d04f483075afbae1390fa8b1033938709090f67bc70f128697850b018da541606096b0ab5875ac16d615730eb982dcc2ee608f30ff987c2c13161f4b0be5858ac2b561feb0b658342c1136174b17988fd9410c209cf0497825cd4e868e356ba185eb410ea156d7e6187d454271fcc38ea9b5ee42f9ef34304abbf764122a1ec50ae2adfd4199e08cf46dabe8d414b616270533a430c2c2aa9dd0ed282f4c3e9e1dd342b4879748ad21766c861c29243aa61f650f12824942e920ad30fb885ccc3e121dd3047c8298c2b0a1f630b2975d0ed30e97cd2ad5bcd0b4e8715450fa2bcd0c2cdab34305e782fb5afba158d709c87d458419f343f2a185f3b66870b8d4ea183425da863295058c85d543e8216750f169a01b3a8715b138597b50e1a1232950baa858442ceaaac10f1685e8c3d99e5438f76a16d50706d7dcc2a1c74dc139e15cf0f67a2af57dfa72dd6301824bb12871fe77fc1b790c3c621ee70a9b8595dfc86b4430fdb7f90e3d6ac1cd5f7e7790e151e1edd0ea987ffd24861d3d04e98574c172e1f77057f87f5df486b4430b9f7e90e3d6afafd552187fb500861dfed521ef7b5e486ee030eff7c90e12e6178d667c9b91b248743296a2187a5c12ee09df0fbf8775de88617ad4e3e87ad5eefa08737b417d10f13bab4438626b0e13a8871d37482185f9df08609570626b5ca3f087898363bea1df4186ec843770185ffb908716936821a2bf43b8a088ee821c7da5177190438bd685f9d8085a0438439b180b80879cfd4021c21cd8105ff838fa8bba0c176617b3043985b943bca1fe5050a8fd9443ea171b0f8d8226c19360a9b0ab9875cc16e617730fb987fcc1496162b04f582aac3cd61d6b062585c2c166efd82c1c1c56354371fd83eac182a3ca25e17ad2194824bc2fce1d370b6787f3dcb99d583a194857a4151e17e70f6eba60c3a7a1f770b9fa0cf43bfde983d8c1a260deafa877cc4c1ef4f4107ec77cd8c1c7adc3b6e09770b7b857dc2f6e1fed04a6b580dd406a23d28bf7ba0e3a6e0b37051787f3dcd05f6838a9fb980d157ac6037bbe79a0f8506a4830aa282a3c865217e76941a1df52f0ae0fd0bd68273c2d9e1e2f5b0e74a0e3d6aa283657e824bb450716935b0170a0e2b1a17e7054790ca4129a1e4d4a41a5e15c1fa17ad04e78773c3c5e89bcca41c58fc4982e6bcd241e120c151e9082c241c7ffc2e0209170b8b8565c172e9f030b49a5e158c0685e56b018279b21071d376041828bd0105c0838b49bb80b0107b3030e9b85a3c2d9e9f03a1948273c3c5e17e70f67a6c0c151e9c7d7c3ea2c0c606afb0344de8773bf607db030484a0673b6070a9d7eec66c0e3d6a8b030ea787fb54fb98b03e3be85eb539f9b3038fff856342fcedd030440824dc3d6e1d7704a6a840bba07168f0fffbe40c2f1e089f064f8217c2abe9cfd04a6879342f5a169f44de8267bf20743290af482534151ec9030f67a73f3920717ad0f67824bc12e609cf0f17adfd42b9da1038640876dc2dee15f749de825cc2f5aaa0cf701c7b3d2f0a0a2f0ae782cdd6c07c6035f7e7580e103a0b615b1e7980e3efee9fd0a9f7180e12120cc50fe7830bc151eca0321947a80e2ddac7695b1e7280e2fce1e2f63be85eb50bfa1d6b05b98342c5e62bc036bdca300b780717ad557ea17f50af237bd5bbc8815b18071d530b678573c139e09572ee5bc7742f5a1ded0b76aabf50bfa0bcf0be78780d7cba096b0ab5875ac426a0ccf0ab9875cc16e60ba10ff98292c2f9615ab0b0d85a6c3b16094b06858212c1136edb91798a27f4600608cf51fe87d3c6e6a09590b3292eac64022bef051282294154a174f7e428774b47fbe5fd0f2c88f0415a61f230429ad7f485561eb1058e83224125a16ccdafec5c94568208f1244b797f78bfa1f657b7e717f7f3fa1614c2fecbb5d55f9f9fda1558219415a61f232f7f7a7f63d2e09770bcfb6bf313fb096b0eb582dac2ae60b730bb987d2c2c36089b0ba5a66a37dfb1fe7059b878bc145e1ecf21948273d0df9f6fd8524858541a4a0b250ba482b4c18bab5f8c37eecee513b9) (ReplayFast.packedGroup 1 0x2a3c3a6e0acf6b9185eb42d1e1fe7059b87f3c139e0a2f0b1787ffc105e1ecf0bf385b3dde46bda30f5aadc8c3dda0bed05fb830bd87461e2f05f2bc70b8747))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 1 ||| neg 2 ||| pos 20 ||| neg 32 ||| neg 39 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 61 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 110 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| neg 2 ||| pos 20 ||| neg 32 ||| neg 39 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 61 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 110) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [27, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 2 (by decide))), (sz.lift (by decide) (m.bitC 15 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 49 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 4 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| neg 2 ||| pos 20 ||| neg 32 ||| neg 39 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 61 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 110)) (b1 : f 1 = true) (b2 : f 2 = true) (b20 : f 20 = false) (b32 : f 32 = true) (b39 : f 39 = true) (b45 : f 45 = false) (b55 : f 55 = false) (b56 : f 56 = true) (b61 : f 61 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b110 : f 110 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 5, 40, 65, 79, 90, 110, 113, 123, 168, 193, 206, 221] := by
    by_contra hno
    have : (neg 1 ||| neg 2 ||| pos 20 ||| neg 32 ||| neg 39 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 61 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 110).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 3 : Nat) ||| 2 ^ 5 ||| 2 ^ 40 ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 110 ||| 2 ^ 113 ||| 2 ^ 123 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 221).testBit k = false
      have h3 : (2 ^ 3 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h5 : (2 ^ 5 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h40 : (2 ^ 40 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h110 : (2 ^ 110 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h221 : (2 ^ 221 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h3, h5, h40, h65, h79, h90, h110, h113, h123, h168, h193, h206, h221]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 5/2=2 by decide, show 5%2=1 by decide] at ek; simp [b2] at ek
  · rw [show 40/2=20 by decide, show 40%2=0 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 110/2=55 by decide, show 110%2=0 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 221/2=110 by decide, show 221%2=1 by decide] at ek; simp [b110] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b1 : CertH5.Sinz.extAssign p w 1 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (1 : Nat) = CertH5.slot 0 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b2 : CertH5.Sinz.extAssign p w 2 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (2 : Nat) = CertH5.slot 1 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (1, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 1 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, true, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b55 : CertH5.Sinz.extAssign p w 55 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (54, true, false) (by decide)).mp ⟨i, (coord (q i) 54 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b110 : CertH5.Sinz.extAssign p w 110 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (110 : Nat) = CertH5.slot 45 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b1 b2 b20 b32 b39 b45 b55 b56 b61 b84 b96 b103 b110
