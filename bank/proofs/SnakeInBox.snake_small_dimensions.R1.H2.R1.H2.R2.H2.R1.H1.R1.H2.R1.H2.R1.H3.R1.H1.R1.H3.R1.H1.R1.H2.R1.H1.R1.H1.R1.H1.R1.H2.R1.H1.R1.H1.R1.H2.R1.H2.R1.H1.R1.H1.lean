import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 2348851203))) (.fork (.fork (leaf 4496334851) (leaf 4496351235)) (.fork (leaf 2348900355) (leaf 4496384003)))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (.fork (leaf 10939850883) (leaf 10939883651)) (.fork (leaf 13087367299) (leaf 13087432835))))) (.fork (.fork (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (leaf 7147429601283))) (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (leaf 20341837570051)))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (leaf 77524764762243))) (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (leaf 21441483431939)))) (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))) (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109410601984131) (.fork (leaf 91819355463811) (leaf 109411541508227)))))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (leaf 22541666164743))) (.fork (.fork (leaf 40133852209159) (leaf 22541666164741)) (.fork (leaf 40133852209157) (leaf 79791760605864921497911300)))) (.fork (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 110510650499207) (leaf 110511187370119))) (.fork (.fork (leaf 110512261111943) (leaf 84122371432581)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 110511187370117)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (leaf 110512261177481))) (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (.fork (leaf 85221614641283) (leaf 1155085)) (.fork (leaf 42333143932933) (leaf 42334217674757))) (.fork (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 95118293082253)))))) (.fork (.fork (.fork (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269071143044)) (.fork (leaf 25840603750407) (leaf 43432789794823))) (.fork (.fork (leaf 43433863536647) (leaf 43433863667727)) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)))) (.fork (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (leaf 1204243))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 1220629) (leaf 15944596496389))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (.fork (leaf 46732801155093) (leaf 46732801187861)) (.fork (leaf 86321931657349) (leaf 117108525703317)))) (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 99516339626117) (leaf 117110136348821))) (.fork (.fork (leaf 122109330011298504329281668) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 47830836387863) (leaf 47830433718279)))))) (.fork (.fork (.fork (.fork (leaf 47830836371463) (leaf 87421443301511)) (.fork (leaf 100615985504407) (leaf 100615582834823))) (.fork (.fork (leaf 100615985488007) (leaf 122713866717090412722577554)) (.fork (leaf 122713866717090412655427718) (leaf 1253401)))) (.fork (.fork (.fork (leaf 18143619768341) (leaf 13745439023113)) (.fork (leaf 48929945346069) (leaf 18143619768329))) (.fork (.fork (leaf 48930482233367) (leaf 18143619751945)) (.fork (leaf 48930482233365) (.fork (leaf 48929945329673) (leaf 48930482233353))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (.fork (leaf 84122774184073) (leaf 119309428007063)) (.fork (leaf 119309428007049) (leaf 123317222723171364021371016)))) (.fork (.fork (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (.fork (leaf 26) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (leaf 10537361555))))) (.fork (.fork (.fork (.fork (leaf 10537361547) (leaf 12550643867)) (.fork (leaf 10671579283) (leaf 10671579275))) (.fork (.fork (leaf 12550660251) (leaf 12550627475)) (.fork (leaf 14698111123) (leaf 12550627467)))) (.fork (.fork (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (leaf 51129237069845))) (.fork (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))) (.fork (.fork (leaf 1302559) (leaf 52231030431771)) (.fork (leaf 86441664369572614550765582) (leaf 105014032031895)))) (.fork (.fork (.fork (leaf 122606218076311) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (leaf 1318945))) (.fork (.fork (leaf 35736342749209) (leaf 35736342732825)) (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677893777)))))) (.fork (.fork (.fork (.fork (leaf 123708011454621) (leaf 106113677861009)) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (.fork (leaf 1335331) (leaf 124805644050563)) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 29140078338053)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55528894341157) (leaf 88255274378863047984037892)) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905424130181) (leaf 126945623549545180858433668)))) (.fork (.fork (.fork (leaf 126945623585573977877397636) (leaf 1368103)) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (.fork (leaf 56627600613383) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 100616656707719)))))) (.fork (.fork (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 127550160255335989672951942) (leaf 1384489))) (.fork (.fork (leaf 57727112224777) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)))) (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 128152926073696271925018760)) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896))) (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 95119232770189)) (.fork (leaf 130303739125901) (leaf 103915460010125)))) (.fork (.fork (.fork (leaf 130304812884133) (leaf 130304812884109)) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))) (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 34637770743847) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 91277957943849737030778894)) (.fork (leaf 129968307114532419996565670) (leaf 129968307114532419996565646))) (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 35737416622125) (leaf 35737416622121)))) (.fork (.fork (.fork (leaf 35737416605737) (leaf 106114751783057)) (.fork (leaf 132504104607919) (leaf 106114751766673))) (.fork (.fork (leaf 132504104607917) (leaf 106114751733905)) (.fork (leaf 132504104607913) (.fork (leaf 132504104607889) (leaf 92487031319406406267060242)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (leaf 64324987297813))) (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))) (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))) (.fork (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452)) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251414))))) (.fork (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 132386453901670706190794902) (leaf 1515577))) (.fork (.fork (leaf 35737953542185) (leaf 66524816023605)) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719529) (leaf 106115288719513))) (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 132990990575935767857922200))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 138001394393243)) (.fork (leaf 138001528610971) (leaf 138001260044443))) (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (leaf 106115557138605))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 134200063987519584241811612)))))) (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (leaf 140200686117039)))) (.fork (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 4362592317) (leaf 4362592305))) (.fork (.fork (leaf 4362592289) (leaf 8657575999)) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362477601) (leaf 8657575985)) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))) (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575601) (leaf 12953575585)))) (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (leaf 17248559293))) (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))))) (.fork (.fork (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (leaf 54431396159491))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 46734412161093) (leaf 55530505183301)))) (.fork (.fork (.fork (leaf 42336097181701) (leaf 55531042086981)) (.fork (leaf 46734412128261) (leaf 97926681115941660810297348))) (.fork (.fork (leaf 117111478853765) (leaf 136617030286625992707948676)) (.fork (leaf 1630279) (.fork (leaf 56630687899719) (leaf 47833655336967))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56630687948871) (leaf 47834057990151)) (.fork (leaf 56630151012359) (leaf 98531217785703672605851654))) (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 137221566992417901034094726) (leaf 1646665)))) (.fork (.fork (.fork (leaf 57729796874249) (leaf 99135754527523827993837576)) (.fork (leaf 110514274869385) (leaf 119310502125705))) (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))))) (.fork (.fork (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)) (.fork (leaf 1679437) (leaf 100344827939109294114947140))) (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676)))) (.fork (.fork (.fork (leaf 100344827939109294114897932) (leaf 1695823)) (.fork (leaf 44535523139655) (leaf 52232238784587))) (.fork (.fork (leaf 61028331806795) (leaf 44535523139599)) (.fork (leaf 131406606491847) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139639713815582235803861134) (leaf 101553901350691461298454544)) (.fork (leaf 123709085573265) (leaf 132506252353737))) (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (leaf 102158438020455122562727954)))) (.fork (.fork (.fork (leaf 140848787191138354948751506) (leaf 51132995624981)) (.fork (leaf 46734814781461) (leaf 64327135158293))) (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 121510599237829)))))) (.fork (.fork (.fork (.fork (leaf 119311307415701) (leaf 121510330671253)) (.fork (leaf 141452438435198677238186132) (leaf 141453323878914215296663700))) (.fork (.fork (leaf 141453323896928613806145684) (leaf 65427317907539)) (.fork (leaf 65426781003799) (leaf 65427317907479)))) (.fork (.fork (.fork (leaf 65426780905495) (leaf 103367511432038939215151174)) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126))) (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 1777753) (.fork (leaf 66526426882133) (leaf 48934106603545))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 66526426865689) (leaf 66526426767385))) (.fork (.fork (leaf 123709622493385) (leaf 123709622493337)) (.fork (leaf 136903762026697) (leaf 119311307448473)))) (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 142662397308512430458568856) (leaf 67626206978075))) (.fork (.fork (leaf 67626341195803) (leaf 67626072694811)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 1810525)))))) (.fork (.fork (.fork (.fork (leaf 68725718556749) (leaf 51132995575837)) (.fork (leaf 68725718491165) (leaf 105181121531399715726983196))) (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218653) (leaf 143871470702081848601379020)))) (.fork (.fork (.fork (leaf 143871470702081848601313436) (leaf 143871470688569400049107100)) (.fork (leaf 1826911) (leaf 69825364418639))) (.fork (.fork (leaf 52232641437727) (leaf 69825364418591)) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664121374) (leaf 140202833862863)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025097375) (leaf 140202833862815)) (.fork (leaf 144476007398866557538582734) (leaf 144476007394360208863641758))) (.fork (.fork (leaf 123710025212121) (leaf 145080544100153216969867424)) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)))) (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 7718346851) (leaf 6778806339))) (.fork (.fork (leaf 6778806307) (leaf 7718363235)) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718330435)))))) (.fork (.fork (.fork (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (leaf 16309330147))) (.fork (.fork (leaf 16309346531) (leaf 15504007331)) (.fork (leaf 16309379299) (leaf 15772442819)))) (.fork (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64328745918563) (leaf 64328209031237)) (.fork (leaf 64328209031205) (leaf 130307766132963))) (.fork (.fork (leaf 134705812644067) (leaf 128108474425509)) (.fork (leaf 134706081079523) (leaf 130307497681093)))) (.fork (.fork (.fork (leaf 130307497681061) (leaf 125909316706469)) (.fork (leaf 146289027247455171178430628) (leaf 1892455))) (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65427854876711)))))) (.fork (.fork (.fork (.fork (leaf 131407277777123) (leaf 128108608643239)) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (.fork (leaf 131407143526567) (leaf 135805190037671)) (.fork (leaf 1908841) (leaf 66527500755017)))) (.fork (.fork (.fork (leaf 66527500754985) (leaf 66527500738633)) (.fork (leaf 66527500738601) (leaf 108807456308923179341512744))) (.fork (.fork (leaf 132506789404873) (leaf 132506789404841)) (.fork (leaf 128108608430249) (.fork (leaf 132506789388489) (leaf 132506789388457))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 132506789159081)) (.fork (leaf 1925227) (leaf 67627146567723))) (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 1941613) (leaf 68726792429645)))) (.fork (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 110016824881924623630630956) (leaf 139104396091621))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 148707174039094307952623788) (leaf 1957999))))) (.fork (.fork (.fork (.fork (leaf 69826438291535) (leaf 110621361578709332567834702)) (.fork (leaf 140203907735783) (leaf 132507192058063))) (.fork (.fork (leaf 132507192058031) (leaf 140203907735759)) (.fork (leaf 140203907735727) (leaf 132507191861423)))) (.fork (.fork (.fork (leaf 149311710744885116767158446) (leaf 132507192107241)) (.fork (leaf 141303419363561) (leaf 149916247450678124873580752))) (.fork (.fork (leaf 149915694034844014924660912) (leaf 149916247450678124873384112)) (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (leaf 67627683438643))) (.fork (.fork (leaf 138005287166179) (leaf 138005018599603)) (.fork (leaf 2007157) (leaf 68727597867109)))) (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (leaf 66528306044981))) (.fork (.fork (leaf 66528305913909) (leaf 68727329300533)) (.fork (leaf 64328208916533) (.fork (leaf 2023543) (leaf 69827109511271)))))) (.fork (.fork (.fork (.fork (leaf 69827109511255) (leaf 66528440279127)) (.fork (leaf 66528440393833) (leaf 70926621139049))) (.fork (.fork (leaf 70926621122665) (leaf 66528306077785)) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 152334099125940578825339064) (leaf 122))) (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8523833459) (.fork (leaf 8255332459) (leaf 8255332443)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8255332411) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (leaf 16980599027))) (.fork (.fork (leaf 16980598971) (leaf 17114816755)) (.fork (leaf 17114816699) (leaf 16846315739)))) (.fork (.fork (.fork (leaf 16846315707) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (leaf 68727732084797))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)) (.fork (leaf 139105067245789) (.fork (leaf 139105067180253) (leaf 139105067180221)))))) (.fork (.fork (.fork (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (leaf 70927023825015))) (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 140204578824415)) (.fork (leaf 140204578824383) (leaf 140204578693311))) (.fork (.fork (leaf 70927023808577) (leaf 70926889590849)) (.fork (leaf 141304358904001) (.fork (leaf 141304358772929) (leaf 141304224686273))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224555201) (leaf 141303419248833)) (.fork (leaf 4210947) (leaf 4235779))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (leaf 4366867))) (.fork (.fork (leaf 4210951) (leaf 4227337)) (.fork (leaf 4342025) (.fork (leaf 4227341) (leaf 4243725)))))) (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (leaf 4325657))) (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4227357) (leaf 4243741))) (.fork (.fork (leaf 4292893) (leaf 4325661)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4292895))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (leaf 4260135))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (.fork (leaf 4210987) (leaf 4243755)) (.fork (leaf 4292907) (leaf 4309291))) (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4292909) (.fork (leaf 4309293) (leaf 4210991)))))) (.fork (.fork (.fork (.fork (leaf 4260143) (leaf 4210995)) (.fork (leaf 4243763) (leaf 4276531))) (.fork (.fork (leaf 4325683) (leaf 4358451)) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (.fork (leaf 4276533) (leaf 4358453)) (.fork (leaf 4227393) (leaf 4292929))) (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309321) (leaf 4211019)) (.fork (leaf 4292939) (leaf 4309323))) (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4309325) (leaf 4227409)))) (.fork (.fork (.fork (leaf 4260177) (leaf 4292945)) (.fork (leaf 4211027) (leaf 4276563))) (.fork (.fork (leaf 4325715) (leaf 4342099)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4276565)))))) (.fork (.fork (.fork (.fork (leaf 4342101) (leaf 4211031)) (.fork (leaf 4260183) (leaf 4276567))) (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4211039) (leaf 4211043)))) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (leaf 4358499))) (.fork (.fork (leaf 4227433) (leaf 4260201)) (.fork (leaf 4309353) (.fork (leaf 4358505) (leaf 4227437)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243821) (leaf 4211055)) (.fork (leaf 4227449) (leaf 4260217))) (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (leaf 4211067)))) (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (leaf 4358523))) (.fork (.fork (leaf 4227453) (leaf 4292989)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683)))))) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (leaf 4473219))) (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (.fork (leaf 4563499) (leaf 4596271)) (.fork (leaf 4407687) (leaf 4424077))) (.fork (.fork (leaf 4440461) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538769) (leaf 4424085)) (.fork (leaf 4407703) (leaf 4424089))) (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (leaf 4407707)))) (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4538779) (leaf 4424093))) (.fork (.fork (leaf 4440477) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4424101) (leaf 4440485)))))) (.fork (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4424105) (leaf 4456873))) (.fork (.fork (leaf 4473257) (leaf 4407723)) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (.fork (leaf 4571565) (leaf 4407727)) (.fork (leaf 4456879) (leaf 4407731))) (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4407735)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456887) (leaf 4473273)) (.fork (leaf 4424125) (leaf 4407743))) (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (.fork (leaf 4555201) (leaf 4424133)) (.fork (leaf 4440517) (leaf 4407751))) (.fork (.fork (leaf 4456903) (leaf 4424137)) (.fork (leaf 4456905) (leaf 4473289))))) (.fork (.fork (.fork (.fork (leaf 4506057) (leaf 4407755)) (.fork (leaf 4407759) (leaf 4407763))) (.fork (.fork (leaf 4440533) (leaf 4473305)) (.fork (leaf 4424157) (leaf 4440541)))) (.fork (.fork (.fork (leaf 4407775) (leaf 4456927)) (.fork (leaf 4424161) (leaf 4456929))) (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4473315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4440549)) (.fork (leaf 4424173) (leaf 4440557))) (.fork (.fork (leaf 4588013) (leaf 4407791)) (.fork (leaf 4456943) (leaf 4424177)))) (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (leaf 4555249))) (.fork (.fork (leaf 4473337) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4555259)))))) (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (.fork (leaf 1204235) (leaf 10201686040)) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 12080021515) (leaf 12214255627))) (.fork (.fork (leaf 1531915) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 745483) (leaf 1794059)) (.fork (leaf 15033171979) (leaf 15033524320))) (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1925259) (leaf 16107044875)))) (.fork (.fork (.fork (leaf 16107266160) (leaf 942091)) (.fork (leaf 1990667) (leaf 1138803))) (.fork (.fork (leaf 1990795) (leaf 9663832080)) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152)))))) (.fork (.fork (.fork (.fork (leaf 10939924496) (leaf 92368640737296)) (.fork (leaf 94567664025616) (leaf 95667175669776))) (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 9664159760) (leaf 12550537232)))) (.fork (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 113259361976336) (leaf 116557896908816))) (.fork (.fork (leaf 9664421904) (leaf 14698020880)) (.fork (leaf 123154966773776) (.fork (leaf 9664552976) (leaf 15771762704))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131951059927056) (leaf 9664618512)) (.fork (leaf 16308633616) (leaf 10201751576))) (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (leaf 11275493416)))) (.fork (.fork (.fork (leaf 11543928876) (leaf 11678146606)) (.fork (leaf 12080799796) (leaf 12214255635))) (.fork (.fork (leaf 12215017526) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 1597459)))))) (.fork (.fork (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13825630286) (leaf 14228283476))) (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 15033171987) (leaf 15033589856)))) (.fork (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (leaf 16107044883))) (.fork (.fork (leaf 16107331696) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10939990040))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92369177608216) (leaf 100065759117336)) (.fork (leaf 12550602776) (leaf 13087473688))) (.fork (.fork (leaf 14698086424) (leaf 123155503644696)) (.fork (leaf 15771828248) (leaf 131951596797976)))) (.fork (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 11275624488) (leaf 11544059948))) (.fork (.fork (leaf 11678277678) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 1531939)))))) (.fork (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (leaf 1335363))) (.fork (.fork (leaf 14228414548) (leaf 1335387)) (.fork (leaf 1794211) (leaf 15033172003)))) (.fork (.fork (.fork (leaf 15033720928) (leaf 1925155)) (.fork (leaf 1335403) (leaf 1925283))) (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))))))) (.fork (.fork (.fork (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 98967321215016) (leaf 100066832859176))) (.fork (.fork (leaf 12550733864) (leaf 11274838056)) (.fork (leaf 13087604776) (leaf 11275034664)))) (.fork (.fork (.fork (leaf 14698217512) (leaf 123156577386536)) (.fork (leaf 11275165736) (leaf 15771959336))) (.fork (.fork (leaf 131952670539816) (leaf 11275231272)) (.fork (leaf 16308830248) (.fork (leaf 100067101294636) (leaf 13087637548)))))) (.fork (.fork (.fork (.fork (leaf 123156845821996) (leaf 131952938975276)) (.fork (leaf 16308863020) (leaf 98967723868206))) (.fork (.fork (leaf 13087653934) (leaf 123156980039726)) (.fork (leaf 131953073193006) (leaf 11677884462)))) (.fork (.fork (.fork (leaf 16308879406) (leaf 100067638165556)) (.fork (leaf 12550832180) (leaf 12080144436))) (.fork (.fork (leaf 13087703092) (leaf 12080341044)) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 131953475846196)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 12214296630) (leaf 12550848566))) (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 113261912113206) (leaf 116560447045686)))) (.fork (.fork (.fork (leaf 12214558774) (leaf 123157516910646)) (.fork (leaf 12214689846) (leaf 131953610063926))) (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))))) (.fork (.fork (.fork (.fork (leaf 14228611156) (leaf 1531995)) (.fork (leaf 15033172027) (leaf 15033917536))) (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 1925307) (leaf 16107044923)))) (.fork (.fork (.fork (leaf 16107659376) (leaf 1990715)) (.fork (leaf 1532019) (leaf 1990843))) (.fork (.fork (leaf 14228676692) (leaf 745539)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 15033172035))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033983072) (leaf 1925187)) (.fork (leaf 1597547) (leaf 1925315))) (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (.fork (leaf 1990851) (leaf 123159127523406)) (.fork (leaf 13825368142) (leaf 123159530176596))) (.fork (.fork (leaf 14228021332) (leaf 15033172059)) (.fork (leaf 15034179680) (.fork (leaf 876635) (leaf 1925211)))))) (.fork (.fork (.fork (.fork (leaf 16107044955) (leaf 16107921520)) (.fork (leaf 1990747) (leaf 1794163))) (.fork (.fork (leaf 15033262176) (leaf 15772418144)) (.fork (leaf 131956428636256) (leaf 15033327712)))) (.fork (.fork (.fork (leaf 16309289056) (leaf 16107044971)) (.fork (leaf 16108052592) (leaf 1990763))) (.fork (.fork (leaf 1925235) (leaf 16107069552)) (.fork (leaf 16309420144) (.fork (leaf 113) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x95b0fe348aa617863ca98be18b2a61b0609831254c324c14860edc9454c39f4166930a99aa082f0c19a63a41046385f1c1b4e2d49050e4cca66a4225289194c216c158d3d2985e082b425a53096d19a04d4a61ae60d889294ca90410b60f3b06dd8332419a20aa90fed8cd046a820b5b0be18371c2f260cad078e4d0a6166a0e7d05e14e0a618da3bc89414c2eac2f560e33069983c6c1c3634c893e4c274c58613bc984d1834c42f1933c990608276247930a1504714f7266cc22d4896e4c3cec1976085b04ad829ec1cb61fc71b3089d425d930e3306e98286c11c53ac986b9833cc1c660eb3050d83a6c699338c917d04932614360ce29c64c374c11460ce29864c5f1478e120c986688355a7e930f3317a4c3dcc1b113749864e829d41c3a0a1306698a48246930e3306b94f5263ffe0c9e96a4c32742f860bc307218350c60c13149849c8ee241a153e49851982ccc1c660f33050d8326c5f41324984638387244930e33050d4f126193a36610be182f0c1c860edd0741822f419260dd906d389e2610b60a7a9dc4c34cc1b152b89980883d2a67131fff05c48d4241e5208a90538833441bb60bdb0fed8216c14b60b5b06d383d1c1e0e0dc718808315446120c9e9a44c32742f8636f105e14a226193a17c305e187e4c19260d43052183b74166a0f3d05da48c2614ea0b1d1558834726a1317ff0fff8c42471620b7e9884ce2c4581121099aa0833442f860bc30fed89dc416b60f069904c29d417b622b10fed4b0263ffe0d7f1d2087e6c15b60dbb0be38369c62020cd10bed87f6c1076095b05ad8236c1a760f87078383a9c1e1234410be182f0c4ee222f09b78c7e4c19261fa505218260c1db922f1860083274155208e5064983a0c1dba097d073e831841882082105da49dc619520cd3062a87e4c19252371853a831447ce20aa9062a85e9419720c9306698370a7ce3091504728324c1b060c529d38c3bac18b92a71854c83d6264e30a750429823b278e317ff0fff8a2c4171237b106bf82dfc19a23fb186ed8f0c47c6137b1853a8e2c41e5208a906688376c17b61fdb042d8296c16b60da707a383c1c1b8e3101068e82c7418aa2ab184298b4826563354112e048ac614b60b5b07a38371c19da0d1c9c58c32b4686128b18bff87ffc6e8231011d98835fc42620b7e9d98ced0419920cd10bed87f6c12b60b5b069d8371c195a32309898cdd046201213186688f8c61bb617db042d8256c2f8e097b1ce84c8c61d1222318fe483c7278633bc118804b0c61ba60c129a18cee44151124318600829d413b20dd90be182f0c17060d19045c8310418aa1f99043085e6419ca08c3065485fd273a3366104ec8a1041bb121d1844e824cc11660ab30699832cc1d660a6b04d583bac1e1a0c5d06318333271a30ddb0bed8c34610b6095b0fcd85f1c12f6275186008327413b20dd9042c87e641dba0b190620495463fa20e089ca8c7ec4141129518400822746a220cb504b082d8411020a33059982acc1c660f3307598286c19360eeb11304a14610c60c63060983174193637918799833aa4f230a71074f4ee4676020d3a95c8c31541da60e1c91c8c2b441a76095b0bed4d646113a0a6b1b88834cc19fa0f7d0475831725d2317ff1548837e42ff209ae9548c5ffc106e0bf9062b4f246113a0ee3049982acc1a660eb3053583bac199a0a23062e4dc4618d60a6b0719834cc1436089b17d08374c11c53511844e83b8c3f96082b0719832cc1ed60f1b068d8be841bc63c609508c21b41825321185688376c17b6085b052d83cec13760e2906644c0461a660e1a9008c3a8c18b93fe186008327414ea0ddb05ed85f6c3fb6085b052d8256c16b60a3b079d835ec19f608c70fdd83dec1c4e0d3b06e3833241c3a0f1d05098334c18521fc906e182f0c11120e3d05b882e0c13020c810bd08226412f217d9055c4f58616e2088896b0c32b476420db492b0c2c74138e0dc704ad82d6c1a761fdb19904d986193a0dfd0ffe83b7254c331a1064e4c98618520d1c9130cbe8478c30dd304718338c18c6386187918317250c30ec50bc74c18619262061874183b727f430b9105684be86113a0ee311d08304c10460c2307b148e8613a6086304714b6861c660c6a9ad0c3df419fa0c5c9cd0c364c167a0b8298d0cea841dba0a7d052182b8c1b260c929d50c3274167a0e83057183d4c19252ca19fa08262a69430c9d0be38d1042f860bc31d908fc863f6a17b5079e839f41db93b219d8083e1a56433921058e4cc861d120bc905684f48612b60f869690c34b419d9352193208d1024a430f0d06664e4865e020dc69490c370c17860e3d05c14f88618aa0ec5064f4d8861002089d061a820d464430881062e8f08615660eb307754d0861e4e0ea7042d8236c1e76083b0664830a415a137c19da0833224f83324118e04ef0610b60da695e0c29d414260ced0614823425b830b790fdc4d7061332088092e0c327412060d0306e14c70614ea0ddb05a382b4418520cec9360c300411c20de106204cb06197617a71e204f3061e3a17c305e1893062f260cd306494a3061da60c549860c37644183095b04bd4fd061c661f8a97a0c324c6e830cd110408369a76833a41079d4ad062f260c9299a0c3cec1b4e0cc916a0c30741925354187538236c10760cd094a0c2624176e097706c44f90613120b5704eb836224c8317c71d20c216c54830ddb06684c90610b60da706494f10619260b6d06644d106193a17fd04fe83b7250830c01064e87e6c2f8e2581062085f0416320ad1076e820ec12fa08db075382f0a4b030c9d062c833441dba083b045e8236c1d4e17c29340c334c1c393a818600832743f320859062083b741eb608db04134e20618820cd10fcd8820610b60dda9f80c3c1c5e030b5b0fed833424e03097b1d80c256c2fb60cd09980c22041b120b331680c3ccc1ee5350184c487ffc14be0dbf06c44c4062ffe1fff1e00835fc16fe08ff072f82efc17a61fd306494f0062ffe17d30419830cc17fe08df063f82bfc1925) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcbb07ad8fad6199226a505d4833424d6b0c01064e83b74688209831b9a85e4418821f9b072d8216c12b60f270bd38c4042f853735969a85f0c1d2a310104dc8369c10b60b7a969ac3c9c1d4e085b046d87e6c107626a507a84f8d610020881059983ccc1ee635010494833241e760cbb055d8216c12b608db079387f1c3f4e34411e4a4df5610021fff056487ea47fca086f0fc8834344e2a2d151a208915446aa24d50440828cc16660e330799821cc1ee635011e6ac26a42f620a089a6ac7ef411c524d586f4828c411b2081505f28382410e60c730719834cc18960f4b123248d5612160f0b100a838cc19660a311cb24a55610020f6b067583bac1c660f330759821cc1ee60ab31a808220413520a3107044915610020989044e82804402a2c9511ca8317419d63b959f0a83ccc13522f4891cac32743ffe0ebd04cc8bc541dba0b5906b78260c19d2376505bd83dec10b60a5b06d38229c792b310116b24b256193a1fff04ee82fa41dba08d904a183de41add2f1587bc83a641eb12715998a8c4046a2a0da6998acb4546882291505e14b4562f8e3515842d8376c11a1391586e18a4561d4e08db041d823427c2b0f6b0675838cc1e66087307b982824176235009e0ac29d411a20ddb042d8311c148e0c750ffa4805650ca08009ff2c23e415d22765046c8242c1e160e330659835cc1ce622a49af2c30043ffe1f9105c88b39410de0b0313b285f0c14420c411572c3d6c11b608271a204f3961a4a2f649672c7ffc19221f9104378349411f20ae918a4823625ecb0ae9049c4dd96174a09b893b2c349411f20ae91f324cd961002096105b0822025acb27a905a18324a4acb3f21064e4e5961ae60e731a80826a41c113e6584008236412160d0b0719834cc14660c4b07a582204146224658ffc8241270cb0ec104684a19612160f0b0719832cc14660d7307398ca92774b0ee30692823e415d208d904858342c1c660d33062583c6c1e961ff906098328c1a0926a5860082b842fc20c409952c2204454b35011e52c2ec413520a089a52c300419c20be106204a2961e4e35d91aa0482962f66092b06c8823d26e4b0f3306cd49c96564a0d771c424ac96444a2305144289b043f360e5b042d8256c158e0f27065d82c741e3a25c105e18f21419a60b89196048896180209d106e882bdc71720a1104444a09618020a751f22827441ba20bd106a482d2415ee0a8107c4826dc56f20ec505028322465720e3b049d834ec1cb2085b052d8256c1af61ffb06d38276c3f760f7b0bed82c1c138e0ca7058e83c74728a0915076982594192617d9046885e4c18a20eb9110c82262728b0f85062a8234c10a60c929f22c3004460a38851ec283094144a0e1f076283154120e0b0707838216c12b60b5b0fcd834ec3fb626c1056883a2415120bc10738831027b0b2885136087e6c1cb6085b04ad8376c168e0ac70793832ec163a0f1d12e08f214171223b89e42c33245df20ca91242c3b1468b1388585d688ce2510b30c91d828996473720f1d076289c1618523ef89d82cbbe41a2a0ec51c0c48c1614ea0dc5132c82c741e3a17ad14028312412262db904838341c160e085b052d8256c3f360f47069d89b0419da0cb107444a0165df2265904d282c741e3a0c2905b68fbe44d821f9b072d8216c12b60907079385e9c18aa25c107698324a7df3239119184bbe64cb20b1d078e88be44d8232f99da0896e245f31f9b072d8216c12b609070793832ec2f4e25c106648307419520c931dbcc214c18a92b798600827441ba20bd106a482d2415ee0a49055b8371419120e3b049d834ec10b60a5b04ad8231c1b4e17fb071382c1c138e0ca7058e83c7457720c93076987fb418aa0ea51ba44aee610a60b93074248ee61ada2bc119604b6e6184a0a25062a496e667120cc89cdcc2e244cb20b1d078e835b418520a2905b68f4e456b12ab984b68b50265730c0104e883cdc2f8a0c111dc883a2271730e3b069d8216c12b60da704e38329c4e733cc1058e4ece6120e2a5907834cce64a720ee2919cc99641e393d399aa083b4c4b8227c0929cc242c1e160e33065983c6c1a360c1304e98338a4c730b1d078e830a416da0d6d15ac4f0e618020ee10ff08310248731f9b072d83d6c10b6095b046d82b1c1e4e0827058e83c74688232c1066982f0a5bb326591cec4d76610b61f9b13604e766193a0b1d078e87f2418520b6d06b68ed641cba0d1305088c70415a2085b05ed85f6c147608c7052d8256c76420a87069d8b56411113b5985088ad666a820ad112e08f9627ab30d33044d4b56618020a75070e82dc41a6a0c8106ea836d27cb327c10ff68ff826cb317ff074f49966158e0dc7152cc216c16b61f9b0fed89b0419a134598bff89c6416122d99074f4c1661a4a08f905748236412160d0b0719834cc11160d8b05ec830e25b330c010fff828441dc21fe107ab82f5c3fae0a37062087e6c1cb60f5b042d8256c11b60ac70793832ec2f4e0827058e83c7419923441060e885a24e330e1f1c0c4ec6619a20c01053a8376c17b617db0fed8216c14b6095b05ad87e6c1e8e0f8706e3831041e3a1fb504ea833b244330c9d04c185f0c1a7a0eb8920cc8ca43f3538198bff8ffa415fe32b10feb4ffa62ffe0e9f06cf8efa24fd32d0106754efa65cd20d5695f4c216c12b60ac7065d82c746bd308a90664497a66dd20cc9079d8216c158e0f271bb482c726dd30c9d0638822a4163a0ac704e38371c10b6095b05ad83a1c2f8e0da707c382a9c54d12f699e9085ed26ed30cc9045d832ec15760a5b04ad8236c198e1fc70fd38d10417862d491340485a6568217c29f34c208418812e699d54834243ffe3469064f4a9a62f6a0bc316a48a2a278d3083b046d83a9a68d33fa91be0491a610d60eb306654a1a611020db30719828ca7f5308a915904bea61b122349048549ea6193a0bc30be18250c40c123a9873e831827b5334410bda4b6a614662ec90771828cc16660e3307998286c19360c1304e98238a75531fff19948327a6553) (ReplayFast.packedGroup 6 0x9e31c5149a8e44620c889d51c216c3ff52aa39e6a8362445470da912a84f28e1b8e0d1c9651c9704193a0a7514904e28e113a39cd1dd28242c1e16333904e9838cc19660ea307b58346c18ba1fa304714d48e13820e289291c7e4411a13923870e8324c4f7a0cc69091c3c9c154e085b05ad8231c1e0e2b909511c35cc1ee60e3307998242c19d636029211c21cc1ce60e330659828cc1ed60f0b1b014df0e193a0a751cd04ef0e2ffe3101061985e9c106e0f0f04ad8396c4d8139c3856283a7a53873903044e4c70e104e2d4890e1c29d4120e0b4707938315419da1f930be14cb0e18020a750fcd8311c148e0c41063a82e842fe930c39c328310241870ac504e2833ba5e870ec506ab4dd0e2ffe0c570586826ba56870ac5044f4cd0e16aa093104d182e325a870e3307918b5f24a870989051982ccc1c660f33043983dcc1b120da90418830225487224906b94c90e158a0d569121c35cc449208e29621c2b1c77060dc69221c227414660ab3071983acc12160eeb178a8c6f418b93b83842d82d6c2f8e0da705538f7225b070c931e248960e655217a69cc1c28cc7c920e3306e98328c49912e83864e821ec1df61ffb040282e141f0a0d7d052c4b20e19a21fdb190482d6c14260dc71bfe85e4c1a392f0386d385e9c10b6095b053d8396c3f8e27509e81c31545a07085b04834d40e10860eed05a94e40e15662da907598318c74e13e0385638c344138d3603840082274615a2f1507bc8a00c11013c0384e382c7258071fb104404d00e18aa17fb052d8341a500708d90bf483172400708f9070c4fff61a6617ab0bc64dff6193a0b0d06688376c1076085b046d8349c1d4e17c306e1821f4118531fd85388355a43fb0b9904ec829ec12f6085b04ad83bec3ff60da7058382e1419260c5506d28201251fb0c9d07a9829f411853f7d9aa085f0a5efb17ff0fff82bfc16fe090d14be4cdf61dc60de506e98d9f25afb0dd312644d5f614ea1f9305c14e5f64e020cd894bec990442f9317d87918338a42fb2bbd064e4f9f6175a17ad068e4d9f610f20c131eac8212a54fb092b04b5839b411e93c7d9dde8339258fb17ff0fff835fc6cc20b7e943ec28343fe9307d87998326a40fb0c01053a85f041e720c5093dec296c174d3bbd840282112577b0bfd076e4cef61c66352891dec246418aa0dd9106082c1a4b7b0939071c82de417b131bd847c827a411b13ebd8fff82fbc128a24bc935ece5d41b52083107044caf61d120a890798822c4417a0cc8925ec7ffc5e7a0bee945ec256c197530bd84d883a22417b0c7106204fcf61eca0c92979ec7ffc7e5a0d0f0634834347a79333d86e98328c19c53d3d9f0e88d747c7a31010bd38256c1cb626c11ba04f8f6747a3c3d14528d10417853a3d8be38e6b410b608e115204f0f614223541064e87ffc49ba0ad106ed82f6c10b60a5b06d383dec73ba086f1e548327410fa0cc3076e834f46ec939dd84008349411f20ae91ce68242c1a160e330699828cc1b1608810748824e4160628ac926ec7ffc59ca1f9104378e7341906090b0785838cc19660f1b068d8be8246bb0a751e4e8cab44d820de10fcd8316c1cb60f5b042d8296c12b608db076d8376c16f60a07048382d1c1e4e086705dd832ec2f4e082706648c404773a279d862882342773b08d11ece85f0c1672269c9ecec32743ffe087d076e824f4193e0ec505388359446e23271062a49a76193a34890be1888641b0624a89e4eccab44d820de10fcd8396c10b6095b076d8376c120e0f27065d85e9c1992310106e1823443ffe0a7506288360c19720c9304728f8827c3b0a2115f68aab4735a0a111a208a07410b60ddb079382b4413860b0316724a07618021f9b06d38310462020b9113f6c2f0c78d20ad095f6c32743ffe0f83155682b24735a2d6d1ce68c2b410de0d6f0fc882e9412860edd04c18c3b414220ad106ed820ec10b608db06d383a9c792930ed864e87ffc15860d3d1bb283dec193e0a5b0762825941a0e0c5496b6c2624113a0c9d0fff8242c1c6609b306b987e2c1ed60d8913d683b7413ba0c5d04cc8feb4197e0f4306b783de418ca0a51043c4feb61ca20a35043883a824f5b1fff04a18390c1ade0cbf07bc82a6412a20c65043c4e6b6180217c704138216c11b60ddb07ad831044d823fa09556c2844655b3a41079d8369c4b723101068a83b147fd128ad9a2085f0a615b0f791538482b62f220ad09f96c2004113a1fff1bea8c734164a083106d48382410e60c730739838cc1a660cb305198312c1ed60f4b07858e73410de0d0d1be68935411020a2112e68b25418ba0ebd04cc82d6419d226b49be6c2004579a24d504404af36113a0a2112e68d23418ba0be9123249736619a0c009ce6c23e415d208d898e6c20041802089d0fff8ff941a1a235504378e5d47eea220d0510828044a9a0c5d1a468c3362f8e1fc704138216c12b608db06ed832ec1eb60cc9062082ea46a9b17910468495361002089d077185ffc3ffe0be9046c82d64102a0ee505f283c8419420aa10504821cc18e60a730739838cc1a660f330659835cc17e60c4b078d87ecc1e960d2b06b5832ac10563501059487fe41b220d0505d1820f4187a0da3065a8304c1cda0bed0606823d2691b0c01064e83af413320edd05ac8260c19d2390d042d87e6c1e760da70620833246202179105d48e452721b0c0105bd83c9c1b860e951880826e42f4e179104ad8396c1881220d840082274193a2ef5062e83af449aa0881059983ccc1ee635010494833241e760cbb055d8216c12b608db079387f1c3f4e0edd18808260c1b852ef585f482364182a0be5040083a8c19c60a1b070d838cc1a660a3307a582204146208849fbac227470ea2175062e8b2542f8e1fc7042d8256c1bb60cbb1f5a495d64d4a0cd09cbac262419d63b9514aa485d61312089d072d83d6c12b608db065d8209c19922c950494831744fd20d889c3ac7ffc1d7a2f15126a835bc7c6a0a2104cc82d6419d226b50be387f1c104e085b04ad8236c1bb6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x26fb9c9082c74183a2f40997dc2c0c2f863cfb879383a9c10b608db0fcd820ec4ae930fb86ed82f6c3fb6083b042d8296c16b608db046385f1c1b4e0e2707838371c1d4e2d49068e85f0c178627711ba44d9ee1c2209c510984e9ee1556207b07554c9ee48720cc913528ed0258f7089d06de82ef41399387b94f183c7250f70f6b0675881ee1c660f33043983dcc58160a089dddc216c3f3626a499ddc5ffc3ffe0c0d043a839d26b77086305b1496ee10020989044e83b8c60760dbd129d821cc18e60e330699828cc1ae60bf3063583dac1e3617ab16058362418ba17dd05ee826346816086d04408304c1aa609530594822841599253b844e83b8c14122c0b06b983dcc19e60e33079983acc17560ceb074d831742fba0bdd04c6821b410c60c12981dc22747db60a09050a8b02c1ae60b7307b9838cc1a660f33050d829ac19d609cd05de8317417ba0b629f6dc2624113a0ee30439831cc1c660d3306b9831ac1ed60f1b0bd583624139a0ecd05de837b418ba0c130bee82f7410da098c99adc2624113a0ee30bff87ffc10ba1fc304118308c14460e230ff18204c192e0e9705fb85f3c15be0f3f073f827fc153a0d9d06f182f8c1bfe0f7f061b830cc1cd217f9058683cd44c1608c512f98b72c5556092d04df8e86c5c363dab198d8282410e60973071983acc1ae61f8b05e5831ac16d60c1b058d83624139a347304f6834a4182a0e35051089caa6637080104c487ec42f620d8906b983dcc1c660f33043982ccc7b652e1b8618831b47ad60e089d0dc20042ffe3beb0490833c468d60c6d06c682eac2f560e330699828cc1bd6088106b083bf277d7080104c485ffc56d6256b1c75838cc10e609eb060483bf412820e610440824cc16660d33079985f2c14d60f7304e68362413da0e349c75c200413120d7305e5831ac1b1209cd04f682c841c692b6b8618831b418123d6b86c6831cc1a6617aa92b5c20042ffe3dab1a3583b3418d60a6b0719834cc10e609eb0499830241dfa09411b054d1ae10020989049085ec419e20d8906b983dcc1c660f3305d582ccc171a0ad504404f6ae13122eab06c4835cc1c6608730704828241c622bca9755cf3542f62087316d083b3255572c2b13528990472420b1d078e8d5042f860bc30bc98334c4aca0c931de08361a4e5708010bff87ffc3f6209cd076682f54186a08a1055082bb4157e0c430bf6821e412520f6f07a18c58c5f463c1519308332258571f9b072d890e410b6095b048382b1c1e4e17a7058e85f0c4ee20bc295e5c20041ee60f3305998b00a5b97080104c485ffc3ffe384b0439831cc14e60e7304b9838cc1a660f33065983acc14660d730fd983d2c1b960d2b06b58206c19560beb058d83bf468e6270b06f287f945f16088104cf83314103e0d05058282ba4126208310541836441daa0d890736823d41eea0c0d06fa83bd46f65384b910589c2c1c120a091bc58be2e63e6210a9bc5c5ffc3ffe099f06628207c47e609310418838cc2f660b4b04e5824ac1e56096b0ff58286c1daa0e6d1a3987f941a0a0ae9054183644414a0f75060682bd41dea1fb104008f2441101270b8400835841cc209590440828cc1c660b4b050d8d1cc3fca0d051085c267c198a081e9705c35846c170e6104404982e111e0cad13924a82e182230c89905c5e9c6385220b86d782b14133d2c0b91b18262268170e3105c685eac1a660c731151826241c620e0905c6826a4677a0baa99f9cd294426123f38400828cc1ae620f30440497ce131209a906d48e3ca63e70a311e79831cc12e60d33075983d2c16360b050ff282d8a79e70989070488a8c135238f3850a83624548634729079c2624794a0e090418836224ee735a1044e4edce2f860f2707538216c11b61f9b041d895ce694a0cd09cb9c216c12b61f9b0be3825ec694a39d09b39c5ffc1cce0b0d044b4a9ce18020c9d06b482da415b12c738fff8a9f268e7089d07718208c18460b629839c8a8c1101207384398286c47920e089bd9cf29413520bb104398cece16520e3305f94f6ce1c120e3104404d6ce19260a4316514e6ce10a20e2894d9c327418fa097d05e14face131230b319b189ace1002089d06b983dcc1c660f33048582ccc19d60f5918de8b78a6167080104c482644114a0da90504838241d920c3112e98a4cc12160e3305198b00a72670a5b0bfd4a4ce1002089d077183d64194208810519824cc166608b31221838cc1a660f3306598262c1c160a6b05458326c13560d9905ec83c34106a1fbd051c8333419060eed06094974e10023ed307ac8328464c608809f69c5ffc3ffe090b068582c2c1c660d330799830ac1b960d2b0655821d4181a0b7504418b04a7ea7080104c485ffc3ffe0cf518298e24c12160d0b0585838cc1a660f330519835cc18560d8b06e5834ac19560881043a83034794a0d8904c8822945826088304f4824e260a717ff0fff83a441dd208d904858342c16160e33069983ccc1ae60c2b0695835ac19560875060688a8c100209890fff8362413520e090660838c41aea09750641839b27127080104c4822741eb231bd1a898220413320ca11e528317414120ceb06d48fd226a2709890bff87ffc14660b33071983ccc1396092b079583dcc14560c0d043a8cd8c5827098904c8836a41c120ec9061883b5412e93fe384008227410e60e730719832cc14660f6b07858e68a5bc735c1062e4d78e1aee0dd71f3e8a78e158e0dc7042d82d6c3f361fdb12ba49b8e2f620d889d71c3b8c4f9208e29971c200414660c6b044087ec43faa0acc9c71c22741dc62da91c648304c1ca61fa312b149d8e15de2db906628387a66c73cd506c448d8e13520da906c44b58e1e3a0d6d06644958e18ba0aa306714a58e5d460ee298b1c30041e760cbb042d8256c1bb60e5b1531cc30c19a13263844e828cc15662da9071983acc12160eeb18de83d647f471fbd062e4be8e18020ac706e38216c16b61f9b079d87f6c18820cc905c882342734731bd07ac8236418ba0ee91ae04ba8e774a) (ReplayFast.packedGroup 6 0xc9d0be182f0c1b06098306a18390c19262583076e4a27e1ed60ceb071983ccc10e60f731605883ca763f252306644ac7e41863457051748c7e193a09031db983aba6a3f27c907714947e10022e1f04988a8dc1de209211cbb4b87e10020989044e83b8c721e0b11070188e3c7ede0cf104908a69c14820e4106a08f7bc17b2088b0745838cc19660af304798aada7bdf0b791c778bbbc2f860b03049c85e2c19660df3155b4bbbe13120a75045383a9c14b608db04ed820ec15a20c51056489b8a71df0d7307198262c428e09389fb7c20041dc6274f061882504534e0a210710834845d9e0e3304058262c159609eb04cd8c25c735e0b730479833cc1a660cb307598212c1d160e9b05ec82de4428e0939064882b44107608db075382f0c1f06087906f2829941826086d04518264a735f098906c4824a47a5e0ee505bc82f64645e0c8b0568834cc2fe60b29057689cbc19920f3b042d82b1c1e4e0d1d0be185e4c6381272f860082e4418520c41120c834727a5f0ee31be782f641d160cb3054d8c8bc15a20c91049c8320c182609d3073283852645f0ddb041d8216c11b617c706d383a9c17862d650617839bc138a3fb09be7c22741dc617ff06328385413a60dd319be8304c137a089b077e834cc1bba084b19274bb3e13120d7305f98222c3f160d8905ec824a418ca0b2905bc821e415da0f8305e182a9c68420b5b1e5149d3e1002238f0604821cc18e60e330699828cc1ae6088b0fc58302c1b160bd905bc8851c649e0881072088c3a649f08010500838841a423097049c826241922099105688362410760c65046d821e41d4e0f8305e148e3e100209a904f28205458160d7305b983dcc11e60e33069983ccc1966080b04c58212c16660e8b05ec8851c761e0a01071083484612e0879049c83e0c192227ec9d87c2004110225871187c350412713d0f844e83b8c3f3a17e319ad4e43e13120ee314fb83ab4135a0dad040b8377c2f7e0f2f1efb8ba9c681e367b06f74d03e113a093104d188f5c1b1a0e330435831ac1ed60eb3163d8332c18ba1fdd04424f7de16c23b5719718cd0c1c660baa94fbc2004566e0ef106788248456ee32f704738ed5c44ed32f797bb8ed5c1a5e17b119b2828cc16660e33079982bcc1ee632b697bbc929c1002089d0bff895da56ef0801044e85ffc68ee22771cbb895de120236569cbbc2004534e0d4104d18f9de110a0b4b0465838cc1e660d7304f98aada44ef080107808245c5d4d347784008262416aa08b505b0896dc1e020d1107888239c122e277307b58edcc1c660b030495835d24b6f08011c5b838cc15e60bab165b8220416660f3307b98aade2f6232b784c4836244b0e3ea6965bc2004113a0e5519a14e2de1002089d05198312c66ca0e550ffc8cd0c48d221a6959bc2004113a255704988e8dc4dae0e5506f38cd0c175617ab0719834cc1ae60c7319eb4e8de664e2a3784d188f5c1c660d7306258b02c18120c73069983d2c3ff221a69febc27ac17d60e330659835cc1ce633d796058302247af089d0bff821cc169609eb050d83024110a0a150fee82d8c1b7a0efc936bcc35c122e277304d183dac15d60e33065982d2c129628d78ffc82c1261af336505198950c1c6609a904398302276af213104e283bbc2fde0ae713b98f08466c925578400822742ffe0f351d2b824041a023657874e82e746e4d3a57922b8fe5c155e08e705178b85c68af0cc507174915e100217d10618825045f2e3f9790618d61a5f2f08010473828bc534e0e21071782624198a2aab104b82b44192234970719835cc1b123cfb0be182f0c16060f83164b830bc6e823006964bc31944c0d349784058262c612e32fb071c4c25e4fce089c904bc327414ea0bdb041d8c3ec14b608db048e85fec1c4e0ea70be185e4c6f860b831904822f414520d84970bc2004113a39670500838841a420b211df3838cc10e6080b04c583024102a3cfb0be182c0c187227e78fee8286277cf098906b987e2c18d60f6b078d8b02c18120c73069983bcc7ece0c9104c882b441b120ddb187d824a410b634210be38369c17862d6507c1830bc16f217b89fb3c2624113a0ee31a038fa9c1bba0c8306c48317418260dbd06f68373272cf0801044e83b8c534e0e4106a08b69c1c660d7307b583c6c17362c0b06048f49c18e60d3306c58d01c10720ddd0641830541dca0c5d0609836f4137a0ded05a94b69e10e6098b060482054107129a784008a1a41ec121a784d182c127d4f0c6d06e44ba9e10020ef1067882484714e3ca719938d29a794f0f2f13c3884c2694f17b11e934929e2f6229469c53c2004113a17ff0700826742f3a372787b083bf417660eb30bf54cc9e11ce2e0707734f49e10020989044e83b8c2ffe29471fbe82c0c7e8e0e330519835cc3f160c4b061583c6c11020d890ffc82d0415220d410636837241de609f306f9834cc1e660cb30455837ac11961fab0595824146a8e178d07ba8ceec11ea0a2f0417838bc17ba09f506fa833141d4a0efd190385ef411460c2f06098299418f13f478400836cc16960f6106a08d51c1c5e2d8706628e51c145d35479ac38830c728f09a304424a51e4b0e3e4710a3c2c0c7ef93e47840082624608e0e330519835cc11020d8906a0831b41c720dc90bc5832cc1be530478400836cc13160f6106a0838e24f0f2b4307974ee1e193a0ddb041d8216c11b6388696c3caa1c19a135878708884c24b0f080104c483a441322330090c3c312c1c960e330799821cc1ee63e069543c32741bb6083b1fd88216c11b6082f1c43c5f1c1b4e0ea711544821e13120ee30519824cc16660e33069983ccc14360a6b064d82d8c13a60dd30609826b41b5a0ccc9f03cb02c1c112e07870882b144261260785bc8b70459420a389903cfc0412ca0c549e03c2d8c169a0b8c9a03c22741b1620070fee838e2600f264116b24801e10020c0b06c5838e41a820a189dfdc334c4f812bfb84968e1ec1ada096d193d89bec4d4a1f9b072d8216c12b60ac70bd38b5041639)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3ae3060983a8c81233503077e5fc469a225b113788c38cc18960f1b0ffc8d47c160a2b8905b156c46113a0b4b050d82214160a0b6307b187f743ff20dd33cf053446100217ff0fff83a8c194679e136f087fe41c660873040582d2c1256096b04f587fac120a0a83060c83d0415820d4115ef88a8c58e6207305b983dcc1cda0efd069983ccc1eea0835053583aac1dea2520bc08c3494902158118bcb8b81c181d4811840085ec43f62258721b094b841d460ca325709e7843ff26de10719821cc169609050ff482204534e0b33070483ccc1ee62c0ab6f0c22741dc60aab063583dac1e3666e0bcf0c22741dc60a4b07258252c1a960d330799832cc1d660a6b064d82bac1b5666e18609831741e1a0eed041a8333295c3089d142883b8aa5c308010bff99d841c660a3304458312c1e3608810ffc8d47c3fd20b0507a58232c1a660f3306f58386c17160b630671896f418c60883077e59d8610020b4b2d3082214119a0f4d040c87fa443a20880a1b0c268cd2c20e3305a58869c110a1ff90ff48a69c430d7961856b8b81c163d69618400828cc1ae60881160587fa47ced7e61842d8256c1b0e0f270fe3959862f86256505e15198657f6586106075698610020b4b0442820643fd23621104382202f8c3080104c4828cc1ae60c6b044083624186a09ed06e6561866a824fa0b430c227410e6098b0604824e45816081907b98de4418b94fa18be182f0c5482085b39d082f341e3a0b1d0bc98efeae74317c706d393c841dce6da0bed0c27b41aa233b2b6d0c2e3c4f0e0eb7050f82a7c133e49a0bcd0c285458162a43067152686ad4261a1078f5468614620880b0d0c33bc2f5e093104d183494430e2dff146b55a86123e08013e508248481420f1f1d649130458160c0904988830af943080104c48a69c12820b41205083c7c7592282922608b02c181217b106c48e0a419dd40a1878f833bc2f5e0d25128f53c8659520c9cbb90c2b1c138e0dc7042d8256c16b617c704bd87f6c154e17c32e9082b1441915d21864e827641bb2752194d9822f41db9652187229a4847c06359f06ab5a486a2423587046285e5aa2430cad1c5c9188282432c432d4098504b5825a20a710c32b4717217c5065691886646225e90544568864ae66bc124108da7c2f860bc3042d8350c14f60d871921830041bb22d83061085e4c176a0bf5068e5208618020c9d07938329c10b6095b0be3825ec1f0e324306ec82c6418420edd049a82ed2d7830c01064e829d418820d3530e08216c6d3e52c104538329c14b6095b0543825ec1f0e0bb506ea832f464860dd8b0e0c327414ea0c8706c383c9c176a17b50be183cf4125a0dd4bd60c3cf417055ac186008204413c20c40b960ccb7cb98152c1849698b061e3a0b1d06b68b4a2b98308011d648b02c898254c185048af7c580544c18439825cc1c660eb3078d82c6c699150c1840083dac19d60eeb143d838cc1e660eb30fd8821cc1ee60ab315ef82202d68371411d4f98a041e4e0d1d042d820741e763b1f0768834dc176e087704bb833dc17ee3c7f33c083cdae283564112ba5450617620d88b0a0c7e6c1cb60f5b042d8256c11b60f2719055590618020ed1069b82edc10ee0977067b82fdc15020f89045b8f1fc1e6e08f92420991049f020e76b220c24b412da0b1d053a87fb44cfd4841b7c082a9c9f020b5b073b8371cbf03092d078e5be0614ea2a7ea7c0c3cd456fe377f19df59e0614ea3a9f314083c9c114e0aa7042d8296c16b60c4705238369c18ce0dc7063a83c741a3a092d0ff6839dc19262b7f05498360c2f4a377f06298cb7c164633391b01832dc1e860cd1075a8a1f2b5030ddb041d8216c11b60ea71b4f58a0614ea3b871d4f83c9c114e0aa7042d8296c16b61f9b079d835ec19f60c47052385f1c1b4e0f7b0bfd83d1c184e0f0706e38f9fc18ea460112b9834dc176e0c0107688274417a2097705fb83e24ea024d018562826daea037901123f9c40477fe0c54bc80c25b4125a0c930ff682c72e2030a750676839dc48fe0d8315dc82adc126209a310c38b7fc57fd460196df83004152617a505b68360c12da0b931cbf83b4413a20bd1069b82edc10ee0977067b82fdc1e6e0e7710ff8315457720ab704988268c430e2dff15ff8effe12ca09b695ffc5f641d720ce90ffc83c125bff0b4b07a5838cc1a660d7306398f81a43ff0d15064e8234419a22b7f1bbf8a3fc1e860e79143e834e4126a0ab5055e83b7251ff17d9065b83ae41ef20ce911bf4ddfe113a08fd057e8317256ff287b0fd88817a46ff08d904db8cce4198a09a3055b4e5fe19923541040e8d53465853e7f86008224411a1367f84b68c6fa4cff0c93193f8369a54ff369f193fc216c1db6279c9e3fc384419a12c7f876d8376c4f39247f853a8245410a621c306768216c1e8e369f052d8229a777f0c9d045e83c62677f3fe31fa948efe6a8221bf06684b6fe19260d430ff682032737f0c0107608d48a637f1fed0649486fe1bb6085b1b4f4bafe2ffe1fff05bf85fe417ad2abf8bff8237c2ff20f569e5fc5ffc1b9e17f9042b492fe2ffe0e670bfc8225a617f295f139f898fa7e7f089d07718e67c18b9273f844e87f543f622951143d8e9ec1eaa0b55062e83c3418c6359104e6484fe1c660cb306b9839cc57bd263f84008227465be0881046a8a5442faa33df0719835cc1ed60f1b062e8d47c57be0973075982c6c55bd2bdf95518262267bf0989044e821cc143622a31e6a836241ee60cf3079983acc19d60e9b062e8d47c55bf317d17d04cb7e146629c316a18f92259bf098915af88a8c79aa0d8906b982dcc54460e3306998242c1c16395e95afc21cc1ce624230719832cc14160f0b1cafc366416b1295f84008262450be277307b5833ac1dd6287b071983ccc1d6617b1043983dcc1566307306c44a17e4ee61fb1143d4817e10020f6b067583bac1c660f330759821cc1ee60ab316058f6ca6b3f0ac71cb98271a733f1fa30fde8304c1eb20b5906518800a6d3f17c706d38b522753f) (ReplayFast.packedGroup 6 0xd33079982dcc11361ff306c48304c1bda4308adb4c22741dc617ff050a8b02c11c60b73067983bf4177a0d330759829ac1d360dcd060983bb4a7916969844e83b8c2ffe17b10fd89fcc4136e746914a082dcc19e63ac9069983acc12c60efd04de85e6c1d360c1311df829dc1dda0b530432829949b5174698400836a418da0e0914d3839041b920925045283a14116e17fb048c8296c1cf60dd8a7d4c22741dc60f6b078d82e6c18ba351f060988efc14ee0eed042182d4c10ca0a6504db936a6196e0b9904ec82e1475460a7abcd4c26241dc668a90bd887ec4fe626ca916058362418da52a9071983c6c9d62351f0bd59cac41a660aa5070d8d6ec182552a9843982eac1c12178d056a8a69ad9530d730679838cc1d660bab050d83a6c95625070b454c20041312089d36b8824c418620e31055b98f242f460c630431826dc9c520f1b044d8326c1d360e33069983ccc1d66087305d585fcc16660ceb06798220418ba2c0b06c48335414120e21321482ca415da0d4d068e87eb413194e298400826241dc6351f0609821b4a79267c93014838cc14660d7305f98220458160d8904f683944165264298432831941f0a0cb70ffd82e6410b60a7b04ec580a6113a17ff04f58286c13360ce304c9837741df967c9849283294116e091906ec8321472660e7aa9e4c8efc14ed63c9840085ffc3ffe44712c64829dcb502614135a082b44534e0c9105909eb246a3e0b63050d8386c12360e33069983ccc18560c6b0695832ace9917ac98bff87ffc1e36089b054d838cc1a660cb3049583cac14d60e2b3a64c3034139a0875064682a3412e958c984c49f1841c660a1b05b1828546a3e0a09044d83a6c534e0d330759830d414d60cf306e6827b41b114b49b4a485ea410d20d95066483cec1976085b04ad829ec1e4e0e5b0fe385f0cb5825d20b4a4d0484af125ac1070887e6c18b60e5b07ad8216c14b6095b046d8241c158e0a2707938331c164e0cbb0bd38209c2f860bc316b293cc49e420c9d19219812414ba08c3066982b4c1a3a0c5505148870ac0930a7505c18d5f42f260c55068e832a46e915789b2909dc849c424d0921b882d5c13ae0c370bcb83b5c3f9a5d88bec4d74842f855d89877185ffcb022437106cb87e5c11ae17d7053382b5c1dae60713e8482a8c11464ae12c448ff5cc5120c09160582dcc19e63ac9069983acc1dfa0a6b074d99222c5130ee30bff821cc89820e33077e831ac1e366489841a8304c1dda0dccac44c20041dc60c31071883a346c4209cd0535839ac6e220d330799896ec16e6089b0ff9837c4534e0e211f208304c13da4309873282ca2fa135b713a04911c4fc114d09849694b041e3a0b1d042d835b41b0e0f270be182f0c6ed2256512c1904c2fc1308010618838c4f8c20e33050d82d8c142a351f05048226c1d3629a70590834cc1d660a6b06798373413da3e40ba04c22741dc617ff06318218c1aae0ac517818b7249e620ed70498830c41c6209573278838cc10e609eb050d8266cabe20cf31d6483acc1cc60efd06ee83a6c182676f1043682494132555f184008b02c7c820a090494827b4534e0e21066482694ede2089b069985fcc9ee20b28bb78c22741dc617ff1a8f8304c19c60a93043683bf41bba0c9304c982d94194a0c55052b82c1c123230c0b278c200414660d7305f98220458163e410494827b41ca20cc90594826949ee308650632831541cae0b0705cc8cf22b6e36d71076b8355c158a2f0316e493cc286e335870562827148cc16d71844e83b8c7fae6c7106318218cece20e3306b983dac1e362c0b062e8304c18120cd504368fff418e57671844e83b8c2ffe087305d583024581679a1067983bf41d6617dd074d8a8442f196c71a23883024142a2c0b152182d8a88e3087304b9838cc1d660f1b058d941c66a3e0b62b038c36c4d4a2080104c48ac7cf2c258111ac38355c12ae2f0316e485ec43f624f31076b9fcc4eba250b1395892ac49d620e3306d9821cc15e60a1b05b1828546a3e0e09074d83d841c820eb31f53833cc1b114eb184008262414660d7304408362415aa0c6d0bc652ac6169a58b0b958c200413120bab0fd5838cc1e660a3306b9827cc11020d89160582a447d4d58b185c68363419aa086d2570542c6154608a3257092cc2fe6308f10678830c466354f318496904c45ac55731844e83b8c1ed60f1b062e83c8c18254b3184c4822741dc66e310719835cc1ed60f1b05cd836246a3e0ac90664904c41dae0aa30451831741826084331e8504c6125a0f1d155c82c72dc63080104c4836cc10e60af304f58286c98620d891605838241ec20e411f53837241dae1fad2fc0530c6113a0ee30bff82dcc1ee60cf3069983ccc1d660a6b0bcd83aac1d36351f1d7182f741dfa083504de98f44182608a3078683b5c199a092d057682c72c7a30a53077682d4c10ca0a6510fe8395aeba30989044e83b8c2ffe09250bf287f9415ca4cd1074998b441b120d7305b9833cc1c660d330759827ac1436179b074d8be8418260a6305ee90242c5a30ac904528332414ae0d6511de533461002098929a882d8c14360e1b058d838cc1a660eb30519835cc2f5609730440836241c120ac904e482d041992178d06b283b5c18aa2d03296054d4613120ee306318218c8aa20e3306b983c6c1b120aa5060951546100217ff06d9821cc175609eb050d8382419c60f6105a083bf414823c0704ee8ea041dae09d913c494b02d4a379612c08826241dc617b10fd89da44b3220c6304319c144c0a20b2507928362418260cf3075983a6ae0a30ea3065192b82c0a30989044e83b8cbb220e3306b98312c1ed60f1b06c487fe418ba351f060982c141e060a6d04658dc9413255d918400836cc16960b05044287fe4430e0d4107b056646b5227a9104d19bc4416960a1b058282d8c3ff2351f183e8392aed23080104c4820c414623300bd48de044fe215a9184c483b8c2ffe1fe5057282c941e4a0d8906b982dcc19e60e33069983acc13d60a1b0bcd83a6c16c6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc91041482f24a80a0bef1af28f39413160e3307b58ddfa824b0801060087ffca8f20c81052097c6417225499043782b4411f20ddb05ed85f6c1076085b052d8256c11b60efb0be38369c2ff60e2707c383a9c5aca17c306b7895946f860bcd100a9af1411020a9906ac833a415d20bef04d282ac4a8096bc5855983acc1dd67504a9e2c200418020989044e832743ffe0a75053094d14b7320caf2a3c839841ac20c812f8c82e4411025499043782b4412660b33055983e0c11f20ddb05ed85f6c10765a81069983ccc1d66085b052d8256c11b60cbf042583dcc1dd617c706d38389c1f0e0ea706c48b5942f860d6f06328354410f20e99062e827746afa0edd05c1839f42f260bb504108c842a68b3365055983acc1dd60e2d13b98cb7a9a8b1fff28a2832bc54160d0f046296e641c5a30bf05309b262a28b0c01072c9891419020ae135dc5b9161e760cbb055d8216c12b608db079387f1c3f4e4a458be193c8417855245853a8b1fac48b0f450fff951141a1e440505088ce24f009544584008300413121fff30829e0141252728507308358411025579051982cccbe320e330799821bc15e6098b07b9823e44b0e2c0b06c49a014114a4905042d8391c2f8e088d24c2957e42f860b03049c8256465bd4985860087ffc179a1fcd0bf88f6a41d7e0dc905c383e1c13aa1fad052d8256c128e17db1e9482932e50b0c010fff955e4be32680524828216c1c8e17c704469ec14179a1fcd1ed483afc170e0f8704ea8296c12b60947071385f6c194e0ad10be182f046f860e4cbd82d430418021fff2abc82904be32086f047c9a014920a085b2afc9d41617861fff0be38369c5aca0d6f1bbf90812920b0c0106ed8361c93f16105853a89a942fc21f9b072d83d6c10b6095b046d83b6c1bb60f270bd38209c2f860bc3279089e72840b0801122189acc7fc6088116058e542a80b09853abc83612880b0d1512425e01662c60cc8ac02c331418896805864e833441bb6083b2d408216c11b60e8707538d0a29ff30c9d36fc8f3ec17860e7d344c83124122653f904968ec62a7f30cd106ed8c82410b60bf53f8c5b7e6180251f90be1957e6194e0ea704ad8236c1f0e083b24fcc2ed43f820ad0a8fcc3004193a0a7506688376c17b617db0fed820ec10b60a5b04ad82d6c11b60efb0ffd8231c2f8e0da707bd85fec1c4e0c0707c383c1c1b8e0ea70bda82ed417860cad045687f041e7a0c21041083b741c8629b3053e9ade4184a0e25048982ae417056b79af8c8d6cc6f86357d302485e4c1a2a0d1d1908822a4ff317579866283012aaf30c010fff951e41cbe0c4904a48244c16263f7d293c824b4f2320c413b3c8ec842f697679869a833441bb61fdb042d82d6c118e0dc7070e82c72a4f3354105e1833441bb67fb919048216c17ea3248aa3cc7ffca9b2097f07bf8285c16ee0f4f052f87f7c1b7e6bb906575fee6193a0a7505ed85f6c14b6095b054383e1c176a0f3d06ea5aee66a8217c305e182c0ce9b20a21201c99c64159223bf0fff832fc74821fff051d83bec3ff60e07072385f1c1a4e0da7044693c845aca086f147e835bc11f272b906685eae61002089d04f483ba4644172b986008327417b617db0fed8296c12b60b5b0fdd85fec150e09470713834ec180e0f8706a38269c1e0e3bbf1be189594179a493905da839f43f420861046182b4cba720c551530828a42f92094d078482ab2ba7308952a9c82014148a3d48aa9cc3314178a0dc5060282ab41d620984a49cc32743ffe0a75079e83b741baa357d075e8a6cc14860f2d0fc682cb4109a0d0f19088231419226c393e1c83454ff317c39862a8361478f96c398fff836c41ae2783905f7833141b09783985748349412726f1904c5826a418ca7da0a01cc327414ea30a9066888efc1bb60bdb0bed87f6c770e085b052d8256c16b60adb06dd83bec2f8e0d2706d387eec2ff60a8707138301c1f0e0f0712b28b594777e37c3316c82ed41e7a0edd06ea8d5f453660f2d05968213418c20f2904b883154180a09850fe258b6618020c9d073e87e8411860ad305545d36671020c00aa6cc3004193a2bfb37ac831043f360c5b30a08216c14b60f2730e08261c68516f59864e833441bb60bdb0bed87f6c10763b872d408216c14b6095b05ad8236c15b60efb0ffd8231c2f8e0d2706d387eec2ff60e27060383e1c1e0e0dc7075385f0c17863bbf1be18b5944aca28fd0656822b484b20b891641822a419a608c314d988ea284b30c01064e829d4ce323749068e828a42f261fc9064982e0c15a60f3d062a82ed43f4208613fccd3e64198a0c0504c253e663f8a0805052255e663ffe0d7f12e0839a46a815b99864e87ffc1cb20c0326cc8237415ee0d7f0feb839a4463d4d998fff90664ed3217b706278397c1eae0e690708833447f620ac5070f506663ffe0b4f05df8375c1cd235e2bb4cc7ffc82320f77046782f5c1c225c9906ca82ea43f520cc9079d95fa419755c998fff9b26642620ac5064f5d26676420bb4aa4cc2f0c1e4e085b079d8a07419916899864e839f419a20ddb2d408216cfe330e87059a57c66770e20acb78ccd404ed220d7307199a182ce330a75066483cec19760abb042d8256c11b60edb06ed83c9c3f8e1fa7056885f0c17864f210628514663f422f68bc8cc7e6c1eb6085b046d8361c1e4e08272b305046618020c9d3d0c835a416d208570734838444e020ed8bd0cc300496920ed104e88374417a20967069b82edc10ee0977067b82fdc1f120a4905cb839a41c2240190462835141c6e0cad15bc50066ee424fe9061693404d7d14fe9871b9dfa6195a2824abf4c216c12b60a7b079387f1cfb116be9bb74839dc125a0f1d058e825b4fdd21fed066982f0c114e0ca707538848c14b6095b046d8276c12f6083b06ec881f415a17ee99c918b60c19263bc107935dba61002098907719e6a416460aa304518268c95c20ab727d4838cc10e60af304f58286cd2d25b6906048282418620e3107468a69c16420e2104e6829ac1cd6) (ReplayFast.packedGroup 6 0x718d0fcb576362fce087738c68235aeb1b798d04888299c12ce718cbcc6d46341d2e0bf7061b9c6361cd26294a8c6db2d41b2e0b9705ab8275c2fae0e6707a299c3414ae6e452d4a9ca342f52086906645ca36c51a0bcd2b0658a36ee1a1797061683274a41a0ed72efa93cc49d6a17c305e185e9c14c2098304ad943043f8e377f208a83b741ef20943072b5dc361ee2547535fa59c363fb208f9230683aa4e21a0bcd3e8685e5c921a5475275a5f43658161ff104f882fc41ae67d1507198ddfc121608d9077489aca921b17cd076b5c436ac1a440d3086cb02c1ee60f330599833acc8ca377f24ea55836941a092d076b51836e7ea0ed7260682f34941b0cad0bcb94836ef2a620db23282acc65be0eb307758ddfa981b65f5240685f34ef2a440d8bcb951d45e8676b528905203614c217cd3b5a9afd4c8ca0a33059982acc1c660f3307599f252cfeb0b8905b6828a451823922b5fac5e5c5e865120b9fad05d4179a65f5275a830b4e8e95df5879382a9c10b60b5b06e394b02cbeb0c01078a82a541b2a17a90434833241e7608bb065d82aec10b60a5b04ad8236c2f760bfb06c38289c1e4e080705938396c13f61fc70fd385f0c17862d4916b282c0c6f862565072b8a3f414c261753bba8255ca80a0a8504e083014188209a106d096012eeeb0ae906929b5d46efe08d935f28242c16160c65071983ccc1e360ecb1a8f83852daeb0f6b0675838cc1e66090b04c582b2c19360d59061c8d47c17720e14b0bad06d418014175bc3a8ddfc1ed60eeb0496838cc1d66087305599a9d414c26eb4b53adb1d41b2a0a6923da85e5c12ae0a09222a83822d8eb4eb528609d1d62f2e547596cc8f0e417122438bc3adfad47fc60d5714b18255c198a092d079a91ed458564eb51e1c85e5c141217b124f251ed618020a95053485ea410d217970664838241e760cbb0be88216c12b617bb05fd8361c144e0f270fe385f0c178637c312b283614836b0dc11ddf5fad614c2092d375ad4ad49d6b4d093b5ac2b1c138e0dc7042d8256c16b617c707c382a9cacc152b58bd4821a419920f3b3f30832ead96b0c01073498e54c52a0ed104e882f44176e0977067b93fa4168a7f9527f292b54156e5735279acddfc185a50c0ab9ac2274185a49d5241a944d4e86a69350439831cc12e60e33069983acc1ed60f1b060582c6c6a3e3ae30671828f47e7d693585048200465be2c02a89adde5410027435046c82d6411f208b72d4a82c7415da72350719821cc14120ca124325c8d610020a330555831ac11020f0d065082a8415997435848583c2c1c660cb30519835cc1ce64c14a41ac2004140263d52fea900d61216213f078557f5611b20b59060a96f5465be2bdf166f8318c44855bd5844e825cc1d662b5f058d8d352c7ab0801067483ba4118208b7070483a94484609b7065b8331412ca3403064252756113a0a15040a8b02cf3420d7307b9838cc1e66090b050d833ac11b20f590471828f47f454ad5b8aa9935414620c2d040094d5465be50c13f0a82204102a3950b26ac30b45bfe21870ffc94d541c1217e516059e684120a0d7307b9833cc1d460de9071983ccc1d66080b0485881cc19d60e9b1f9f54d56113a0ee30439825cc1c660eb307b583c6c1636351f199e8eb8c19c60c130fd188042e2ab080104c48ddfc1ed60ceb057583bac1c660f33065983acc10e60b4b07b98252c15662c0b0ffc9e15488aa0e0906b183c14160a0de905929450411014455857896792f0ab0c2d143d5615614ea17c305e185e4c9d2a0ced308a8369aff2b0bcd2bca824b41cee7795a86090a52af2b6465051982ccc1566092d071983ccc1d667c95073b58e5610920e491f3f8376c17b61fdb041d96a04770e085b052d82d6c11b608c706d38389c1b8e0ea70be182f0cad2a4e95878e893041639569584968dd241a3a1793190456a56158e0dc7042d82d6c154e54a4b14acf3ec892942959bbf9cb02f92b0a1b064d83bacb7c94c95878e82c74103a1fed1e2051256bdca26a50bf082b843f360c5b072d83d6cc282085b052d8256c11b60ddb05138331c197617a7041392914862a0cc91ba489cbc11a1431585c494912fa2b0f6b0675838cc1e66087307b98b02c10114515a8608ddfaf22b0a75078e82c742f260ced19a09845610b60b46a08accb7cfc2b089d2a0a8b02c982a08730739825cc1c660cb3075983c6c1e160b1b1a8f83d6475c623a1067187ef4ae614c15aa6082002e82b2c03050455056113a0d730679838cc1d66090b050d83a6c1eb23ae317d08d47c3f7a3861067153f96c8ca0ab3075983bac8fcb0c2d1bbf8cb7ab7cb377f1c715af9613120ae906928e73460b2090b06858910c54460e3306998362411160d8b04c8896f2b3cb0801144f9468293cb09891ff18facc1dd222a317d482362bdcb0c012a6c93b9619024ff8bb72c5ffc3ffe097f06bf82dfc1efe0a17070b82ddc1eee0f4f052f87f7c1b7e0bd73dd283aa41e2a0a9506ca831a417521fa90687833241e7608bb065d82aecdc8a085b052d8256c11b6086f053d82fec1b0e0a2707938201c164e0e5b04fd87f1c3f4e08c50be182f0c5a922d651be1835bc51fa0b7923d2832bc4d4a256505e6911946efe0f6b0775838cc1d660873048582accc8ca0a09070489af41b6217d105f7836141d0a0ce906028356419320c44b232cb82c1001446584009c1941cc20d612432ccb7c11017065864e87ffc7d7a3fe3050483824193e0db10be883114ea420d84a3d2cd294ba417ba58fff9351417120ac936d290e94118a0d0ea1d2c7ffc54160f4506575b69618021fff053a9b2941a1e2a0b0508951e419020b9105988e6b415a20ddb05ed85f6c1076085b052d8256c11b60e8706d383d1c1f0e0ea70be18d2841e5a2889190885e4c1ed96ca5a9e291294105a30beaa52c5f1c1b4e4a44a252c7ffcb7320caf209285f844d4a1f9b072d8356c1eb6085b04ad82d6c11b60ddb0bdd82fec144e0f270bd3837ec104e17c3252282c0c6f863bbf0437823e411a2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe0d3c9652df62ffe417d041b828dc18660e0d0656951d4975a17c70fe38216c12b60e3b0563832ec163a2f4319188d7a41511417d8bff82434e4fa0bff0508832b462624a7d132c8ed044b722705078e529f61d8a3658b93ec30cc195a547d068a822541d8a0dc5220282e245bb1547d932c83c74142234311da08fea44e0a0cc8b83ec5ffc3ffe0b7f047f8385c1eee0e5f041f82efc17ae0d0f06349b6f462020da70bd38216c12b60ddb072d89b041a1a0cd0b6dec3434edca0a111a90556f62ffe1fff05a29bcf410aa1795205e98af41afe0b7f047f83ddc119e0e5f041f82efc17ae0ba90fd4833241976095b0fe383434688276e4b15ec5ffc1cd217a9043482e5c10ae0f57066b8375c3fae0837051b833241976095b0fe383834975940bd8fff8399c1cd20e16b79ec30042ffe1fff329e8360417020f4904648399c1c2e0b17044b8265c6ce624bf2e9ecf9fc18660ddb042d85f1c9759653d840085ffc3ffe723d058083c0414ce096705b38279c17ce0c17050b8345c1e2e0a970bfc830cc161a758d1a209deb4a259723d8bff87ffcdbba097f06bf82dfc1efe08ff05bb83ddc1e9e08cf052f8397c3fbe083f06df82efc17ae2ebf068693f94185a1fff286091f946efe0c9f1f5e9f854198a08f907bc821bc1ade0ea504b29fbb4d8996ddd8bff94774169e17df063f8375c18660b0d0bfc8d78a93bb26a51a209dad2a3bb0c01064e85ffc92ba0a5504aa835543f6e0c77052782e7c3f3e0bdf051f838fc1a7e0f3f045f8335c18660b0d0bfc93f94f1ba0bcd04969de5413bd78ddbdae82df4adda09df0616917b465be50c1068f827bcfc2a0cc5047c83de43f5e531d04b75ed76136a0d8707c38216c12b60f3b06d38271c194e0f1d058e93cc4b0aa4c9505e185f0c2f260cd305c48e48a92bb17ff38ce820941b6e17b70fc78313c2f3e0c5f06af82d7c11be0adf076f8312412920b1307ab8aafc18660b0d3a2e82f34125a520d042f5d176973a4fe536ce9a6744d4a17e10fcd8316c1eb6085b052d8236c158e0f2706638209c163a17c3070e832741c860edd04c194912973b4fe536ce82f0c1e4e085b0fcd85f1cf3396d9d85be8d1042f8e085b22f68241c4ec5799d93528d104d33b0c012772955e2e33b17ff2a8e825a4126e0b3704278393c1a9e0acf07678373c2f9e1fcf042b8f2fc18660b0d27f298272c53b0a7505a382b1c19da0f1cb64ec2dec158e0ab90fc89e452c93b489d066182d0c1d7217a50649522761b860a7906c18fcf2c13b0c2d290685e3ca182094f23f28ddfc8bda7e1506c7823e41ef20cc507478263ca63b0ea504b283154120e0887042d8236c178e52c0aa8ec5ffcc83a0ed1069b82edc10ee0977067b82bdc13ee0bf70bfb82e5c18660b0d0bfc9ce3416fa0c2d196f991948bda50c104db82adcfc2a4bad0662823e41ef217c7045b957b4196d641d8bff947b41b2e1f9705ab8235c13ae17d70feb820dc186e0a37061993f949e6a45ed04ab83834185a32df06ab94304198a7e1506bc823e41ef24bad052b8395c2f8e55ed8752825947a0545ed8400830b47306610d29aa982b4e82951ed848699bb43f2a7eed988085e9c12b60e5b13528dd02addb0a2d290659bb61e6a5aed061698bb2b5db17ff06678273c179e17f93c9658bb6f2da0a61227687f0c1bee0cdf059f829fc1dfe620ca276c5ffc91da08f731b683bda91db17ff207682bfc2ff25798a076c5ffcd6da4f6d31b6824fa9edb17ff323282acc1d660eeb39b698db41ebd6b6d8bff98db410fd736db6b690db4c6db17f927d650db62ffe0dff067f8cb7adadb17ff05be8f43c8ada0cff1bbf515b62ff2726cbcb6c5ffc98da0b7d20b685fe41bfe0ef72736505b62ffe426d1e87919b49cdb0f5f049f821fc19fe4514a336dc9b419be0b3f053f83bfc8a29726db9c695e64ef5a26a4a136c5ffc11ee0ef706fb9ce3298db4dcd0bfc9e1b411ee0df73c965e1b690da0c3f059f9e4b290db606d0fe1827fcf259606dbd969ceb4ef5a26a52bcc93eb64c824bacbbd6c7e6c1eb6085b046d83c9c104e25c125d6cd104e71973ad864e8248c1a460cdf053f83bfc12ba72ad05709433493aa60ad060f820041b3e0cc52b5683de448460e0904608236412160e3306b98af7aad5b08ef3716825941b620cd107c28ea8c1bb572ad860092754a19a0a4106208316c14b60c7b04039fcb411de60ad060f8367cdc5a09650662836c41f0960ad851894d541c117f2d86dc8908c14b20a0906cf836c4108a0d1505225ecb610020a210500994b4865a0cdf077f984b2865b5d2d04af9e4b2ba5b0c0130968280ce71a604d1a20594b63f7e0a7f3c96dce34b25b344104138236c1eb6512d935289902c25b08012616826641942462cb716d27541412535521e6823e47fc5462da4ea8282410e60973071983acc1e360b1b1a8f8eb8c19c608632b98530b6c85a49d53c16960b2c85b08f91ff198f32f05b53551ca8560b6a1821fb1208a82824182a08730639839cc12e60e330699832cc1d660f1b060583c2c16362fa105ac8338c1e460e18b1e6c23e47d6543cd8477829bc1b3e634d060f53736100217ff06ff83bdc1ebe093f043f833fc93aa60cd2e66828041d3e743507ac82d64615a0d79047c8305416de0c6f04b29c3343fde535511f9838241c660e051264573362ffe0e9f2866900d42ffe544d07ac82d6411f20f7906f492d32e19b0ea53ea65433690ca0800b066dc534ba9a0e090bff83a7c2ffe50c1208a8f3541af208f907bc9da44969b0c6f05b787fbcc69b0ea504b29f536198a6c4caea6c227410e609731211838cc1d660a0b078d82c6c1b321fbd1d715c5361002089d0bff82a6413320ca105b78a1ec14120e9f067c8259418ba0e7329aa832cc3fde0f0b06628c6f418de0ea53626c3154640e3bbb0483551362ffe0d79077c833e411b20f59063782dbc1d327ab8b026c5f1c104e085b046d8376c1eb62a62bbc6c3cec1576085b046d82b1c3f4e0f1d1b3f82c72e71b5d8d3ac683d9c1a6e) (ReplayFast.packedGroup 6 0xbc906e382d6c3fb60b50bea9c38ec158e3230b6a9c5ffc1e1e400306fc9530acaa717ff04fb9dc4c172d59538bff9014cee265e5307879000c1bf26022bf29c2434aa255e53bd29838ec1a76085b04ad8271c121a62c0bd29c29d488a626c13d8983a241e760f3104588216c1db60ddb04869c84c16a20ef906285114e3f360e5b042d8256c158e0cbb0bd3824349e6140538bff820dca7267d93070690a4c1426489306b699a4c8b263c391a209f90cf62553938bcb9a90c17f26022bec9c383485260a132449835b4cd26419322c9c7e6c1cb6085b04ad82b1c19760b1d060e8332283273c3907449ec4c189a0f3b0fda8216c1b0d6693871d834ec10b6095b19a08f00a95270edb071d83aecb9fa0e88a149d224c12da0c9306d385e9c3f4e085b04ad8236c1c760e5b055d93c4a91270f1d05638271c10b6095b0fcd83cec1a764f139e1c9ec4aee2717f905869544ace2724bf1b399544af62732bd060056c4e17120e1d1c918231c16da085b056383c72fa2717ff0fff82bfc1afe0b0d0feb5544e193a17ff0fff9c84c16ba0f5d046e82c5c15ee0aff06bf87f5c18660e6912e083c9c10b61f9b314183abcab7a0b0f13608d502e4271fff3bf182154817a5013047f83ddc119e0e5f041f82efc17ae57633b728b1f417521fa920a15404e2ffe0e6937be8335c106e0a3731419a90aefc74fa32bb19a18c92c67d6306199e78c87c60c4f0fcf9d60c125d43e3a6f19578c18ee49e3066b5378e166e49e3042b5578eeb064283079b9278af3c70b4f0bef9d60c115d49e386009238cc9c6084104c0832b4142276e33fc19608aedc75d63068a822541d8a0dc51be0898e4158e09c706e38216c12b60b5b051d834ec3fb60ad105e48f582c9c70c01064e9dfa412aa0d553bfe5238ea6c666032ade82cbcc52a344104138236c1eb626a533b155d8ee4865462b3b1da18c92c67d633301830ccab7a0b2f21b154d8e151e55bd0ffb50d8e6a42699cbeb1de58c18015d63860083dc4a8c6686324b1830cce2c6796386c082e04eb060ce6a4b1c5ffc88c57163860083274f0c60c01064e9b10c195a57fd3411833241ad20b6907b483a041aba0f3b23d192c8c10b64cfd3bc6830ec16f60bfb28318c2f2a8c71fff04679c1f288c70dcf3d915e18e12aa0d5516b05a18e193a0cdd056e9360aa0c70c01064e835a41ed208e906569508a9f4763a30ff3831dc117e54c2a3d1c29d419920f3b042d83b6c1bb60c51056858e8e180217ff0fff9468c1b020f4904648399c1c2e089704cb821241c923e7f06199bb0aa34717ff22519d28cdd464723041b5ba8e193a17ff265182b741e2608930bfb8397412ba0e13068982ffc1c220c033651829d4b3056ca385628367a9947628336215d28e3ffe08ff07bb9530a89471fff18809490c1b4e17a7042d8256c1bb60e5b3b9183ddc119e257305eb5dc8e2ffe0c3304fb9530a8e470a3731415ec8e2ffe0bff069f9200a964758233311833241e7608bb055d8216c14b608db06ed82dec120e0ac7079382bec164e1fa7058e89ce4c93a08d127118370c19a608c2a711c360c197228c106495988e3f220ba5055c82dec1ef608fb042d8296c19b608c7068383b1c114e0927241182c72a8470ea5075c8321419626c9cac11c2e248f056823abfe8cbe290473749070e82e9451816023864e85ffc3ffe47c307ae82c5c15fe0d7f3ee187f5a8f870c010bff87ffcbb8654c307c083ddc13ee0b973ee1c30ccec855dc3860085ffc3ffe0d8105c0822441e9208c907338385c112e08490724902f46ce60c3304689bb0e1bb60bdb0fed820ec10b60a5b05ad8236c118e17c706d38389c1b8e0ea71b3089ce4948a17c316a495a52a9870f350bff87ffc8e860b7f0467820fc17ae5643068683844172a085518808fec42f4e095b072d895ca8e8717ff2ea18215462020c3306d3820dc10b60e1104868a902ba8717ff3aa1834fcbc857543b2a183834c505654386008327412aa0d55066b82c341cd20c0307089d26282870cc93f21ca2f43f8d5e43841b839a4121a6c42bb21c2434c50556438bff87ffc16fe0bd7068696e62d48755bd062b5290eab7a3742b921c7ffcb88552438bff87ffc17fe0c33047f5710eab7a0caeb621c5ffc112e09f706e7820dc9006404307089c10c10062f7cb821c33442ffe38d1074f5010e2ffe39c2bfc1dde0c151e55bd143087fdaef07758305d7964b4c5294783864e85ffcf5060cdd056e8397412ba0e13068982ffc146e658326c1c2ebceb0755bd26fe943f2cb070a7507088300cb3072a41042d87e6c1c0e0c4705238349c18ea3541066882f6c14b63f0113808389c48617a838bff9720c10ae0cd7041b90a0cc5070f352dcc50a0e18ae55bd30015720efa060b1d05638271c1b8e085b04ad82d6c3f3617c704bd83e1c3fb6670322019dc0c800655bd054792772ee074603132c9980ace070c01064e9cc0c12aa0d550708836d2e60717ff12b98373c18062a72be81c5ffca2060dcf069f9200c78fe0ddb0fed8216c16b60f0706e39bff41e395103a6019a80c8c06760313208dd0468822108bb01c9a9455ca2aaab301d43f4101d46038547956f4d0061ff6b501c3004193a7c0306b482da41c22397cbe01cd67c1e3a22f919f95300e88060e111ba08300c421144038597956f41c1e6803850897ff2900717ff04d79000cc00779fd287e5000e2ffe55bd04d757ff67f523430b7feccd0419523b78bbfec28445ac157fd92b094ff41a764cfd04ad82c1c138e67f5078e54ff664620e8906e382f2416b61fdb0568537f6f3fa0f1304498265c2fee777cbcfec5ffcc3fa0f4904648399cba7a0896b0fec5ffcadfa31010619827dc106e3bc31ba055bf6e5fa42fd0bdb831241eae44051d9c8b6e2e5fb0d7706eb899647cf942fdb47e82e5ceef95cfd853a8e6fc73654cfd871d834ec10b6095b079d8369c138e4c94b47edddf42ffe4fe904fb543f6121e0a0f07078359c1c6e777cb7bec29a41cd21796bbbec5ffc96fa0f0f064785e5c1866))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x629d0593832ec2f4e082706449e45414264c9504e08d1041d8608c3052e839f41baa09b4b439c327415120e3b069d82cec99fa6693042d8256c16b60a130be38349c138e0ca704239e45468823da90761839f4118543b3ab1994f4c9b6631fd0664536ce18020f3b065d8216c12b60e3b06c387f1c1d1234411ed487ed43f423e68bf59c2e24f66656333ea98216c3f360e870be38300468827cb307448c8c4166209c7228c83102f9670c01064e829d412760d3b059d933f414b6095b05ad8389c138e0ca7042383c74163a3da9196082db43f420b3506698297417060ec2bd99d38cc10b61f9b0be38327414ea3c390544824ec1a760b3b267e8296c12b60b5b07138271c194e0847078e82c74b6260b6d06698d1043f6a7ac10761538ce1c760ac71351558ce1802090904d083834193a0a7539098325413f23c390fcd8316c1cb60f5b29e98216c14b6095b046d82e2495260d8705638289c1e4e0987065d85e9c104e32c105b682c74992a0cd31a2083b0c17060a5d079e82cd4136953d38fcd8afa41cb543d38bff9dc4c18fe6d533f2982c54192a0ef9067c837e4121a0a1127a992b4c14ea6ad3066483cec10b60edb06ed838ec1d127ad3062882d42f5a70c0105e082d42d5a717ff13c852b4e180217ff053a82a241c76093b069d99a4c10b60a5b04ad8276c2ff617db04e383c7417260b510628832042f820bc106c28ba0c1d3d4f53b5a9834ec12b617db04e383c7418520b50b5a9c3a246462) (ReplayFast.packedGroup 3 0x7bf3048695d8af7e760230fff933cc11fd4bf38fff977cc1afe08ff175f9808caec55df3b3899954c99e66ef32b7982654aa267d1330f9947cc2f2e32432521547ce1ee24f72b0f9c5ffcee260dcf046f903cadde717ff069f9dc4c19ad56f38bff94bcc10ae0f5706eb87f5c106e5d7329c954bce2ffe771306e78237c15fe58f33279533ce2ffe0bff3b89828dac9e717ff21e994e4c106d58f38bff83dc49ee6771305ff8373c87a540f384869c84c3f2a099521e953dce2ffe085707ab8335c1bae1fd7041b828dc18665d7304ca85f14aa26777d1ba1575ceb2a60e0d390982be413f27eb321d99a1cc18020c9d053a8f0e43f360c5b072d83d6c10b60a5b04ad8236c1c760c8706c382b1c1e4e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1f9517488bafc97e60e592ade9d02c195a1796ba05c5ffc801617950fca8ba445d7e4bf3072c956f4ee260cad07875002eaa267d130bff87ffccfe60bd70706820dacfe7) (ReplayFast.packedGroup 0 0x1002c2f2a)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| pos 27 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| neg 100 ||| pos 107 ||| neg 125 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| pos 27 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| neg 100 ||| pos 107 ||| neg 125) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), (m.upC 0 0 [1, 16] (by decide))⟩⟩, ⟨⟨(m.upC 0 0 [1, 32] (by decide)), (m.upC 0 0 [2, 32] (by decide))⟩, ⟨(m.upC 0 0 [4, 16] (by decide)), (m.upC 0 0 [4, 32] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), (m.upC 0 1 [1, 2] (by decide))⟩, ⟨(m.upC 0 1 [1, 8] (by decide)), (m.upC 0 1 [1, 16] (by decide))⟩⟩, ⟨⟨(m.upC 0 1 [2, 16] (by decide)), (m.upC 0 1 [4, 16] (by decide))⟩, ⟨(m.upC 0 1 [4, 32] (by decide)), (m.upC 0 1 [8, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 0 1 [16, 32] (by decide)), (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩, ⟨(m.sepC 1 (by decide)), (m.upC 1 0 [0, 3, 5] (by decide))⟩⟩, ⟨⟨(m.upC 1 0 [0, 3, 9] (by decide)), (m.upC 1 0 [0, 3, 17] (by decide))⟩, ⟨(m.upC 1 0 [0, 3, 33] (by decide)), (m.upC 1 0 [0, 5, 17] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)), (m.upC 1 0 [0, 9, 33] (by decide))⟩, ⟨(m.upC 1 0 [0, 17, 33] (by decide)), (m.upC 1 1 [0, 3, 5] (by decide))⟩⟩, ⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)), (m.upC 1 1 [0, 3, 17] (by decide))⟩, ⟨(m.upC 1 1 [0, 5, 9] (by decide)), ⟨(m.upC 1 1 [0, 5, 17] (by decide)), (m.upC 1 1 [0, 5, 33] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)), (m.upC 1 1 [0, 17, 33] (by decide))⟩, ⟨(m.sepC 2 (by decide)), (m.upC 2 0 [3, 0, 6] (by decide))⟩⟩, ⟨⟨(m.upC 2 0 [3, 0, 10] (by decide)), (m.upC 2 0 [3, 0, 18] (by decide))⟩, ⟨(m.upC 2 0 [3, 0, 34] (by decide)), (m.upC 2 0 [0, 6, 18] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)), (m.upC 2 0 [0, 10, 18] (by decide))⟩, ⟨(m.upC 2 0 [0, 18, 34] (by decide)), (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))⟩⟩, ⟨⟨(m.upC 2 1 [3, 0, 10] (by decide)), (m.upC 2 1 [3, 0, 18] (by decide))⟩, ⟨(m.upC 2 1 [3, 0, 34] (by decide)), ⟨(m.upC 2 1 [0, 10, 18] (by decide)), (m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)), (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))⟩, ⟨(m.sepC 3 (by decide)), (m.upC 3 0 [2, 11, 19] (by decide))⟩⟩, ⟨⟨(m.upC 3 0 [2, 11, 35] (by decide)), (m.upC 3 0 [1, 11, 19] (by decide))⟩, ⟨(m.upC 3 0 [1, 11, 35] (by decide)), (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [2, 7, 11] (by decide)), (m.upC 3 1 [2, 7, 19] (by decide))⟩, ⟨(m.upC 3 1 [2, 7, 35] (by decide)), (m.upC 3 1 [2, 11, 35] (by decide))⟩⟩, ⟨⟨(m.upC 3 1 [2, 19, 35] (by decide)), (m.upC 3 1 [1, 7, 11] (by decide))⟩, ⟨(m.upC 3 1 [1, 7, 19] (by decide)), ⟨(m.upC 3 1 [1, 7, 35] (by decide)), (m.upC 3 1 [1, 11, 35] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 3 1 [1, 19, 35] (by decide)), (m.upC 3 1 [7, 11, 19] (by decide))⟩, ⟨(m.upC 3 1 [7, 11, 35] (by decide)), (m.upC 3 1 [7, 19, 35] (by decide))⟩⟩, ⟨⟨(m.sepC 4 (by decide)), (m.upC 4 0 [5, 0, 12] (by decide))⟩, ⟨(m.upC 4 0 [0, 12, 20] (by decide)), (m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 4 1 [5, 0, 12] (by decide)), (m.sepC 5 (by decide))⟩, ⟨(m.upC 5 0 [1, 13, 37] (by decide)), (m.upC 5 0 [1, 21, 37] (by decide))⟩⟩, ⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)), (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))⟩, ⟨(m.upC 5 1 [7, 1, 13] (by decide)), ⟨(m.upC 5 1 [7, 1, 21] (by decide)), (m.upC 5 1 [7, 13, 21] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)), (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩, ⟨(m.upC 6 0 [2, 14, 22] (by decide)), (m.upC 6 0 [2, 14, 38] (by decide))⟩⟩, ⟨⟨(m.upC 6 0 [2, 22, 38] (by decide)), (m.upC 6 0 [14, 22, 38] (by decide))⟩, ⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)), (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩, ⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), (m.sepC 8 (by decide))⟩⟩, ⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [10, 12, 0] (by decide))⟩, ⟨(m.upC 8 1 [12, 0, 24] (by decide)), ⟨(m.sepC 9 (by decide)), (m.upC 9 0 [11, 13, 1] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)), (m.upC 9 0 [11, 13, 41] (by decide))⟩, ⟨(m.upC 9 0 [11, 1, 25] (by decide)), (m.upC 9 0 [11, 1, 41] (by decide))⟩⟩, ⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)), (m.upC 9 0 [13, 25, 41] (by decide))⟩, ⟨(m.upC 9 1 [11, 13, 1] (by decide)), (m.upC 9 1 [11, 13, 41] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)), (m.upC 9 1 [11, 25, 41] (by decide))⟩, ⟨(m.upC 9 1 [13, 1, 25] (by decide)), (m.upC 9 1 [13, 25, 41] (by decide))⟩⟩, ⟨⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)), (m.sepC 10 (by decide))⟩, ⟨(m.upC 10 0 [11, 14, 2] (by decide)), ⟨(m.upC 10 0 [11, 14, 42] (by decide)), (m.upC 10 0 [11, 2, 42] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 10 0 [14, 2, 42] (by decide)), (m.upC 10 1 [11, 14, 2] (by decide))⟩, ⟨(m.upC 10 1 [11, 14, 26] (by decide)), (m.upC 10 1 [11, 2, 26] (by decide))⟩⟩, ⟨⟨(m.upC 10 1 [14, 2, 26] (by decide)), (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))⟩, ⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)), (m.sepC 11 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 11 0 [10, 9, 15] (by decide)), (m.upC 11 0 [10, 9, 3] (by decide))⟩, ⟨(m.upC 11 0 [10, 9, 43] (by decide)), (m.upC 11 0 [10, 15, 3] (by decide))⟩⟩, ⟨⟨(m.upC 11 0 [10, 15, 43] (by decide)), (m.upC 11 0 [9, 15, 3] (by decide))⟩, ⟨(m.upC 11 0 [9, 15, 43] (by decide)), ⟨(m.upC 11 0 [9, 3, 43] (by decide)), (m.upC 11 0 [15, 3, 43] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩, ⟨⟨(m.upC 11 1 [10, 9, 3] (by decide)), (m.upC 11 1 [10, 27, 43] (by decide))⟩, ⟨(m.upC 11 1 [3, 27, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩, ⟨⟨(m.pinC 12 0 (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))⟩, ⟨(m.upC 12 1 [13, 14] (by decide)), (m.upC 12 1 [13, 8] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 1 [13, 4] (by decide)), (m.upC 12 1 [13, 28] (by decide))⟩, ⟨(m.upC 12 1 [14, 8] (by decide)), (m.upC 12 1 [14, 4] (by decide))⟩⟩, ⟨⟨(m.upC 12 1 [14, 28] (by decide)), (m.upC 12 1 [8, 28] (by decide))⟩, ⟨(m.upC 12 1 [8, 44] (by decide)), (m.upC 12 1 [4, 28] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [4, 44] (by decide)), (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))⟩, ⟨(m.sepC 13 (by decide)), (m.upC 13 0 [12, 9, 45] (by decide))⟩⟩, ⟨⟨(m.upC 13 0 [12, 29, 45] (by decide)), (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩, ⟨(m.upC 13 1 [12, 9, 5] (by decide)), ⟨(m.upC 13 1 [12, 9, 29] (by decide)), (m.upC 13 1 [12, 9, 45] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 13 1 [12, 5, 29] (by decide)), (m.upC 13 1 [12, 5, 45] (by decide))⟩, ⟨(m.upC 13 1 [12, 29, 45] (by decide)), (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩, ⟨⟨(m.sepC 14 (by decide)), (m.upC 14 0 [12, 30, 46] (by decide))⟩, ⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), (m.upC 14 1 [12, 10, 30] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)), (m.upC 14 1 [12, 30, 46] (by decide))⟩, ⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)), (m.sepC 15 (by decide))⟩⟩, ⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)), (m.upC 15 0 [13, 11, 31] (by decide))⟩, ⟨(m.upC 15 1 [14, 7, 31] (by decide)), ⟨(m.upC 15 1 [14, 31, 47] (by decide)), (m.upC 15 1 [13, 7, 31] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 15 1 [13, 31, 47] (by decide)), (m.upC 15 1 [11, 7, 31] (by decide))⟩, ⟨(m.upC 15 1 [11, 31, 47] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩⟩, ⟨⟨(m.sepC 16 (by decide)), (m.upC 16 1 [17, 0, 48] (by decide))⟩, ⟨(m.upC 16 1 [18, 0, 48] (by decide)), (m.upC 16 1 [20, 0, 48] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 16 1 [24, 0, 48] (by decide)), (m.sepC 17 (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 25] (by decide)), (m.upC 17 0 [19, 21, 1] (by decide))⟩⟩, ⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.upC 17 0 [19, 25, 1] (by decide))⟩, ⟨(m.upC 17 0 [19, 25, 49] (by decide)), ⟨(m.upC 17 0 [19, 1, 49] (by decide)), (m.upC 17 0 [21, 25, 1] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)), (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩, ⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))⟩⟩, ⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.upC 17 1 [19, 21, 1] (by decide))⟩, ⟨(m.upC 17 1 [19, 1, 49] (by decide)), (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.sepC 18 (by decide))⟩, ⟨(m.upC 18 0 [19, 22, 2] (by decide)), (m.upC 18 0 [19, 22, 50] (by decide))⟩⟩, ⟨⟨(m.upC 18 0 [19, 2, 50] (by decide)), (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩, ⟨(m.upC 18 1 [19, 22, 26] (by decide)), ⟨(m.upC 18 1 [19, 22, 2] (by decide)), (m.upC 18 1 [19, 26, 2] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)), (m.upC 18 1 [19, 2, 50] (by decide))⟩, ⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)), (m.sepC 19 (by decide))⟩⟩, ⟨⟨(m.upC 19 0 [17, 3, 51] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩, ⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩, ⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩, ⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), (m.sepC 21 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩, ⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), (m.upC 21 1 [20, 17, 5] (by decide))⟩, ⟨(m.upC 21 1 [20, 5, 53] (by decide)), (m.upC 21 1 [17, 29, 5] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)), (m.upC 21 1 [29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩, ⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), (m.sepC 22 (by decide))⟩, ⟨(m.upC 22 0 [20, 18, 30] (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))⟩, ⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩, ⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)), (m.sepC 23 (by decide))⟩, ⟨(m.upC 23 0 [22, 21, 31] (by decide)), (m.upC 23 0 [22, 19, 31] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 23 0 [21, 19, 31] (by decide)), (m.upC 23 1 [22, 31, 7] (by decide))⟩, ⟨(m.upC 23 1 [22, 31, 55] (by decide)), (m.upC 23 1 [21, 31, 7] (by decide))⟩⟩, ⟨⟨(m.upC 23 1 [21, 31, 55] (by decide)), (m.upC 23 1 [19, 31, 7] (by decide))⟩, ⟨(m.upC 23 1 [19, 31, 55] (by decide)), ⟨(m.upC 23 1 [31, 7, 55] (by decide)), (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))⟩, ⟨(m.sepC 25 (by decide)), (m.upC 25 0 [17, 9, 57] (by decide))⟩⟩, ⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩, ⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩, ⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩, ⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩⟩, ⟨⟨(m.upC 27 0 [25, 31, 19] (by decide)), (m.upC 27 0 [25, 31, 59] (by decide))⟩, ⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 0 [31, 19, 59] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 27 0 [31, 11, 59] (by decide)), (m.upC 27 1 [26, 25, 31] (by decide))⟩, ⟨(m.upC 27 1 [26, 31, 19] (by decide)), (m.upC 27 1 [26, 31, 11] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [25, 31, 19] (by decide)), (m.upC 27 1 [25, 31, 11] (by decide))⟩, ⟨(m.upC 27 1 [25, 31, 59] (by decide)), ⟨(m.upC 27 1 [31, 19, 11] (by decide)), (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.sepC 28 (by decide)), (m.upC 28 1 [29, 12, 60] (by decide))⟩, ⟨(m.upC 28 1 [30, 12, 60] (by decide)), (m.upC 28 1 [20, 12, 60] (by decide))⟩⟩, ⟨⟨(m.sepC 29 (by decide)), (m.upC 29 0 [31, 25, 21] (by decide))⟩, ⟨(m.upC 29 0 [31, 25, 13] (by decide)), (m.upC 29 0 [31, 25, 61] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 29 0 [31, 21, 13] (by decide)), (m.upC 29 0 [31, 21, 61] (by decide))⟩, ⟨(m.upC 29 0 [31, 13, 61] (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩⟩, ⟨⟨(m.upC 29 1 [31, 25, 13] (by decide)), (m.upC 29 1 [31, 25, 61] (by decide))⟩, ⟨(m.upC 29 1 [31, 21, 13] (by decide)), ⟨(m.upC 29 1 [31, 21, 61] (by decide)), (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 30 (by decide)), (m.upC 30 0 [31, 22, 14] (by decide))⟩, ⟨(m.upC 30 0 [31, 22, 62] (by decide)), (m.upC 30 0 [31, 14, 62] (by decide))⟩⟩, ⟨⟨(m.upC 30 1 [31, 26, 22] (by decide)), (m.upC 30 1 [31, 26, 14] (by decide))⟩, ⟨(m.upC 30 1 [31, 26, 62] (by decide)), (m.upC 30 1 [31, 22, 62] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 30 1 [31, 14, 62] (by decide)), (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩, ⟨(m.upC 31 0 [30, 29] (by decide)), (m.upC 31 0 [30, 23] (by decide))⟩⟩, ⟨⟨(m.upC 31 0 [30, 15] (by decide)), (m.upC 31 0 [30, 63] (by decide))⟩, ⟨(m.upC 31 0 [29, 23] (by decide)), ⟨(m.upC 31 0 [29, 15] (by decide)), (m.upC 31 0 [29, 63] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 31 0 [23, 15] (by decide)), (m.upC 31 0 [23, 63] (by decide))⟩, ⟨(m.upC 31 0 [15, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [30, 29] (by decide)), (m.upC 31 1 [30, 27] (by decide))⟩, ⟨(m.upC 31 1 [30, 23] (by decide)), (m.upC 31 1 [30, 15] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [29, 27] (by decide)), (m.upC 31 1 [29, 23] (by decide))⟩, ⟨(m.upC 31 1 [29, 15] (by decide)), (m.upC 31 1 [29, 63] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [27, 23] (by decide)), (m.upC 31 1 [27, 15] (by decide))⟩, ⟨(m.upC 31 1 [27, 63] (by decide)), ⟨(m.upC 31 1 [23, 15] (by decide)), (m.upC 31 1 [23, 63] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 1 [15, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))⟩, ⟨(m.sepC 32 (by decide)), (m.upC 32 0 [40, 48, 0] (by decide))⟩⟩, ⟨⟨(m.upC 32 1 [33, 48, 0] (by decide)), (m.upC 32 1 [34, 48, 0] (by decide))⟩, ⟨(m.upC 33 0 [35, 37, 41] (by decide)), (m.upC 33 0 [35, 37, 49] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 33 0 [35, 37, 1] (by decide)), (m.upC 33 0 [37, 41, 49] (by decide))⟩, ⟨(m.upC 33 0 [37, 41, 1] (by decide)), (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))⟩⟩, ⟨⟨(m.upC 33 1 [35, 41, 1] (by decide)), (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))⟩, ⟨(m.sepC 34 (by decide)), ⟨(m.upC 34 0 [35, 42, 50] (by decide)), (m.upC 34 0 [35, 42, 2] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 34 0 [38, 42, 50] (by decide)), (m.upC 34 0 [38, 42, 2] (by decide))⟩, ⟨(m.upC 34 0 [38, 50, 2] (by decide)), (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))⟩⟩, ⟨⟨(m.upC 34 1 [35, 38, 50] (by decide)), (m.upC 34 1 [35, 38, 2] (by decide))⟩, ⟨(m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)), (m.sepC 35 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 35 0 [39, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))⟩, ⟨(m.upC 35 1 [34, 33, 3] (by decide)), (m.upC 35 1 [34, 43, 3] (by decide))⟩⟩, ⟨⟨(m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))⟩, ⟨(m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)), ⟨(m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))⟩, ⟨(m.sepC 37 (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))⟩⟩, ⟨⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), (m.sepC 38 (by decide))⟩, ⟨(m.upC 38 0 [39, 36, 34] (by decide)), (m.upC 38 0 [39, 36, 46] (by decide))⟩⟩, ⟨⟨(m.upC 38 0 [39, 36, 54] (by decide)), (m.upC 38 0 [39, 36, 6] (by decide))⟩, ⟨(m.upC 38 1 [34, 46, 54] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)), (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))⟩, ⟨(m.upC 39 1 [38, 47, 7] (by decide)), (m.upC 39 1 [35, 47, 55] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)), (m.upC 39 1 [35, 55, 7] (by decide))⟩, ⟨(m.upC 39 1 [47, 55, 7] (by decide)), (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)), (m.upC 41 0 [40, 45, 9] (by decide))⟩, ⟨(m.upC 41 0 [40, 33, 9] (by decide)), (m.upC 41 0 [40, 57, 9] (by decide))⟩⟩, ⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩, ⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), ⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)), (m.upC 41 1 [43, 45, 33] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 41 1 [43, 33, 9] (by decide)), (m.upC 41 1 [45, 33, 9] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩, ⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)), (m.upC 42 0 [40, 46, 58] (by decide))⟩, ⟨(m.upC 42 0 [40, 58, 10] (by decide)), (m.upC 42 0 [46, 58, 10] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 42 0 [34, 58, 10] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))⟩, ⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩, ⟨⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))⟩, ⟨(m.sepC 43 (by decide)), ⟨(m.upC 43 0 [42, 41, 59] (by decide)), (m.upC 43 0 [42, 41, 11] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 43 0 [42, 35, 11] (by decide)), (m.upC 43 0 [42, 59, 11] (by decide))⟩, ⟨(m.upC 43 0 [41, 59, 11] (by decide)), (m.upC 43 0 [35, 59, 11] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)), (m.upC 43 1 [41, 47, 11] (by decide))⟩, ⟨(m.upC 43 1 [41, 35, 59] (by decide)), (m.upC 43 1 [41, 35, 11] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)), (m.upC 43 1 [47, 35, 11] (by decide))⟩, ⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)), (m.upC 44 0 [45, 60, 12] (by decide))⟩⟩, ⟨⟨(m.upC 44 0 [46, 60, 12] (by decide)), (m.upC 44 0 [40, 60, 12] (by decide))⟩, ⟨(m.upC 44 1 [45, 60, 12] (by decide)), ⟨(m.upC 44 1 [46, 60, 12] (by decide)), (m.sepC 45 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)), (m.upC 45 0 [41, 37, 13] (by decide))⟩, ⟨(m.upC 45 0 [37, 61, 13] (by decide)), (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))⟩⟩, ⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)), (m.upC 45 1 [47, 41, 13] (by decide))⟩, ⟨(m.upC 45 1 [47, 61, 13] (by decide)), (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)), (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩, ⟨(m.sepC 46 (by decide)), (m.upC 46 0 [42, 38, 62] (by decide))⟩⟩, ⟨⟨(m.upC 46 0 [42, 38, 14] (by decide)), (m.upC 46 0 [42, 62, 14] (by decide))⟩, ⟨(m.upC 46 0 [38, 62, 14] (by decide)), ⟨(m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)), (m.upC 46 1 [47, 38, 62] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 46 1 [47, 38, 14] (by decide)), (m.upC 46 1 [47, 62, 14] (by decide))⟩, ⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)), (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩⟩, ⟨⟨(m.upC 47 1 [46, 45, 43] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩, ⟨⟨⟨(m.pinC 48 0 (by decide)), (m.pinC 48 1 (by decide))⟩, ⟨(m.upC 48 0 [49, 56] (by decide)), (m.upC 48 0 [49, 32] (by decide))⟩⟩, ⟨⟨(m.upC 48 0 [49, 16] (by decide)), (m.upC 48 0 [50, 56] (by decide))⟩, ⟨(m.upC 48 0 [50, 32] (by decide)), ⟨(m.upC 48 0 [50, 16] (by decide)), (m.upC 48 0 [56, 32] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 48 0 [56, 16] (by decide)), (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩, ⟨(m.upC 48 1 [49, 50] (by decide)), (m.upC 48 1 [49, 56] (by decide))⟩⟩, ⟨⟨(m.upC 48 1 [50, 56] (by decide)), (m.upC 48 1 [50, 16] (by decide))⟩, ⟨(m.upC 48 1 [52, 56] (by decide)), (m.upC 48 1 [52, 32] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [52, 16] (by decide)), (m.upC 48 1 [56, 32] (by decide))⟩, ⟨(m.upC 48 1 [56, 16] (by decide)), (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩, ⟨⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 51, 53] (by decide))⟩, ⟨(m.upC 49 0 [48, 51, 57] (by decide)), ⟨(m.upC 49 0 [48, 51, 33] (by decide)), (m.upC 49 0 [48, 51, 17] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 49 0 [48, 53, 57] (by decide)), (m.upC 49 0 [48, 57, 33] (by decide))⟩, ⟨(m.upC 49 0 [48, 57, 17] (by decide)), (m.upC 49 1 [48, 51, 53] (by decide))⟩⟩, ⟨⟨(m.upC 49 1 [48, 51, 57] (by decide)), (m.upC 49 1 [48, 51, 17] (by decide))⟩, ⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [48, 53, 17] (by decide)), (m.upC 49 1 [48, 33, 17] (by decide))⟩, ⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)), (m.sepC 50 (by decide))⟩⟩, ⟨⟨(m.upC 50 0 [51, 48, 54] (by decide)), (m.upC 50 0 [51, 48, 58] (by decide))⟩, ⟨(m.upC 50 0 [51, 48, 34] (by decide)), ⟨(m.upC 50 0 [51, 48, 18] (by decide)), (m.upC 50 0 [48, 58, 18] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 50 1 [51, 48, 54] (by decide)), (m.upC 50 1 [51, 48, 18] (by decide))⟩, ⟨(m.upC 50 1 [48, 54, 58] (by decide)), (m.upC 50 1 [48, 54, 34] (by decide))⟩⟩, ⟨⟨(m.upC 50 1 [48, 54, 18] (by decide)), (m.upC 50 1 [48, 58, 18] (by decide))⟩, ⟨(m.sepC 51 (by decide)), (m.upC 51 0 [50, 59, 35] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 51 0 [50, 59, 19] (by decide)), (m.upC 51 0 [49, 59, 35] (by decide))⟩, ⟨(m.upC 51 0 [49, 59, 19] (by decide)), (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩⟩, ⟨⟨(m.upC 51 1 [50, 55, 35] (by decide)), (m.upC 51 1 [50, 55, 19] (by decide))⟩, ⟨(m.upC 51 1 [50, 35, 19] (by decide)), ⟨(m.upC 51 1 [49, 55, 35] (by decide)), (m.upC 51 1 [49, 55, 19] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)), (m.upC 51 1 [55, 35, 19] (by decide))⟩, ⟨(m.sepC 52 (by decide)), (m.upC 52 0 [48, 60, 20] (by decide))⟩⟩, ⟨⟨(m.upC 52 1 [53, 48, 60] (by decide)), (m.upC 52 1 [54, 48, 60] (by decide))⟩, ⟨(m.sepC 53 (by decide)), (m.upC 53 0 [49, 61, 37] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)), (m.upC 53 0 [61, 37, 21] (by decide))⟩, ⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩⟩, ⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)), (m.upC 53 1 [55, 61, 21] (by decide))⟩, ⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 54 0 [50, 62, 38] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩, ⟨(m.upC 54 1 [55, 50, 62] (by decide)), (m.upC 54 1 [55, 50, 38] (by decide))⟩⟩, ⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)), (m.upC 54 1 [55, 62, 38] (by decide))⟩, ⟨(m.upC 54 1 [55, 62, 22] (by decide)), (m.upC 54 1 [55, 38, 22] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), (m.upC 55 1 [54, 53, 51] (by decide))⟩, ⟨(m.upC 55 1 [54, 51, 63] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩⟩, ⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)), (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩, ⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), ⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.sepC 56 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 56 0 [57, 60, 48] (by decide)), (m.upC 56 0 [58, 60, 48] (by decide))⟩, ⟨(m.upC 56 0 [60, 48, 40] (by decide)), (m.upC 56 0 [60, 48, 24] (by decide))⟩⟩, ⟨⟨(m.upC 56 1 [58, 60, 48] (by decide)), (m.upC 56 1 [60, 48, 24] (by decide))⟩, ⟨(m.sepC 57 (by decide)), (m.upC 57 0 [59, 61, 49] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 57 0 [59, 61, 41] (by decide)), (m.upC 57 0 [59, 61, 25] (by decide))⟩, ⟨(m.upC 57 0 [59, 49, 41] (by decide)), (m.upC 57 0 [59, 49, 25] (by decide))⟩⟩, ⟨⟨(m.upC 57 0 [59, 41, 25] (by decide)), (m.upC 57 0 [61, 49, 25] (by decide))⟩, ⟨(m.upC 57 0 [49, 41, 25] (by decide)), ⟨(m.sepC 58 (by decide)), (m.upC 58 0 [59, 62, 50] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 58 0 [59, 62, 42] (by decide)), (m.upC 58 0 [59, 50, 42] (by decide))⟩, ⟨(m.upC 59 0 [58, 57, 51] (by decide)), (m.upC 59 0 [58, 63, 51] (by decide))⟩⟩, ⟨⟨(m.upC 59 0 [57, 63, 51] (by decide)), (m.upC 59 0 [57, 51, 43] (by decide))⟩, ⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), (m.pinC 60 0 (by decide))⟩⟩, ⟨⟨(m.upC 60 0 [61, 62] (by decide)), (m.upC 60 0 [61, 56] (by decide))⟩, ⟨(m.upC 60 0 [62, 56] (by decide)), ⟨(m.upC 60 0 [56, 52] (by decide)), (m.upC 60 0 [56, 44] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 60 0 [56, 28] (by decide)), (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))⟩, ⟨(m.upC 60 1 [61, 62] (by decide)), (m.upC 60 1 [61, 56] (by decide))⟩⟩, ⟨⟨(m.upC 60 1 [61, 28] (by decide)), (m.upC 60 1 [62, 56] (by decide))⟩, ⟨(m.upC 60 1 [62, 28] (by decide)), (m.upC 60 1 [56, 44] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [56, 28] (by decide)), (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))⟩, ⟨(m.sepC 61 (by decide)), (m.upC 61 0 [60, 57, 29] (by decide))⟩⟩, ⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), (m.upC 61 1 [60, 57, 53] (by decide))⟩, ⟨(m.upC 61 1 [60, 57, 45] (by decide)), ⟨(m.upC 61 1 [60, 53, 45] (by decide)), (m.upC 61 1 [60, 53, 29] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 61 1 [60, 45, 29] (by decide)), (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩, ⟨(m.sepC 62 (by decide)), (m.upC 62 0 [63, 60, 58] (by decide))⟩⟩, ⟨⟨(m.upC 62 0 [60, 58, 46] (by decide)), (m.upC 62 0 [60, 58, 30] (by decide))⟩, ⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)), (m.upC 62 1 [60, 58, 54] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 62 1 [60, 58, 46] (by decide)), (m.upC 62 1 [60, 54, 46] (by decide))⟩, ⟨(m.upC 62 1 [60, 54, 30] (by decide)), (m.upC 62 1 [60, 46, 30] (by decide))⟩⟩, ⟨⟨(m.upC 63 0 [62, 59, 31] (by decide)), (m.upC 63 0 [61, 59, 31] (by decide))⟩, ⟨(m.upC 63 1 [62, 55, 31] (by decide)), ⟨(m.upC 63 1 [62, 47, 31] (by decide)), (m.upC 63 1 [61, 55, 31] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 63 1 [61, 47, 31] (by decide)), (m.upC 63 1 [55, 47, 31] (by decide))⟩, ⟨(m.bitC 0 0 0 (by decide)), (m.conC 0 (by decide))⟩⟩, ⟨⟨(m.bitC 0 0 1 (by decide)), (m.conC 1 (by decide))⟩, ⟨(m.bitC 0 0 2 (by decide)), (m.conC 2 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 0 0 3 (by decide)), (m.conC 3 (by decide))⟩, ⟨(m.bitC 0 0 4 (by decide)), (m.conC 4 (by decide))⟩⟩, ⟨⟨(m.bitC 2 0 0 (by decide)), (m.bitC 3 0 0 (by decide))⟩, ⟨(m.bitC 3 0 4 (by decide)), ⟨(m.bitC 5 0 0 (by decide)), (m.bitC 5 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 11 0 0 (by decide)), (m.bitC 11 0 1 (by decide))⟩, ⟨(m.bitC 11 0 2 (by decide)), (m.bitC 11 0 3 (by decide))⟩⟩, ⟨⟨(m.bitC 11 0 4 (by decide)), (m.bitC 12 0 0 (by decide))⟩, ⟨(m.bitC 12 0 1 (by decide)), (m.bitC 12 0 2 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 12 0 3 (by decide)), (m.bitC 12 0 4 (by decide))⟩, ⟨(m.bitC 13 0 0 (by decide)), (m.bitC 13 0 1 (by decide))⟩⟩, ⟨⟨(m.bitC 13 0 2 (by decide)), (m.bitC 13 0 3 (by decide))⟩, ⟨(m.bitC 14 0 0 (by decide)), ⟨(m.bitC 14 0 1 (by decide)), (m.bitC 14 0 2 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 17 0 0 (by decide)), (m.bitC 17 0 1 (by decide))⟩, ⟨(m.bitC 18 0 0 (by decide)), (m.bitC 18 0 1 (by decide))⟩⟩, ⟨⟨(m.bitC 19 0 0 (by decide)), (m.bitC 19 0 1 (by decide))⟩, ⟨(m.bitC 19 0 2 (by decide)), (m.bitC 19 0 3 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 20 0 0 (by decide)), (m.bitC 20 0 1 (by decide))⟩, ⟨(m.bitC 20 0 2 (by decide)), (m.bitC 20 0 3 (by decide))⟩⟩, ⟨⟨(m.bitC 21 0 0 (by decide)), (m.bitC 21 0 1 (by decide))⟩, ⟨(m.bitC 21 0 2 (by decide)), ⟨(m.bitC 21 0 3 (by decide)), (m.bitC 22 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 22 0 1 (by decide)), (m.bitC 24 0 0 (by decide))⟩, ⟨(m.bitC 24 0 1 (by decide)), (m.bitC 24 0 2 (by decide))⟩⟩, ⟨⟨(m.bitC 24 0 3 (by decide)), (m.bitC 24 0 4 (by decide))⟩, ⟨(m.bitC 25 0 0 (by decide)), (m.bitC 25 0 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 25 0 2 (by decide)), (m.bitC 25 0 4 (by decide))⟩, ⟨(m.bitC 31 0 0 (by decide)), (m.bitC 31 0 2 (by decide))⟩⟩, ⟨⟨(m.bitC 33 0 0 (by decide)), (m.bitC 33 0 1 (by decide))⟩, ⟨(m.bitC 34 0 0 (by decide)), ⟨(m.bitC 34 0 1 (by decide)), (m.bitC 35 0 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 35 0 3 (by decide)), (m.bitC 36 0 0 (by decide))⟩, ⟨(m.bitC 36 0 2 (by decide)), (m.bitC 36 0 3 (by decide))⟩⟩, ⟨⟨(m.bitC 37 0 0 (by decide)), (m.bitC 37 0 1 (by decide))⟩, ⟨(m.bitC 37 0 3 (by decide)), (m.bitC 39 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 39 0 1 (by decide)), (m.bitC 39 0 2 (by decide))⟩, ⟨(m.bitC 40 0 0 (by decide)), (m.bitC 40 0 2 (by decide))⟩⟩, ⟨⟨(m.bitC 40 0 3 (by decide)), (m.bitC 40 0 4 (by decide))⟩, ⟨(m.bitC 41 0 0 (by decide)), ⟨(m.bitC 41 0 1 (by decide)), (m.bitC 41 0 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 41 0 4 (by decide)), (m.bitC 42 0 0 (by decide))⟩, ⟨(m.bitC 42 0 1 (by decide)), (m.bitC 42 0 2 (by decide))⟩⟩, ⟨⟨(m.bitC 45 0 0 (by decide)), (m.bitC 45 0 1 (by decide))⟩, ⟨(m.bitC 46 0 0 (by decide)), (m.bitC 48 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 48 0 1 (by decide)), (m.bitC 48 0 2 (by decide))⟩, ⟨(m.bitC 48 0 3 (by decide)), (m.bitC 48 0 4 (by decide))⟩⟩, ⟨⟨(m.bitC 51 0 0 (by decide)), (m.bitC 51 0 1 (by decide))⟩, ⟨(m.bitC 51 0 3 (by decide)), ⟨(m.bitC 51 0 4 (by decide)), (m.bitC 53 0 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 53 0 1 (by decide)), (m.bitC 54 0 0 (by decide))⟩, ⟨(m.bitC 59 0 0 (by decide)), (m.bitC 59 0 1 (by decide))⟩⟩, ⟨⟨(m.bitC 59 0 2 (by decide)), (m.bitC 59 0 3 (by decide))⟩, ⟨(m.bitC 59 0 4 (by decide)), (m.bitC 60 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 60 0 1 (by decide)), (m.bitC 60 0 2 (by decide))⟩, ⟨(m.bitC 60 0 3 (by decide)), (m.bitC 60 0 4 (by decide))⟩⟩, ⟨⟨(m.bitC 61 0 0 (by decide)), (m.bitC 61 0 2 (by decide))⟩, ⟨(m.bitC 62 0 0 (by decide)), ⟨(m.bitC 62 0 1 (by decide)), (m.bitC 0 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.conC 6 (by decide)), (m.bitC 0 1 1 (by decide))⟩, ⟨(m.conC 7 (by decide)), (m.bitC 0 1 2 (by decide))⟩⟩, ⟨⟨(m.conC 8 (by decide)), (m.bitC 0 1 3 (by decide))⟩, ⟨(m.conC 9 (by decide)), (m.bitC 0 1 4 (by decide))⟩⟩⟩, ⟨⟨⟨(m.conC 10 (by decide)), (m.conC 11 (by decide))⟩, ⟨(m.bitC 2 1 0 (by decide)), (m.bitC 5 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 5 1 1 (by decide)), (m.bitC 7 1 0 (by decide))⟩, ⟨(m.bitC 7 1 1 (by decide)), ⟨(m.bitC 7 1 2 (by decide)), (m.bitC 7 1 3 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 7 1 4 (by decide)), (m.bitC 9 1 0 (by decide))⟩, ⟨(m.bitC 10 1 0 (by decide)), (m.bitC 11 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 11 1 1 (by decide)), (m.bitC 11 1 2 (by decide))⟩, ⟨(m.bitC 11 1 3 (by decide)), (m.bitC 12 1 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 12 1 1 (by decide)), (m.bitC 12 1 2 (by decide))⟩, ⟨(m.bitC 12 1 4 (by decide)), (m.bitC 13 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 13 1 1 (by decide)), (m.bitC 14 1 0 (by decide))⟩, ⟨(m.bitC 14 1 1 (by decide)), ⟨(m.bitC 17 1 0 (by decide)), (m.bitC 17 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 18 1 0 (by decide)), (m.bitC 18 1 1 (by decide))⟩, ⟨(m.bitC 19 1 0 (by decide)), (m.bitC 19 1 1 (by decide))⟩⟩, ⟨⟨(m.bitC 19 1 2 (by decide)), (m.bitC 20 1 0 (by decide))⟩, ⟨(m.bitC 21 1 0 (by decide)), (m.bitC 21 1 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 21 1 5 (by decide)), (m.bitC 22 1 0 (by decide))⟩, ⟨(m.bitC 22 1 1 (by decide)), (m.bitC 24 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 24 1 2 (by decide)), (m.bitC 24 1 3 (by decide))⟩, ⟨(m.bitC 25 1 0 (by decide)), ⟨(m.bitC 25 1 1 (by decide)), (m.bitC 26 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 26 1 1 (by decide)), (m.bitC 27 1 2 (by decide))⟩, ⟨(m.bitC 29 1 0 (by decide)), (m.bitC 30 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 31 1 0 (by decide)), (m.bitC 31 1 1 (by decide))⟩, ⟨(m.bitC 31 1 2 (by decide)), (m.bitC 31 1 3 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 31 1 4 (by decide)), (m.bitC 33 1 0 (by decide))⟩, ⟨(m.bitC 33 1 1 (by decide)), (m.bitC 34 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 34 1 1 (by decide)), (m.bitC 35 1 0 (by decide))⟩, ⟨(m.bitC 35 1 1 (by decide)), (m.bitC 35 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 35 1 3 (by decide)), (m.bitC 36 1 0 (by decide))⟩, ⟨(m.bitC 38 1 0 (by decide)), (m.bitC 40 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 41 1 1 (by decide)), (m.bitC 43 1 2 (by decide))⟩, ⟨(m.bitC 45 1 0 (by decide)), (m.bitC 45 1 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 46 1 0 (by decide)), (m.bitC 46 1 1 (by decide))⟩, ⟨(m.bitC 47 1 0 (by decide)), (m.bitC 47 1 1 (by decide))⟩⟩, ⟨⟨(m.bitC 47 1 2 (by decide)), (m.bitC 47 1 3 (by decide))⟩, ⟨(m.bitC 47 1 4 (by decide)), ⟨(m.bitC 48 1 0 (by decide)), (m.bitC 48 1 2 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 48 1 4 (by decide)), (m.bitC 49 1 1 (by decide))⟩, ⟨(m.bitC 53 1 0 (by decide)), (m.bitC 53 1 1 (by decide))⟩⟩, ⟨⟨(m.bitC 53 1 5 (by decide)), (m.bitC 54 1 0 (by decide))⟩, ⟨(m.bitC 54 1 1 (by decide)), (m.bitC 55 1 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 55 1 1 (by decide)), (m.bitC 55 1 2 (by decide))⟩, ⟨(m.bitC 55 1 3 (by decide)), (m.bitC 55 1 4 (by decide))⟩⟩, ⟨⟨(m.bitC 59 1 2 (by decide)), (m.bitC 60 1 0 (by decide))⟩, ⟨(m.bitC 60 1 1 (by decide)), ⟨(m.bitC 60 1 2 (by decide)), (m.bitC 60 1 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 61 1 0 (by decide)), (m.bitC 61 1 1 (by decide))⟩, ⟨(m.pairC 4 0 7 0 (by decide)), (m.pairC 4 1 7 0 (by decide))⟩⟩, ⟨⟨(m.pairC 4 0 8 1 (by decide)), (m.pairC 4 1 11 0 (by decide))⟩, ⟨(m.pairC 4 0 16 1 (by decide)), (m.pairC 4 1 16 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 19 0 (by decide)), (m.pairC 4 1 19 0 (by decide))⟩, ⟨(m.pairC 4 0 25 0 (by decide)), (m.pairC 4 0 26 0 (by decide))⟩⟩, ⟨⟨(m.pairC 4 0 28 1 (by decide)), (m.pairC 4 0 32 0 (by decide))⟩, ⟨(m.pairC 4 0 32 1 (by decide)), ⟨(m.pairC 4 1 32 0 (by decide)), (m.pairC 4 1 32 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 4 0 44 0 (by decide)), (m.pairC 4 0 44 1 (by decide))⟩, ⟨(m.pairC 4 0 47 0 (by decide)), (m.pairC 4 1 47 0 (by decide))⟩⟩, ⟨⟨(m.pairC 4 0 52 0 (by decide)), (m.pairC 4 0 52 1 (by decide))⟩, ⟨(m.pairC 4 1 52 1 (by decide)), (m.pairC 4 0 55 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 55 0 (by decide)), (m.pairC 4 0 56 0 (by decide))⟩, ⟨(m.pairC 4 0 56 1 (by decide)), (m.pairC 4 1 56 0 (by decide))⟩⟩, ⟨⟨(m.pairC 4 1 56 1 (by decide)), (m.pairC 7 0 8 0 (by decide))⟩, ⟨(m.pairC 7 0 8 1 (by decide)), ⟨(m.pairC 7 0 11 0 (by decide)), (m.pairC 7 0 16 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 16 1 (by decide)), (m.pairC 7 0 19 0 (by decide))⟩, ⟨(m.pairC 7 0 21 0 (by decide)), (m.pairC 7 0 22 0 (by decide))⟩⟩, ⟨⟨(m.pairC 7 0 25 0 (by decide)), (m.pairC 7 0 26 0 (by decide))⟩, ⟨(m.pairC 7 0 28 0 (by decide)), (m.pairC 7 0 28 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 32 0 (by decide)), (m.pairC 7 0 32 1 (by decide))⟩, ⟨(m.pairC 7 0 38 0 (by decide)), (m.pairC 7 0 41 0 (by decide))⟩⟩, ⟨⟨(m.pairC 7 0 44 0 (by decide)), (m.pairC 7 0 44 1 (by decide))⟩, ⟨(m.pairC 7 0 47 0 (by decide)), ⟨(m.pairC 7 0 52 0 (by decide)), (m.pairC 7 0 52 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 7 0 55 0 (by decide)), (m.pairC 7 0 56 0 (by decide))⟩, ⟨(m.pairC 7 0 56 1 (by decide)), (m.pairC 8 1 11 0 (by decide))⟩⟩, ⟨⟨(m.pairC 8 0 16 1 (by decide)), (m.pairC 8 1 16 0 (by decide))⟩, ⟨(m.pairC 8 1 16 1 (by decide)), (m.pairC 8 1 19 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 21 0 (by decide)), (m.pairC 8 1 22 0 (by decide))⟩, ⟨(m.pairC 8 1 25 0 (by decide)), (m.pairC 8 0 26 0 (by decide))⟩⟩, ⟨⟨(m.pairC 8 1 26 0 (by decide)), (m.pairC 8 0 28 1 (by decide))⟩, ⟨(m.pairC 8 1 28 0 (by decide)), ⟨(m.pairC 8 1 28 1 (by decide)), (m.pairC 8 0 32 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 1 32 0 (by decide)), (m.pairC 8 1 32 1 (by decide))⟩, ⟨(m.pairC 8 1 38 0 (by decide)), (m.pairC 8 1 41 0 (by decide))⟩⟩, ⟨⟨(m.pairC 8 1 44 0 (by decide)), (m.pairC 8 1 44 1 (by decide))⟩, ⟨(m.pairC 8 0 47 0 (by decide)), (m.pairC 8 1 47 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 52 1 (by decide)), (m.pairC 8 1 52 0 (by decide))⟩, ⟨(m.pairC 8 1 52 1 (by decide)), (m.pairC 8 0 55 0 (by decide))⟩⟩, ⟨⟨(m.pairC 8 1 55 0 (by decide)), (m.pairC 8 0 56 1 (by decide))⟩, ⟨(m.pairC 8 1 56 0 (by decide)), ⟨(m.pairC 8 1 56 1 (by decide)), (m.pairC 11 0 16 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 11 0 19 0 (by decide)), (m.pairC 11 0 26 0 (by decide))⟩, ⟨(m.pairC 11 0 28 1 (by decide)), (m.pairC 11 0 32 1 (by decide))⟩⟩, ⟨⟨(m.pairC 11 0 44 1 (by decide)), (m.pairC 11 0 47 0 (by decide))⟩, ⟨(m.pairC 11 0 52 1 (by decide)), (m.pairC 11 0 55 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 56 0 (by decide)), (m.pairC 11 0 56 1 (by decide))⟩, ⟨(m.pairC 16 1 19 0 (by decide)), (m.pairC 16 1 21 0 (by decide))⟩⟩, ⟨⟨(m.pairC 16 1 22 0 (by decide)), (m.pairC 16 1 25 0 (by decide))⟩, ⟨(m.pairC 16 0 26 0 (by decide)), ⟨(m.pairC 16 1 26 0 (by decide)), (m.pairC 16 0 28 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 1 28 0 (by decide)), (m.pairC 16 1 28 1 (by decide))⟩, ⟨(m.pairC 16 0 32 1 (by decide)), (m.pairC 16 1 32 0 (by decide))⟩⟩, ⟨⟨(m.pairC 16 1 41 0 (by decide)), (m.pairC 16 1 44 0 (by decide))⟩, ⟨(m.pairC 16 1 44 1 (by decide)), (m.pairC 16 0 47 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 47 0 (by decide)), (m.pairC 16 0 52 1 (by decide))⟩, ⟨(m.pairC 16 1 52 0 (by decide)), (m.pairC 16 1 52 1 (by decide))⟩⟩, ⟨⟨(m.pairC 16 0 55 0 (by decide)), (m.pairC 16 1 55 0 (by decide))⟩, ⟨(m.pairC 16 0 56 1 (by decide)), ⟨(m.pairC 16 1 56 0 (by decide)), (m.pairC 16 1 56 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 19 0 21 0 (by decide)), (m.pairC 19 0 22 0 (by decide))⟩, ⟨(m.pairC 19 0 25 0 (by decide)), (m.pairC 19 0 26 0 (by decide))⟩⟩, ⟨⟨(m.pairC 19 0 28 1 (by decide)), (m.pairC 19 0 32 0 (by decide))⟩, ⟨(m.pairC 19 0 32 1 (by decide)), (m.pairC 19 0 44 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 44 1 (by decide)), (m.pairC 19 0 47 0 (by decide))⟩, ⟨(m.pairC 19 0 52 0 (by decide)), (m.pairC 19 0 52 1 (by decide))⟩⟩, ⟨⟨(m.pairC 19 0 55 0 (by decide)), (m.pairC 19 0 56 0 (by decide))⟩, ⟨(m.pairC 19 0 56 1 (by decide)), ⟨(m.pairC 21 0 26 0 (by decide)), (m.pairC 21 0 32 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 21 0 47 0 (by decide)), (m.pairC 21 0 55 0 (by decide))⟩, ⟨(m.pairC 21 0 56 1 (by decide)), (m.pairC 22 0 25 0 (by decide))⟩⟩, ⟨⟨(m.pairC 22 0 32 1 (by decide)), (m.pairC 22 0 47 0 (by decide))⟩, ⟨(m.pairC 22 0 55 0 (by decide)), (m.pairC 22 0 56 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 22 0 56 1 (by decide)), (m.pairC 25 0 26 0 (by decide))⟩, ⟨(m.pairC 25 0 28 1 (by decide)), (m.pairC 25 0 32 0 (by decide))⟩⟩, ⟨⟨(m.pairC 25 0 32 1 (by decide)), (m.pairC 25 0 44 0 (by decide))⟩, ⟨(m.pairC 25 0 47 0 (by decide)), ⟨(m.pairC 25 0 52 0 (by decide)), (m.pairC 25 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 25 0 56 0 (by decide)), (m.pairC 25 0 56 1 (by decide))⟩, ⟨(m.pairC 26 0 28 0 (by decide)), (m.pairC 26 0 28 1 (by decide))⟩⟩, ⟨⟨(m.pairC 26 0 32 0 (by decide)), (m.pairC 26 0 32 1 (by decide))⟩, ⟨(m.pairC 26 0 38 0 (by decide)), (m.pairC 26 0 41 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 26 0 44 0 (by decide)), (m.pairC 26 0 47 0 (by decide))⟩, ⟨(m.pairC 26 0 52 0 (by decide)), (m.pairC 26 0 55 0 (by decide))⟩⟩, ⟨⟨(m.pairC 26 0 56 0 (by decide)), (m.pairC 26 0 56 1 (by decide))⟩, ⟨(m.pairC 28 0 32 1 (by decide)), ⟨(m.pairC 28 1 32 0 (by decide)), (m.pairC 28 1 32 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 28 1 41 0 (by decide)), (m.pairC 28 1 44 0 (by decide))⟩, ⟨(m.pairC 28 0 47 0 (by decide)), (m.pairC 28 1 47 0 (by decide))⟩⟩, ⟨⟨(m.pairC 28 0 52 1 (by decide)), (m.pairC 28 1 52 0 (by decide))⟩, ⟨(m.pairC 28 1 52 1 (by decide)), (m.pairC 28 0 55 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 28 1 55 0 (by decide)), (m.pairC 28 0 56 1 (by decide))⟩, ⟨(m.pairC 28 1 56 0 (by decide)), (m.pairC 28 1 56 1 (by decide))⟩⟩, ⟨⟨(m.pairC 32 1 41 0 (by decide)), (m.pairC 32 0 44 0 (by decide))⟩, ⟨(m.pairC 32 1 44 0 (by decide)), ⟨(m.pairC 32 1 44 1 (by decide)), (m.pairC 32 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 32 1 47 0 (by decide)), (m.pairC 32 0 52 1 (by decide))⟩, ⟨(m.pairC 32 1 52 0 (by decide)), (m.pairC 32 1 52 1 (by decide))⟩⟩, ⟨⟨(m.pairC 32 0 55 0 (by decide)), (m.pairC 32 1 55 0 (by decide))⟩, ⟨(m.pairC 32 0 56 1 (by decide)), (m.pairC 32 1 56 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 32 1 56 1 (by decide)), (m.pairC 38 0 47 0 (by decide))⟩, ⟨(m.pairC 38 0 56 0 (by decide)), (m.pairC 41 0 47 0 (by decide))⟩⟩, ⟨⟨(m.pairC 41 0 56 0 (by decide)), (m.pairC 44 0 47 0 (by decide))⟩, ⟨(m.pairC 44 1 47 0 (by decide)), ⟨(m.pairC 44 0 52 0 (by decide)), (m.pairC 44 0 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 0 55 0 (by decide)), (m.pairC 44 1 55 0 (by decide))⟩, ⟨(m.pairC 44 0 56 1 (by decide)), (m.pairC 44 1 56 0 (by decide))⟩⟩, ⟨⟨(m.pairC 47 0 52 0 (by decide)), (m.pairC 47 0 52 1 (by decide))⟩, ⟨(m.pairC 47 0 55 0 (by decide)), (m.pairC 47 0 56 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 56 1 (by decide)), (m.pairC 52 0 55 0 (by decide))⟩, ⟨(m.pairC 52 1 55 0 (by decide)), (m.pairC 52 0 56 1 (by decide))⟩⟩, ⟨⟨(m.pairC 52 1 56 0 (by decide)), (m.pairC 55 0 56 0 (by decide))⟩, ⟨(m.pairC 55 0 56 1 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| pos 27 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| neg 100 ||| pos 107 ||| neg 125)) (b8 : f 8 = false) (b27 : f 27 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = true) (b60 : f 60 = true) (b71 : f 71 = false) (b77 : f 77 = true) (b96 : f 96 = true) (b100 : f 100 = true) (b107 : f 107 = false) (b125 : f 125 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 54, 65, 77, 87, 121, 142, 155, 193, 201, 214, 251] := by
    by_contra hno
    have : (pos 8 ||| pos 27 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| neg 100 ||| pos 107 ||| neg 125).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 54 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 87 ||| 2 ^ 121 ||| 2 ^ 142 ||| 2 ^ 155 ||| 2 ^ 193 ||| 2 ^ 201 ||| 2 ^ 214 ||| 2 ^ 251).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h54 : (2 ^ 54 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h142 : (2 ^ 142 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h201 : (2 ^ 201 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h251 : (2 ^ 251 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h54, h65, h77, h87, h121, h142, h155, h193, h201, h214, h251]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 54/2=27 by decide, show 54%2=0 by decide] at ek; simp [b27] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 142/2=71 by decide, show 142%2=0 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek
  · rw [show 251/2=125 by decide, show 251%2=1 by decide] at ek; simp [b125] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have b8 : assign p 8 = false := by
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b27 : assign p 27 = false := by
    rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (26, true, false) (by decide)).mp ⟨i, (coord (q i) 26 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : assign p 43 = true := by
    rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b71 : assign p 71 = false := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (6, false, false) (by decide)).mp ⟨i, (coord (q i) 6 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : assign p 100 = true := by
    rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : assign p 107 = false := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b125 : assign p 125 = true := by
    rw [show (125 : Nat) = CertH5.slot 60 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (assign p) result b8 b27 b32 b38 b43 b60 b71 b77 b96 b100 b107 b125
