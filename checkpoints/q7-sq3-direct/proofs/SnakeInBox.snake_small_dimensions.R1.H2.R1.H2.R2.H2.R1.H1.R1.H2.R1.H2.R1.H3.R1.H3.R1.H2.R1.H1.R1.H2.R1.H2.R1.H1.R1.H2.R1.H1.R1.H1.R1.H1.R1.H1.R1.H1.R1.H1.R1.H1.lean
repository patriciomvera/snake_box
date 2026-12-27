import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (leaf 1275109379))) (.fork (.fork (leaf 738254851) (leaf 1275125763)) (.fork (leaf 1275158531) (leaf 2348900355)))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (leaf 4496580611))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 1089541) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 20342374440963) (leaf 37934560485379))))) (.fork (.fork (.fork (leaf 37935634227203) (leaf 81923079708803)) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 39033266823171) (leaf 83022725570691))) (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (leaf 13745036271623))) (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829)))))) (.fork (.fork (.fork (.fork (leaf 40133315338245) (leaf 40134925950981)) (.fork (leaf 40133852274697) (leaf 79791760605869319544422404))) (.fork (.fork (leaf 92919001325703) (leaf 110511187370119)) (.fork (leaf 110512261111943) (.fork (leaf 92919001325701) (leaf 110511187370117))))) (.fork (.fork (.fork (leaf 110512261111941) (leaf 110512261243017)) (.fork (leaf 1138699) (leaf 14844279480323))) (.fork (.fork (leaf 14844413698051) (leaf 41233498071043)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 86321394720901)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95118293082253) (leaf 95118293049477)) (.fork (leaf 112710479093893) (leaf 112711552966797))) (.fork (.fork (leaf 119691183116071077963448452) (leaf 119691183188135269272494218)) (.fork (leaf 1171471) (leaf 25840603766799)))) (.fork (.fork (.fork (leaf 43433863553039) (leaf 43433863667727)) (.fork (leaf 96216999387271) (leaf 96217938911367))) (.fork (.fork (leaf 120295719821861886777966726) (leaf 120295719893919480815894662)) (.fork (leaf 120295719893927177397289094) (.fork (leaf 1187857) (leaf 82209907429028706310520840)))))) (.fork (.fork (.fork (.fork (leaf 120899075936032527735685256) (leaf 1204243)) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 1220629))))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 46732801187861)) (.fork (leaf 83417800140907063963435012) (leaf 86321931657349))) (.fork (.fork (leaf 117108525703317) (leaf 117108257235077)) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 47832447000599))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47832447049751) (leaf 87421443301511)) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 122713866717090412655427718) (leaf 1253401))))) (.fork (.fork (.fork (leaf 84628054252196339615170568) (leaf 119307280507017)) (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548))) (.fork (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154)))))) (.fork (.fork (.fork (.fork (leaf 1946378251) (leaf 2080595987)) (.fork (leaf 1812094987) (leaf 3959644179))) (.fork (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 12550643867) (leaf 10671579275))))) (.fork (.fork (.fork (leaf 10403078283) (leaf 12550627475)) (.fork (leaf 12550627467) (leaf 14698111115))) (.fork (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 18143888236557) (leaf 86322065875085))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103914386186389) (leaf 121506572230805)) (.fork (leaf 121506572230797) (leaf 121508719730843))) (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 87421577519247) (leaf 105014032031895)))) (.fork (.fork (.fork (leaf 122606218076311) (leaf 122606218076303)) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))) (.fork (.fork (leaf 1318945) (leaf 35736342749209)) (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817)))))) (.fork (.fork (.fork (.fork (leaf 35736342700049) (leaf 123708011454623)) (.fork (leaf 123708011454621) (leaf 123708011454617))) (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806583574659) (leaf 1351717))) (.fork (.fork (leaf 29139809902597) (leaf 55528894275589)) (.fork (leaf 88255274378863047984037892) (.fork (leaf 95119098552453) (leaf 125905692598437))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125905424130181) (leaf 125905692565637)) (.fork (leaf 126945623585576176900653188) (leaf 1368103))) (.fork (.fork (leaf 88858040197222780681601030) (leaf 88859811084653856798556166)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (leaf 127550160291368085226799238))) (.fork (.fork (leaf 1384489) (leaf 22542605918217)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128152926073696271925018760) (leaf 128154696961127348041973896)))))) (.fork (.fork (.fork (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234))) (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 103915460059301) (.fork (leaf 130304812884109) (leaf 129361999467265690067828876))))) (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))) (.fork (.fork (leaf 1433647) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 105015105904783)) (.fork (leaf 105015105872015) (leaf 129966536164050399005032590))) (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (.fork (leaf 1450033) (leaf 62126769446959)) (.fork (leaf 62126769446953) (leaf 62126769446929))) (.fork (.fork (leaf 106114751783085) (leaf 106114751783081)) (.fork (leaf 106114751766697) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))))) (.fork (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))))) (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (leaf 135802505322663))) (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 66524816023607) (leaf 66524816023605))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 106115288719529) (.fork (leaf 106115288604825) (leaf 136902151184553))))) (.fork (.fork (.fork (leaf 136902151184537) (leaf 1531963)) (.fork (leaf 67624059232283) (leaf 67624193450011))) (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 1548349) (.fork (leaf 68723839311925) (leaf 68723839311901)))))) (.fork (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))) (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592305) (leaf 4362592289))) (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 4362543153) (leaf 4362543137)))) (.fork (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433)))))) (.fork (.fork (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 54431396159491) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 1613893))) (.fork (.fork (leaf 46734412161093) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55531042086981))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 117111747322053)) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (.fork (leaf 136617030286625992707948676) (leaf 47834058006599))))) (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (.fork (leaf 56629748359175) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023044231)))))) (.fork (.fork (.fork (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726)) (.fork (leaf 1646665) (leaf 40136939708425))) (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128107132035271))))) (.fork (.fork (.fork (leaf 128107132035269) (leaf 137825513366366805143617672)) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544))) (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)) (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 59928551710789)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51132727140421) (leaf 59929625468997)) (.fork (leaf 100344827939109294114947140) (leaf 100344827939109294114897932))) (.fork (.fork (leaf 130306960662733) (leaf 139035177109789777520525452)) (.fork (leaf 61028197556295) (leaf 61028197523471)))) (.fork (.fork (.fork (leaf 100949364644900102929465414) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))) (.fork (.fork (leaf 1712209) (leaf 62127843434573)) (.fork (leaf 62127843434569) (.fork (leaf 62127843434513) (leaf 62127843418129)))))) (.fork (.fork (.fork (.fork (leaf 62127843385361) (leaf 123709085556937)) (.fork (leaf 123709085556881) (leaf 123709085524113))) (.fork (.fork (leaf 140244250453817950360633488) (leaf 140244250521373594172883088)) (.fork (leaf 140848787191137255437123730) (.fork (leaf 140848787191138354948751506) (leaf 1744981))))) (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))) (.fork (.fork (leaf 121510330785989) (leaf 121510330671253)) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)) (.fork (leaf 1761367) (leaf 47834326425623))) (.fork (.fork (leaf 103367511405016791359471638) (leaf 122609976631447)) (.fork (leaf 135804653068487) (.fork (leaf 122609976533143) (leaf 135804653068439))))) (.fork (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))) (.fork (.fork (leaf 142057860602721072089448598) (leaf 1777753)) (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 66526426882121)))))) (.fork (.fork (.fork (.fork (leaf 66526426865737) (leaf 66526426865689)) (.fork (leaf 66526426767385) (leaf 123709622509769))) (.fork (.fork (leaf 123709622509721) (leaf 119311441666201)) (.fork (leaf 123709622493337) (.fork (leaf 136904298930377) (leaf 123709622395033))))) (.fork (.fork (.fork (leaf 136904298930329) (leaf 138003542139035)) (.fork (leaf 138003676356763) (leaf 138003407855771))) (.fork (.fork (leaf 1810525) (leaf 68725718556749)) (.fork (leaf 105181121531399715726917660) (.fork (leaf 123709890928845) (leaf 139103322218709))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 143871470688569400049107100) (leaf 1826911)))) (.fork (.fork (.fork (leaf 69825364353055) (leaf 105785658228184424664186910)) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (.fork (leaf 140202833862815) (leaf 144476007398866557538517150)) (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212113) (leaf 141302345490649)))))) (.fork (.fork (.fork (.fork (leaf 141302345474265) (leaf 141302345441489)) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512))) (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226))))) (.fork (.fork (.fork (leaf 6913040483) (leaf 7718346851)) (.fork (leaf 7718396003) (leaf 7181459523))) (.fork (.fork (leaf 7181459491) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772459235) (leaf 16309330147)) (.fork (leaf 15772475619) (leaf 16309346531))) (.fork (.fork (leaf 16309379299) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (leaf 64328745918563))) (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 107598678076773038304034852)))))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (leaf 128108474425509))) (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))))) (.fork (.fork (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (leaf 57731273482279))) (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)) (.fork (leaf 135805324288227) (leaf 128108608643271))) (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (leaf 131407143526567)))) (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))) (.fork (.fork (leaf 1908841) (leaf 66528037642343)) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341)))))) (.fork (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66528037642313) (leaf 66528037642281))) (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 136904835899561))))) (.fork (.fork (.fork (leaf 128108474212521) (leaf 136904835670185)) (.fork (leaf 147498100659037338362216648) (leaf 1925227))) (.fork (.fork (leaf 61030211084387) (leaf 67627280851043)) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728683)) (.fork (leaf 1941613) (leaf 68727060930661))) (.fork (.fork (leaf 62129722662989) (leaf 68727060930637)) (.fork (leaf 139104127590605) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764))))) (.fork (.fork (.fork (leaf 148706731317236538923385004) (leaf 1957999)) (.fork (leaf 69826572574823) (leaf 62129856897103))) (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 149311710749391465442230478)))))) (.fork (.fork (.fork (.fork (leaf 149311194236051052899713198) (leaf 1974385)) (.fork (leaf 70926084202605) (leaf 111225898279995991999184944))) (.fork (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771))))) (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (leaf 67627683438643))) (.fork (.fork (leaf 138005287166179) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (.fork (leaf 68727329169461) (leaf 139104933028069)) (.fork (leaf 139104933028053) (leaf 139104664461525)))) (.fork (.fork (.fork (leaf 151125025727869210456785076) (leaf 151124878140404171691163828)) (.fork (leaf 151125025714356761367576756) (leaf 2023543))) (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095)))))) (.fork (.fork (.fork (.fork (leaf 66528440148023) (leaf 69826975031351)) (.fork (leaf 65427854778423) (leaf 113039213249465437307715638))) (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055))))) (.fork (.fork (.fork (leaf 140204310323415) (leaf 135805189939383)) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790))) (.fork (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414)) (.fork (leaf 2039929) (.fork (leaf 66528440393817) (leaf 66528440393785))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528305946681) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825207992)))) (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (leaf 250))) (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)))))) (.fork (.fork (.fork (.fork (leaf 17114833147) (leaf 16846315755)) (.fork (leaf 16846315739) (leaf 16846250203))) (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084797))))) (.fork (.fork (.fork (leaf 68727732019293) (leaf 68727732019261)) (.fork (leaf 114852675792886373586534460) (leaf 139105067245789))) (.fork (.fork (leaf 139105067245757) (leaf 139105067180253)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243663455) (leaf 69827243663423))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (.fork (leaf 2105473) (leaf 70927023743041)) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358772929)))))) (.fork (.fork (.fork (.fork (leaf 141304224555201) (leaf 141303956119745)) (.fork (leaf 4210947) (leaf 4235779))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4227337) (leaf 4276489))) (.fork (.fork (leaf 4227345) (leaf 4342033)) (.fork (leaf 4243733) (.fork (leaf 4227353) (leaf 4276505))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325657) (leaf 4210971)) (.fork (leaf 4243739) (leaf 4292891))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4276519) (leaf 4227369)) (.fork (leaf 4210987) (leaf 4243755))) (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995)))))) (.fork (.fork (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (leaf 4210999))) (.fork (.fork (leaf 4260151) (leaf 4276535)) (.fork (leaf 4227401) (.fork (leaf 4276553) (leaf 4309321))))) (.fork (.fork (.fork (leaf 4211019) (leaf 4309323)) (.fork (leaf 4243789) (leaf 4292941))) (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4276565))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 4243805)) (.fork (leaf 4211039) (leaf 4211043))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (leaf 4358499)))) (.fork (.fork (.fork (leaf 4227429) (leaf 4243813)) (.fork (leaf 4211047) (leaf 4227441))) (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4358513) (.fork (leaf 4260215) (leaf 4227449)))))) (.fork (.fork (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4325753) (leaf 4211067))) (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453))))) (.fork (.fork (.fork (leaf 4243837) (leaf 4211071)) (.fork (leaf 4407683) (leaf 4432411))) (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (leaf 4440453))) (.fork (.fork (leaf 4407687) (leaf 4424077)) (.fork (leaf 4440461) (.fork (leaf 4505997) (leaf 4407695))))) (.fork (.fork (.fork (leaf 4456847) (leaf 4424081)) (.fork (leaf 4489617) (leaf 4424085))) (.fork (.fork (leaf 4440469) (leaf 4473237)) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239)))))) (.fork (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (leaf 4522393))) (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (leaf 4407711))) (.fork (.fork (leaf 4456863) (leaf 4489631)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 4473255)) (.fork (leaf 4424105) (leaf 4473257))) (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4407723) (leaf 4489643)))) (.fork (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (leaf 4489645))) (.fork (.fork (leaf 4506029) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731)))))) (.fork (.fork (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4407735) (leaf 4456887))) (.fork (.fork (leaf 4473271) (leaf 4424125)) (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4555197))))) (.fork (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4489663) (leaf 4522431))) (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4407751) (leaf 4456903))) (.fork (.fork (leaf 4473287) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))))) (.fork (.fork (.fork (leaf 4538825) (leaf 4407755)) (.fork (leaf 4489675) (leaf 4506059))) (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4424145) (.fork (leaf 4489681) (leaf 4506065)))))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4522451) (leaf 4424149))) (.fork (.fork (leaf 4440533) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4424157) (leaf 4440541))))) (.fork (.fork (.fork (leaf 4489693) (leaf 4522461)) (.fork (leaf 4538845) (leaf 4407775))) (.fork (.fork (leaf 4456927) (leaf 4489695)) (.fork (leaf 4522463) (.fork (leaf 4424161) (leaf 4456929)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (leaf 4407779))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (leaf 4440549)))) (.fork (.fork (.fork (leaf 4407783) (leaf 4424169)) (.fork (leaf 4424173) (leaf 4440557))) (.fork (.fork (leaf 4506093) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4424181)))))) (.fork (.fork (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 4407799) (leaf 4456951))) (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))))) (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (leaf 4522491))) (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456959) (leaf 4489727)) (.fork (leaf 1204235) (leaf 1138707))) (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))))) (.fork (.fork (.fork (leaf 1335435) (leaf 11543085067)) (.fork (leaf 11543863340) (leaf 11677319179))) (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12214255627) (.fork (leaf 483339) (leaf 1531915)))))) (.fork (.fork (.fork (.fork (leaf 1138747) (leaf 548875)) (.fork (leaf 1597451) (leaf 1138755))) (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020))))) (.fork (.fork (.fork (leaf 14362001419) (leaf 1794059)) (.fork (leaf 1794187) (leaf 15033171979))) (.fork (.fork (leaf 15033524320) (leaf 876555)) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (leaf 1990795))) (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (leaf 1335315)))) (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11543085075) (leaf 11543928876))) (.fork (.fork (leaf 11677319187) (leaf 11678146606)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))))) (.fork (.fork (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (leaf 548883))) (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))))) (.fork (.fork (.fork (leaf 13690830867) (leaf 13691412556)) (.fork (leaf 14362001427) (leaf 14362501206))) (.fork (.fork (leaf 1794067) (leaf 1794195)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (leaf 942099))) (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040))))) (.fork (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (leaf 100065759117336))) (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))))) (.fork (.fork (.fork (.fork (leaf 112160387203096) (leaf 117657945423896)) (.fork (leaf 14698086424) (leaf 123155503644696))) (.fork (.fork (leaf 10201423896) (leaf 15771828248)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11543085091))))) (.fork (.fork (.fork (leaf 11544059948) (leaf 11677319203)) (.fork (leaf 11678277678) (leaf 12080021539))) (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (leaf 1335363))) (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (.fork (leaf 14362001443) (leaf 14362632278)) (.fork (leaf 1794083) (leaf 1794211))) (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403)))))) (.fork (.fork (.fork (.fork (leaf 1925283) (leaf 942115)) (.fork (leaf 1990691) (leaf 1335411))) (.fork (.fork (leaf 1990819) (leaf 95669054717996)) (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 11543207980))))) (.fork (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 13087637548) (leaf 109962706092076))) (.fork (.fork (leaf 112161729380396) (leaf 117659287601196)) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543666732) (leaf 98967723868206)) (.fork (leaf 100067235512366) (leaf 11677425710))) (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 117659421818926))))) (.fork (.fork (.fork (leaf 14698266670) (leaf 123156980039726)) (.fork (leaf 11677818926) (leaf 15772008494))) (.fork (.fork (leaf 11677884462) (leaf 16308879406)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180)))))) (.fork (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (leaf 112162266251316))) (.fork (.fork (leaf 117659824472116) (leaf 14698315828)) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652))))) (.fork (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 12214296630) (leaf 12214362166))) (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 117659958689846) (.fork (leaf 14698332214) (leaf 123157516910646)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214689846) (leaf 15772074038)) (.fork (leaf 16308944950) (leaf 548923))) (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (.fork (leaf 13423304776) (leaf 13690830907)) (.fork (leaf 13691740236) (leaf 14362001467))) (.fork (.fork (leaf 1794107) (leaf 15033172027)) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179)))))) (.fork (.fork (.fork (.fork (leaf 1532011) (leaf 942139)) (.fork (leaf 1990715) (leaf 1532019))) (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14362001475))))) (.fork (.fork (.fork (leaf 14362894422) (leaf 1794115)) (.fork (leaf 1794243) (leaf 15033172035))) (.fork (.fork (leaf 15033983072) (leaf 876611)) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 942147) (leaf 1990723)) (.fork (leaf 1597555) (leaf 1990851))) (.fork (.fork (leaf 112163608428616) (leaf 117661166649416)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416))))) (.fork (.fork (.fork (leaf 15772221512) (leaf 13422714952)) (.fork (leaf 16309092424) (leaf 117661435084876))) (.fork (.fork (leaf 14698512460) (leaf 123158993305676)) (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 13691150412)))))) (.fork (.fork (.fork (.fork (leaf 14698594390) (leaf 123159664394326)) (.fork (leaf 14362173526) (leaf 15772336214))) (.fork (.fork (leaf 14362239062) (leaf 16309207126)) (.fork (leaf 15034179680) (.fork (leaf 1794155) (leaf 1925339))))) (.fork (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 15033262176) (leaf 15772418144))) (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1ffe3d59424a0393c0e900efe03c623c780f24f20a11bc8fff1ea7a114408e6072303a381d790ec0076479050fff1e92a13a41cbc073003a901e000f8607c403e601f351f3c0f9f03e881f48755c85321d6a81db17a700c9e1e99864c5e96c418d1adc84cb069f0d68dde2c1a0d0ca60671027283d7908b093b27a54856d1c153a8899b522bbc0ed884e518cb0f5e9e64215b47a428e4e796b08df5e8ea11ec0e66eaea1ffe3d0b439101d541d7c876103b28f0a515de057303a2a1d6d193c04e502658f0c93262bb711d3d3d0947f7bc8187ff8f4110fb88fbf03f1bc828597218a91ffe3cd41e79a2fbc0bf005f902fd816640ff8bc784265014200a08050618bf862387ff8f3940ff407fd03ed83ffc79cc0fce426583ffc092007735d71bb9e829938379e4f0f20c79be04cb1e3c212407774233c15de36e607e78d3e90fd43c42464f0eae50a0c3c3832630fff02ed81cf80fbc0ffe03fda132c7864bcca1afa07758577817483f442cbd79123cb842d2816980bb60e7f03b101f781ffc049003baa132c6dc207e85d9fbbad9e5b21e2de40cf2cd0f060793790104015e54a10480eaa076103b2812406dc20eaf5d61ba8887ff8f2800fb607dc07ff8db98751e8fce42483ae39e498f2750fc2f20a165ebc8245a702fbc0ffc04cb1b7081fa97522849076750733073f01d080e863a4c42658233c79143bd00e6d055078f30fff021d01c881c9c073b439f01d040996f1e20996f1fa09960f1f70e70fff039d01d740fec87f978f1384878b33c7143c501f640fb40fee03fc0db99df44100178da840b03c13c218597218a978b2859d02fc017e40e80076303f10f1886dcc1fa60a640c9e1e2d215b415de07764272845a0311ce06dd444100178a2840803990db980e6a84901d6a872485972f1250b360fbe024801dd16dcc3ad51f9f3c4442990e0006dcc85d278673c4243aa3bf39deb0f0dd77ce07d41c7fa124069f49931464f0776c76e21eca786487d4464f0efa5de84c06ddf6c3ffc77d83c27422881c880e900ebe43b10f0a06dc23abe0a64ef9e1ffe3c1d43c101e280f188f1e1b7301e117668382275110b2f47ff8f0210b4805a5039f01d800ff6bc131b7087e882990d934691e0fde5e05a2bbc0eea8c9e77d33601464f0efa5dae43ffc77f807fd039d81d780fb8383a429903ffc092007735dae3b9e9dfb21d700fb407f91d5ca14c9df44efc10ea836e61c002ea5915de6f926a0a36e11df3bac1864f3be6846fa11ec1c9eeaea09caef9a0920ef1e0920ef420c3c3b331b730ef5877b8876203f42d7cc76b83bbf0eeb0fff1dec03f390fccef4609203bc7779f0fff03ee23efc0faa8490770b04906cef3b5c77170fff1dae0ea217716056d03b9a15d477201fc60ff23b9d0fcd1be418ea03ffc6c74849003923b8b87ff8233c77623bb842ed83fb876761fea1ffe3bad439881d4c0f8607db43ef3b8b87ff81fe01ffc3b3b0ff90fff1dd28ee790e7c076007cf81fed15deec520c568fff031881d040ec807d21dc587fd9dcd21ce40eb807cc75cf0fff1d44215b415de0575039d81d780f9a07f1464f03ffc0f6c84e31db884b24c9b4ee1115de3b851d9f0ea210fb2ecd60a2aece21ddc077203b683b780edc072503a28eb1075108c9e02b68d3e90ed084ce1db301da909c634f54c98a1a0d0d0a86864329832b8195e066603388347c0d2a067068f70a1f0831ae2181adc8d6f43b4aecc91a7c06a002e6395998a40eb0c76743b3f1dab0ed55d71c10e43b74ece0758839185d738d3e9193c3b4d4271bb399ab7264c50d06868543432194c195c0caf0333019c41a3e069503380d1edd9cc10e43bac237d08f607254577ba88821c8eee9d493918839a01d580fc6ebe20ff2eb9e15dee0860c3cd54a165e862b47ff8124076468b4e05a7818c40c64079203f081ff51ddcbac9488c3ad58597a3ffc762485a502d3039fc0ec40f1e03ef01fed0eea911803f422bbc08723a8a1c5936569d69a14c875b63ac71d8621e0dc39c3ffc75f8851503aa81f140fb207db43b72124c15de3a88574da1a791a7c071a0801352487ff8ebd90eac07dc5c4fa2bbc76f43ffc75c83ae71d40215b475d6077342ba81fc5193c050773730aef0577032783360d66a1ffe075d1d4a07f69c80bae287ffb83c87ff81878193c383c5d618e3fd0a0ed66a1ffe049403c101e280f188ece4577810e5d444100175a0840b6dd13ac71d65a1878193c301b6aa53873088c3ac183f0844603f54237d08f6073375513ac2752b04390e8b0aee713f0fff07e721f540fd007e6075781fa9d59439fdd544eac40faa07e803f301e140e6a04cb1d56b8ff8265815406868c7826dcc1f1e6dcc0fcf0248047c8193cda9e08028fff040f8104008740723039801cf10e843a9b5b7301cd915dee932153c3848039b2ea210872e9326feaea2215dce4620ee48aef72310aef0ed539185d4407ea87ff81fec0ffa07f61d400fce82a60dfb5a47cea0117de074103b201e480fa407e103ff348c87ff8e6a074e884e9039801d480f9ab889030f0c0400920396e0ed90fff1d3421d080eca07d303fe2e7711a7c071a08010e605706ac6da1ffe3a5e473f01d840fa007fa430f012400ee8b290730f0c9e1cdd0132c080288df47ff8e8cd0874043e043f011e80e460e4f039981cf111de3a4b44e701240392cd7d80e4a84931d230e2c8737c18ad14fc3a0c469f036780dfa0700038d04355200405811acf816550c6a8a9e18728aa140c9004c60e590fff1ce10e8980ebc0ebe03c601f380fb60fff1d14277c1b2643ffc71641fb6080288df5d01a114408ac074803aa8e8240eb2ba11450f814400a16050d18ac0d7493262868544e7032b8229a1d16741a384143582e134359c1879b03c1b0c1b9c07056c733994024802a7c0e8a874b5cc8b998820022cb96e7439c51c448e7a9092c39fa428834739c1a2138073ec09ce1d9d08cf02730e77168380d3e180a235b80e00071a086aa16557398b9e208008b2e5ce521458145e051803eb2d1cd139c04e003b721ec168380a9f73b7069e7369062a4301811606046055a433f233f90ca60655033e01a4c0d2024e6462fa1904311c237d320018ae7188875858390e0d10920e2c60ea20eff03e2b91887ff81c881cbe073b5c448c1c8706889ce6e8104c8737118ac20f304ce03948bb381ddee6ca1b9c07057219079903a58e2c80e540fff1c8c077c01ffe391803e7364f8200a237d1ffe054c1cc82114408ac072203a401d480eaa0ebe43b081d9409963997186d074d826681d2d73268493732539910248074584e73904830f0132c1ffe3986427481cc00f9ab01018ea2124dcb743ffc72fc874203e981ff1636c849318dc396e820022cb91ffe396d424b024b80e4c0e4f03a303bfc0f18b7d003bca1334710c382144e7395582002e48072c08408039e8d0d1092005d30c98a1a0d0ca6065a032e34b887ff8e5150ea607c503edae56009201dba0e0ad452092609ce1c238dfa120048718438ca1c690e38869b034e834f80d4406b0036101b000d3c0705035c33589ca1a3afdb7243ffc7250875103af2bb3837c888cf0249827386fd0b174438c21c650e34871b438e21a6c0d3a0d3e035001a880d6006c2036001a780e0a06b871d30fff1c8c01f38193c37ed1c908d1c1c1dc3ffcef843ffc08740723039981cf11cfc05511bf68e6f9c7fa1f99720239061c3ea37f90e00869b069f01a680e060dce18c10e1e10a788a1e18d121499766c15300aa2e1fa08dc86b05c3fb492821c812403b94e3dd0f90b8f842a6015340f94b5c86c373470694f0c9e1c622153071c4855102838e3b90926049071d504901c75210e468e0d2426fda1dc26304304e1b24812c50964b48d19d607689c638e3290a200651080121c610e34871c434d834f80d4406b0034f01ae0718a0edf5b53a617408dc846d42e68ce2468601efa26dd38c5076fa2739c61c124c1dbeb5f4694b049071851227706938be450f8124c71103b7e716438bb030f37bc9c5c210e461b61dc26c36077044e70d1cd099a35b81e9d0a9f6fdb062a427002738632ab4905a0e01da9326286030341a1a150ca60cae068f834bc0d2a062358ca17758200a2cbd1ffe0519028d01f180fb407dc43eaa12401dbc8493021c82738711e120770691002438c21a6c0dca053a42e6359b850f814446386e1e6143e106346b7234f80d3c070518c131798dee31829bf687ec846fa18ad0af2057a6be10513628f04014597a1b0c1b9c070563250fff039401d240f02078b03c6a1e400f2838635b7301e1570cc8aef70c9385844e70d7d0767ce17c09200ecf44e738589c2d032786dcc07854577b5b698baadb99a83ce1450a240650064f8db980f0ab7e9615d061e1c270c1cdc18c124d8cc41a6c0d40070303620373db1cc39f9b72c1f740a0610795c1981e9109981e66080288df422b022b808d81d1608721dce7070d93e1ffe34981f9d054c63c10fff1b730fce82743016830f383185ef01121babcdfa1085437ec1c1421f0c6dcc07c74248010e43b641001193c382042058db980f08843902480ece85972e0690b3a36e603f4a10e58db42cb9701e859b039e83afc1f7c36e607e7a132c6388854c6dc937fd1bdd8e0007006380743ea2132c0aa0c2126dcc347019b5215c5b3bc1001081036e60e6b040042050db987574132c6ff28490021c8ede9bfb2124008721c926fe884906ba337ef021c8c7110aa204900ee10a9f18420d1c197cc1e0c6dcc0785421cb1989bf0212501c9c074703c001e0c1e3e07936919040045972df29092c092e039301d181dfc07821be6217300996049007672dc3c0ef2b38d466f219540cc441e609202fd71d9d37b91bdd83278092037c2493e81db960501f526dcc0fcf039a83ab80fd207c71a3836a7828a8db983eac14c86eaa04901bd5a14540e64075403e203ef80fc407a55a43a1324153ec36a11bc862a4265832786f3684eb027681f0c1f3c07d103b62bf5d32628684432a8337991442cb90c54b79242ee81cf41d7e07aa5a39a1531a64410016f06840803a00bcb1326285cc02e981a0d60ce06530737219680cb80a9f6971378043a98ddf43d24dded0ec607ac45ef01121baccc90c68e6854c1bb5a1d3167b0875845ef011203262b7680342212cc0caa0cde0281897f986d01da568e0bf5e0c54866a4335a19b10cda8653032a832b8195e068b066f01a140d2c05f55b2a9b028281841e50cc4b43a0cc9374f43e2012400ed8afd742e636fa9ba621d506e726f926e9087e202480dccc76f42cb96e86859a02480dccc3ba4dce4636c373f42480724824801db8193c19b01a383497853f361f84678bf5d0b98306702e98dc91a65c2cb96e46859b02ce03c7c1f7c07fe030f0bf5d6dcc05cc02e983f3d6caeb0671b7c317a9b8fa1d040ec807926dcf371a424a039380e8e078369193715428a81cc80ea807826919061e17eba17306e1e370342a634c582002102c6dcc078458338c5e91a7c0d6e036f01be00e0036ec1ddf36fb58140c2090fa884ac18bd2d35d14fcdbe26dd6b067025636f3869f035b80dbc06f8038036ec98bd234f81adc06de037c01c0069aeb47a692d36581b7303ab9a384db983c241f85a46414c9b6fc132da2cc142420f29206246704cb02a83459820022cb91ffe061e064f017486d7e8494024a81258125c092f03930393c0e8c0748077f03bfc0f04078a03c621e381e3c079103c9012306d820ece4272815c980a493282bd2d36e165c862a5b5ba17e00bf2062e03a001d8d70f4dad50996d966092036aa1b568dac10e72da861ffe36a7039db6a187ff81f306d4e1f361ffe075c03af2d9dd6d408493039201d100ed804cb6931369942748397c0ea204cb02a806cd1a32c132c6d28072403a201db1a4c4da3c6d1a8451039101d49a4c410e80e46d26e6cfc34da1b42a1d401f3e05501b3d893219b54da0969481b5f62a1054e02b806a8d664a6b2a0e82076403e9349882b6815d00f96a9d828a70eae039a83b7d0fd00eaf03c281f540fd407c8039b01f1c092604cb1b308489c6cc41ddb1a7aa15b4139c34a35faf054c694b1002438d234f80d3c1ddb1a7aa15b430bad0c268b63f3e69521cd669aed3666c023f7a165c85ee0802217d50b7605aa167d0fff1b2607ed854fb2f99b108d8f50918d922099ac5de610e363e51f20c3ec08dcb63258c101a6c68c406c26c730fff6c750fff03f8ad8bdb19c12403b9c2cbd6304053c429da12c50a44c60e15bcd3720e0635c658c1346287ff864c50d06868543432194c195c0caf0333019c41a3e069503380d1ec3db43ffc0920d0c66c38360643e2b61b877fb60682480d81911be847c047701db50926061e064f0d7b90b9809ce187d811b960d434621ae3214f10d360521330135f46bdd36044288b1179b010c2a98844144988bc18ad1ffe05db031a01cf80ec00f1e07cf81f781ffc35f20ff735f40272b5f388a79931864f35a09a3802a798974164d0a26164a6bb884e9072f01d480f0007c41af02c17d0a263147469f01a781b9c0705649735dd03b62124d88441395ad141005165eb5d2428c814680eac07c61ae98124076f4124d9884141dae8410e43a24d7390e80cfa66b888e5f03a881f4009960a9e623704390248076d834d01c0d82c4132c6b6a8e4e03a381d241e3e35b719b5215c41d9e84391882a2a79872c124c6b403b3e6b6035b1422881d85acacd415ad14d6b90ec2d69e6b508451024801d110926305e5d373595182fa144c628e8d3e034f304e9a4ba1445885c15c58aac18ad0e00071a1a1790d5854f31e082b682bbc62aa0eee0392b56e8200a237d08220412022b022b808f00479039101d200ecc357242b6812400e8a849304e70d45808d686b04359a1a6c0d40070303620373c08723182054f02cbd65f0075958728154468e81d3662aa074542498d459a87c15b415de356943910c5543a2cd59d6a261c9262aa076d076f03b3c6aa634f5450f8418d0d6a8d6e46b7a1a6c1a7c06a0036101a780e0a304e18c10d2a025941445a90c3ffc0a2a0731039981d4c0eaa078303e281f640fb687de03f08d4dd143e051102498418d0edc8d6e469f01a786a728a9e03ccac75d4eac1f510ae4d3ee6a5407d4493e8d3ed0ae4056d03b72d4ac139c343517b1a1335a2c4d285a184d4950ada057103b72c0a5a7f4c0a5a8ac10a8608c12e6610935051a8f248a18aacd46c69d23518244f0400459721251a734cda915dec68e099c1d2e0920d43e691a62ca6a0a040045972c0498aacd41909280e4e03a481e0c1d9eb4e919b522bbc3c2cd411153cd0d269ea851503aa81db969f68aef04e7010e45df2d36624fab8f269ee8aef02ba07e5876fa15cc3b8cd3c50e900a9e18cbb11a9a740cda969c034e9076fa15d00fcab19762d9055065050400459721254092c092e049781e0869b63b3a66d48aef02b981dc52592c5b2139c62820aa0d0d208720aef5faf05cc02e90d34d15de1e6e69968439075701cd40fa807e907e781f1da384d3150a9807a0698d0bde0ad305f583ccb4b78200ac705670a0d3e035901b040d86070518bd0c41d08dc84b159ebb45c9a570400879f01001326286834329819680cb804cb1a55a10080808043321990f2f03a5347082e934349a468768827481f4d8f043ab9a19415c07574617531e8a1f20e66075503e181f7424fa343c686b0730073f01cd90aa0c7826858cdaa6924046e58050d1b9802c1ac168fe1ace685acdaa0fd085511fbd334c165f0a9e02658327824161931623704014597a14640a3407da07df83eb966181f560d3606a0038181b11a3342b79a3941a690d42869b035101b080e0cd19a4a14bb4a60e2c7120c54860368df120b3263194260e923e41a3321b090d88869b035001a680d6673de68c82cbe0ae0ca0a4a1419140965040143742c34d0d44041c036284b28810b16f864f01748ae2c486d8f04d1490fc005d2064f015c06036b8f26882b44c5a24a1d700ba4057066d507a802e9098c99b542cb92416344442cd0174890ec4a250ff024c968770fff03fd01ff00ebc121c0f533436200505d266d506550657833780cda42765dca1c6a0854c2120e7a07405fad07c763c109ce0ee7338950f9059542c091e8829901878099604ac19fe82a78680cb4225a0e2273860e2ca46681c341c44e70c5016718329065f108df5a09a34f81adc0700038d040080b2ab0695ca5069e06e701c14630431335ca5076312782c6e01a3e865303308450062801dda6806340258970fdf989707c999ff01240624431400ee10a1e6503054c02a88cf0867e2b01019fa01fb80eb00fdf63c1329018dc0bb3997cc18a967d633e8462f03afc2b82cfa20c54862e03b1acba99e22653067c68490197d876c98aca1a2d0d188653032a819a80cdc067219eb0c7810ae22f1e0e892f1709650400446f2139863c08453022a010140e9c8e9f59e38ce2d187c0c1f0c89a140176b42f78089004f5213b075803e4b1e082880144820048718438d21c6d0d360d3e035001b080d3c070519cc8ceac6752a4f04348ac608195c31770346841803d64cd5023742cbd67363cbe080088de58f02bda808a604540c592c60862ee04b143a62128c5c9010a21d3f18b258c1334c8597218a9177e11be4345ac6080ca631770258a19b80f5484a3022432ea99c2b3838311218019c441441789c19cc0d262ee62085069e5807b28d846facde466f886b2482fa34f860d29eb608dc846d4e66a7ad835aa1ad90d70869b034e81a880d6006e506af01b8c0e38046e4236a4008625e9eb66678864c0288040090e30871a434d834f80d60069e054f02cb90c54b35342fc017e40c5c07635c3b318202372c5dc0962902162e50400446f2cd2908a40455023983afd76bc24f8127ea4fe0c54b346462f0132d943c132c63c0878003e20c75130ba046e52f48a760115eb0c264a688cf193f02a78663a330743a381e001e3e04cb1992210a86652921d03bd21334193c313f1451877c999281e1563c830e5620b31df214b32f91990aca698f24bfbc0f0ab0e5021cb1058200a2cbd0a32051a03aa01f101f7c04cb0d358c77c661c07d5598583eb90872cc32214a120b6409055161751b01064f0653062921ec6165c862a597fa17740bbc0c5e075f8132d8f64132c65d232b718f021f1d0872cbbe0a12062a483ca19850ccaaf100329819640d160d2e32e307c744e703cbd099c30925faf0bde12fd0400595aa10a8085a0430195b810310ca48654432b219610ca606550657019640ce2068b066f019d00d2a068704e70237911be8b2e43152c25109d404eb0276013b4645084cd17ebaa48c42c82f0c1777811f508dc846d43dd23d79115e08be0231813845db809af574407cb846f211cd947c100111bcb2af42290115408e6bb4265348c9e05972c7ac6536865303418c81119dc8cef4657032bc0d1a069205f7217d90bd60b3e42d58a7603134141d8b3c142463d610794330a198d0ca60cae033b01a159024c04178f4133879f41001601c237a11be869a4963246690d3604884bcb0b2e4315217740bbc0ebf63d90c9e335504ce0913ac2c43ce42cb90c5485f802fc817ec0c5c076303c981f880a0e326e421502738636a10a5192d07e984e70c96064b890794330a198d0ca60cae0338819d80cac0a6e42002c6650800882f020c013503dc41fa50872061e18dc2f1e82a602a7c0aa00fdf58d287e983152c90909c0324d4317032798a6c132c153cc9220f0007c7582c07c9972b8c75009200c9e1062876a82a8b10882002237963ac854c1902ac8e508a404550239b1ce99068c8950fa2076c42658449508640652432c21f1d0ca6065902a881a2c0d0e07c9464f320e83d1a4848089025fe09960b2e43152c8650bf005f903bb244950ca48653068f83278310cc81863be10a50284841e51dbe866142a88194c0ee0868b5c7f1945165d0b2e4315217740bbc077442658c56c892cc77c892c132d901cc5b85974100111bcb1f342290114c08e60ebf03b181d110a122ebf07572baf10aa20cbf57ab875898f88c6d98f142cb90c5485dd02ef031782b4c17d20ca486584329819640cec068b0343a0fc83c2a15443c3c12400ed8050962370652432b2196134a486530657019640d1669b6609cb306633031d34248076c82002237963988452022a83afc0ec6bb5e636e8506027281dd81dbc31c518bd8edf98d18c7051a7c069e636106de0380043550b2a88df4315ac05d21e2864a300904ce0f4131b24248077683292194c1a3e1892635e84cb6303304e604b0490076f0132c193c31a603b82c6941dbe855062690a9f626b2e9618c13085826707688200a1a780d860dce03828bd080826b18218ad04b098ab840c82480ecf854f199f822c202e8273076b82f282778fd0414f10a76b18d420f016e1827c10056312095f421404138597ac6080a78853b44afa14980b9416a240162cbe0ee88c9e5d0f0690432a833380ce4b8a20a9c6bfe0d3c06c30382812c5601812ca09ca3b3e0ec00764200504014236a7cd0084c12ae0a6cafdf342d062a4313218955cf88bff5c1f0400433b01a2c14dc853658ab817d9230c051e02a30151c5fcc1032602217d2085014ee0a9ab8fe139e896e0a9c05290a6d11a645ff81804324c116722a3314e02a7311a82a7199f83a001d8c49e091680eed209b0c4d04390e4b08df4315a35b80e00106342bc815e82c94273987342cb90c548d1f4348a194c195c0683034981a345fb417da609641e6333ec46a08028b2f429e2ba7c29dcb2bc200c132c6250311747cf83ff862448511028902878099c30aa079fb0b1988ba176c0e7c0760078f01f78193c30ef20f3062645ff818050034237d0c56b10b42bc815e8621c30aa42c9a144186cc144c143e30d90b253108450f8c2cc831cc3d0597c124c139c11b60f02078b03c801e500f0e8ecf43bd2c351139c04cd329d06b04359a1a6c0d40069a03818373d82c4c35161868d3e02eb017608dcc19850cc686654329832b80cb2068b0342834b8cbe4c1c578f4c3690bb60e7e03b083c7c0fa00fbe07f701ff80fdc855161b130b020f330260e01305e186a234f81b9cc24e0e34c2d208028b2f4372a373d0dd0869b035001a880d340703035981b140826846d42130802c258cc19d60bc1002438c21c690d360d3e037281c1582ac14e50dca8dce434d834f80e301002606306b558368d6e982f309a8331ac25485ac18ad0f02078b03ca1e1f846fa18ad0af2057a03c583fbc0ff207ec42ca215441bfc8700434d834f80d340703612d30711818aba581a7c0dce60b1112d3263197b34a5070560b12f1a512d0bc305fb822cf069f011b508dc86f8037e81c00e64c3ffc099c1e7a60bec19e0800b061165d0fff03c181f140fb687de03f081f590edc85d204e701f510aa204391838b0678c5086238267077882880144820048718438d21a6c1a7c06e5604904ce0f31058a02c5af1c82a88ba586062b05e069f0373982ac1458145cc136609c869e48cd234f81adc071a175910d58597ac138401604014597a14f10a76852202918bab82d44c074200cc0b40920c1220cc298da432998d183b7232798214ba6d0aa2069e469f3031848f841e50cc286654329819640cec068b0697014d40fa8ae9b434f234f8603407d642a8835b80e00071a178e90d5824801db9087205d20fa904ce0f3305d2178f2f63869f037385e8462ca0afa0bff180fa47242ac417940afa150a086c0438082704e30f61062a45f72bc20d814bc50878c124c24b4bab608008b2e424a98ed88b4868b82670f2f88fa100282290115576bc10055e2c2cbe080288df4236a11b9395cbc6e11be8d6e0363836780dbc06f8037e81c001c3c2ff557fc011f509fa663e11be847602782e298315abc490b288630027f0bc602c34142420f286614331a194c195c0676034581a1507e42cb90ca88658432a819640cfa06875fb7040045372682429b415e10b24bcb859f42fb90bc805e5335929235c870400446f23ffc080c04070204010e808e8072207270397c0e640739039da1cf80e8204020202011c0099604ac02460bcf00a122f9817da215b43a3607354577815cc0e4887384272adf497b1214c85f5c89ce0392215c979f412400e48af9a480121c610e34871c52f481a6c1a7c06a2039c22b7c0d6006b80f9a01cb909c415bc0ad995a594918be5d720c1338394c100511be862b51678bc3044b42f1a50b20a48c1a7c046e4236a11f55dde06c70365836781b5c06f8038001c6821e284870230812200e5c872d428a2104d0b2884e1031f013cd395c841c020c818d53a348544025ca19140c1604b557b50140c9eb419cd0ce88653032a81a2c0d08069432f929235c830735579d2bd550ca209cf024801c910866aefa032da39b9195c068d5c7f2f46024801c91086689ce032d2196d5e5886530657013340d0606930346842a8395c667c0a0e0490179587248597abb350bb005b80a7904e01062872d82150bcc82198865c432ea194c0cb20683034981a38cbe447c10d268653032e10cc82f5814a02a4cbc783924144020048718438d21c714bd2069b069f01a880d6006b80f9a0a0957284a48d6994bac82cacbc5023ec117175841a7830ba899e09e014525c9012c6129c094f5c89184f0c5725e920052ee3427e98e98330abbb50ca605e430a706b546b721a6c1a7cbbca080088de4597228b8145e075302f6817d90d1686530330819f008ea85880a9105515d591002438c297a40d3606b00237222bd62e41b080e28070542b72164176d046d8597219850cc68653065701a2c0d0a660a13dc26be1a7c069e30bb08df4315a35b80e00071a023ea47282ca42cb95da6134611be846208849bc88265aed08667819cc094a135a16bc134e0b5085220a790a9e064f28908267074a8200a2cbd0d3c06c306e701c140b5092e342eb014ed14bc05ca0209a107825841d115d7885095d77050708d10cbe465fa19810ca60cae065781a0c0d1a0cef41f908df5745862b823ea1184209c2978209cba6c11be929309438ba6108dc846d469f035b80e0010d542caa1204091011f60a5a052e02d421498209c1005086a086f08270705038b2e85846fa18ad0e068705434d834f81bfc0d6e038d043550b2a858202c08435823ec184859f418a918bc63ee165eae7d0e46a18a50a76853c42e402db82d4448e0597c2cb90c4a8626460f11cb820022cb9193c05cd05cf866845ca42e664517014600edc8faf43d821eed0c0608bf03080b0c4311c1001165cae57172c224bc1d9c878843bda1df50c0608bf03080188d221a6f025cac2cba09201dd2167c868343298347d725c2b780ae21dc60e70872d43972180c0c20188e092011110c97076a8200a2cbd095204a80ebf05a8969902a78193c0aaf5c4d0bee42fb2179500a41001165c862a428b028b80f8607dd03ea214d133f686764677233bd0ca60cae065781a4c0d1a06922fc72a850a2907b8566104008597218a95a8a2e1c42fc017e40c5c0740126484b24310c1001165cad6c170821254092c092e049781c981dfc078e126518a08265ae0e83069188820022cb90c54ad8316f98a1f05bec8516051701f740fa88faf429a256cc0cec8cef45f72194c195e06930349018990c4a8c6e314328864ae28706ce1541005165e862b51f2097a45b8c10f14c70863d01a7c06b20361811b908da8466023287335082686b5420c810700d3606c906ff016590b2a858a031aa18d80c7c063d028a212ec1e7c04f4039481e645b8e07b243de2180c222e250942d485a882b81aff82002100511be8b2e56c221a6c0d6006c20376037b81bfc046e4236a22bc08c604660232811f50d6c8d6e46b7a1a741a7c06a0037181bd80d3c06f103758104d0aac0419020e810705b3c8516028c01f510f60857040f92d875255015c0165e87b243de2180c333e0622430581838183e2d8b488b816a10a60291f0908a2c782b4418a958f687e4431b19b18e8d81ec91f9ea37e5af0237e11be8e5e03e183e780f8ea4c816b72b5d408da86b0434d81ad40d762d5e08fb08df4231811f50d6a869b03580b5b42374514d443422bd0174141809c604e20af483d780f6008df56a5a34f81adc06bd023eab57850f8816208028b2f42318162c08da9f85435821a6c0dc406f0037a81c480aac056942e40b535084a14c2091690a753f706b20236ab51950f884660f5d1b333bb70400446f2102408140452022a811cc1d7e07630757215c05a70850651291b4e428201d390c0606264b051913820022379598e84090205011cc1d7e0763064f06d7c153c0aaf044f0132c333e2d1c565ca15440eb0acfc074fa403568cc1d694f5a1c1b0c4b08df51f2097a408cc046d435821ac50d6486b3434d81a741a7c06a0034d0353c0d6a06bb036301bc00dea0712071f81a980d9406d606f781c1c0dbc070059bb08df5664a8f904bd22cdb0236a1ac10d6286b24359a1a6c0d3a0d3e035001a681a9e06b5035d81b180de006f50389038fc0d4c06ca036b037bc0e0e06de038001b101b9e2a3408fb08df43152118c08fa86b5434d837b81bfc2c7b431b080500e9c85f6430181a2d0c448653030718c983ad29eb497bc18a9595c862e03a00327965e464e026942cbd0d8607050c5929428c8a4b2e909c61ee2259293c2080290f14c7a034f81abe06b203720373808dc846d564b1c0a9646043c51a7c069e03568357c0d6406e406e7011b908daac974200a237d08ba19770209a11f5084e06b5429ca1a6c0aba64ae08bc840142068107425c605394298a118c08cc1ccd4c7c12b78200a237d0a98055102a98aa1008dc846d445f0b1e508c60465023ea35b91a7c069e0ebb04138315a1618bb84ae8d57f6ac2d162a065ac58be0401446fa18ad587c8487023087f393fb88514431e81b710dba869b034e81a680d4c06ac0209a65bc083812ee11be8462027d1177820022cb90a2c051807d7a1ec10c060ade40f7050a0200a237d58842c3e4244011845866869b034d01ad40826841c0c59234f80dbc06f803801cae846fa1188094c18c508fb0401446fa11f50d6a86b6434d81a740d560d5e022f21034467437b81bfca7ce236815920f968c9e056f202e8200a11745830846115c6a104d0aba069a434e21a850d36069d035101b080dca06e3038302cbd4a1405a84298a4d68200a237d08fa86b5435b235b91ade86b8434d81a741a7c06a0035101b080db80dfe06af01b380df8069e080981b200e3804134fcc0108c57f811210a292bea0c5708df4315aafa1573a29d7023ea1ad50d6c86b8434d81a740d4406dc06ff01bf00e380514427f0aa14ae54237d165e862b42f88af190910048702430af3d55a0059446ff237fd0d36069d036301b340e1a06d6025a0130d09e684c642e3818c05efc2cbd0c5685f1028a27f390db88630034d81b18ca9c100511be85f1023ea1ad50d6c8d6f434d81a740d4006c2036e037b81bfc06a806af01b380db206fc038701b2009682ba8028a213e809fc08ce4211880114a142f7e0c56850a14e08a36923d81652099629d515220ab290a142b8a55ed062b55cb265dd571a8d3e031f036b8279c237d08fa86b5435b21a6c0d3a06d506ff01bf1572c237d09101bb632ef08df42788acd508ba2b6c15c0811f532ee8d3e401504014597a1ad51adc8d6f434d834f80d4006e503798387c0d3c06f103828104d155c042714a1814e90abc85b10c110401446fa18ad163c055d15a7811f50d6a86b646b721ae10d36069d069f01a880dca070e038981c800d3c1013038e0104d0c6a8427159d014e90c9691060c3904014597a118808c219774209a34f80d34869c470f01c8431d2869b034e81b940e262b3a0325a18710b9011060a750b2f42f8817c1220c05c60a750401446fa2cbd0be22b1854e0a37b91bde86f8437ca1a6c0d3a0d3e035001ad40d8c06e2037301ab41a9c06cc0386011f5096a045e4cb7811840838041d55ff0401446fa2cbd0be22afb42440118440148594469f037f91bfe869e0372037380d36069d0209a1b180d94070b020c81070083a04b5025ca2f3d167e05b0535d08df423ea1ad50d3606ab401908df4315aab8408fa86b5435b21a6c0d3a06d506f7037f80df82ae514e0816510b1c863009e7062b4279a18c015fe480e11be848802308ab6132ee8d3e06d701c002b9213ce0802aad002ca237f90e00869b069f01a6955ec18ad0c7c29c14279a1be90d4436be080288df4cb58aaf00a2886dc436f21a6c1a7c069a035a811f508c21d59082708df4315a13d0090e047d435aa1ad91ade86b8434d81a740d4006a2035281aac1bfc070a037e01b200e3804b51542816510af82926079f03cbc40188aff031aa46c018fe0729064f0a389552aaa9614c3879c84ef079694c02a61d0bca0bee4345a1a310ca60655066f819cc0d30063a431001800187c19010f5d1cbb0c5708df4315a1ac10d6286b24359a1a6c0d3a0d3e035001a681a9e06b5035d81b180d9a0d9f036901b880de006f5038181c340e240718071f81a980d9406d6037a037bc0e0e070b038801b780e0006c406e7811f5090a2a3405570132c54a21fce428a27f7109fa063d025a8a4ad524c13b80a142a4714e0816514014998f027881ca45486a7ea53a829d51520a1c981dfc0c9e511d08de54fd211d00e7a0e6e464f0a5fc0e52a9830c74a802918fe057c535b04014597a18ad08c6058b02ca2a81153ae8aff0aea818d538d8aa144a2a8104d08ba0525150e016a13386911d0222aa8690b6212ca220c052d0a750b2f42d42670d0942096e02ec05b98200a2cbd096a044d4206874e10a5c0444030c015a50b50855c029d216cc0b6004b909e7062b42ab07e155382058642b4a14510c60052d027d861b85570132c155e29f2427e8663c0a28a9c10b29062b425a8a75453ca1fce428a27f7109f6063d149583cf8539a84e21e5d0b2e4315214285382059442c38163009a013a114730a73509c604e20f5d04e31ebd1fce457f9fdc864f26c38315a13f4331e1455028a216510c7ca726527a84ee02850a51d4e3410050826845d53690c9e14e00a704401484f152491ca30c5704014315aa5fc530606355005231fc0b18057c14cfa51540826852502b021821165e8b3f02d8814c429d42cbd530e85e505f721a2d0d188653032a81a600c7485fe0c7fa15810b7494de11bc862a54c02a65c18be8d2e432c81994842c23790bca0bee4345a1a310ca606550330819e80d300475431d217f811fc0560428d854383152317d0d269b97332d062b431e018f855fc48747a741005165e862b422e813400826846114ab013cd0c600636031e018f82742059442af2161c331e052402d4216e852ce295b14af87eb83152a585332c0c5f44f7013e03d141ef509ea3d3a52b607bd47a72184131a418a9332c0c5f4c9508050fcb410050be204f10c74a62594014858c0225810940848055d029d21370220c061c3bf107cb43e4a32783298a4fa165e8525029c01490454a16a215bc83d20c569fce428a27f710c6c04fb027e818f4096a292b1496a1f2d0f9287ba464f02b79493c9eb0193c83820802a114425c210682224653097bc845125c011124f58657211be8476023f0327948e42cbd0b6005b6096508df4315aa2050a1404800241813c009e42013023721ac10d64869b069f0353c0d9a07180380018d551ba84cb054f01e8051ea8fff077f01f0c0f9a8f9e07af27fc52ee80551027181f2d0f92994c030182b7831342cb90c54862b546f27fc52ee8059442a98161c0c9028da136181ca4511c28e342ee82ef820741eaa4f58074a03cb2138c333e82661ffe1e7a1ffe28d94bba079e8cc4040187ff81e7911bc862b4ff8a16510a980648143e0a2e109920502028303cbc0f40079d43cb23cf80e52074a03caa62b00c0604c44253011d50c4c84a30797211801a3e8610088604d98200223790f3228af42030101c08e807400d998735944323cbc5142855203d003bbc51441aff07e781f910f64994c0271a099875fa8948200a6620165ca89b42cf01d8c99d4a2382b8a28940d7f81e990f6484e32b790400446f2114808aa074e42719b4e820022cb9092a04960497024bc0e8c078e2c0b078803f2a1f2c0fe8075a3a37232b520d89ea44f56a879143d015c03f2c2b7c96c42b780f100faf03e581fd009960a9e046faa1a10902046e435821ac90d360d3e038c01b7941bc237d165e862b42f88a0f90aa22844141b014510db886dd436f236fd0d36069d069f01a880d5c06b5036301b340df606ca038581ac80e041f340237211b50b2888ce447f816390c9006300b0427c68315a1c613f68869b036e037f8e5d47fe00b2c851446ff213d00d360718506b0514427a0100511bea7c40237211b508b60481022e023fc4f5a27ae13ed08b0d107e0427141222b7839c418ad4fe484fe031aa18d815bc0b2e4597a1ef90f6886030271094250b3005a913fe01fad0aa21252086aa440c0b2c8d3e06ff237fd1abe0dce038281c440d36069d029da16a10c1206c6036681c780b82110a025a1f9f8200228fc0bc8233805f7210310d18849d032a81a24d3fc2b780f7c8f4f43da2180c09c411a553f189f4d0fd686360290094250bc8049d32190b2f42a8843551a7c0dce0382814ed0a7285b22367062b4809a13f01a7c0635437e81c00edc42cbd0c5685f1031aa19280b288dfe46ffa1a6c0d3a06c6036501c2c096a12bc4f5908df4315a1ac10d6286b2500021a6c0d3a0d3e02a881b180df606ca038581c003b7006354e85a13f8090404b5108a27ac856f07f2856f075a856f079d87ff82b783f8c3ffc47c825e9134da119408cc270013a08145109e8277d03fd01ff00e76075e03c601f340fb60f7f427109e4c4e0a90da165e8fff022d811b90d6286b3434e81a800d460dcf026589d710a98054d02a801fb51f9c8523022104b8c0a78956c107d062b53b0a116c08dc86b1435921a741a7c06ba037a01c004ecaa76c42c1816000c6a86474df1040142422165108360acf02b282af937c418ad4d84a69d032386358315a92644afc863542c1a5a28315a116c08dc86b04358a1acd0d36069d035001b600d7406f4038f01b101b9e274804ffa191c4d848aaf4e79062b47ff813f80c6aa436539e297bd31441b7949268d3e022d81ac8237418ad1ffe04f41382a116c08dc86b04358a1a6c0d3a06d8037801bd40d7406ca02ab09c540f5284fe031aa18d84e4607ed42c28110824243ffc0f3c862b47ff811040908863d025da1ed9093606031284a28fc0bc893f6165e862b425e027fd18fe06470325015a10a5a05a842d48667c4d8c9c8f45ff8307c311418ad493225af031aa97912bf41bb91bbc869b069f01a680d6a06b20e66846e8b6b215444db6062b42f8818d54afc8583022d811b90d6286b24359a1a741a7c06a0035d01c2c0e20071e03800373c09088594422082b3849ba05e803048c7e8315a18c009fc2499422d811b90d6086b24359a1a6c1a7c06a006bf81bc00dea1d0b4362047ed0a5a0a6f025584b183152317d2316632223461e9211be862b5355218c009fc2499422d811b90d6086b1435921a6c0d3a0d3e036301b280e1604b5123ca742d09040582108a015c03cdc18ad1ffe063552bf2116c08dc86b1435921a741a7c06ba06ef090d940008583240b062b42f8811b50d6086b1435921acd0d36069d069f01a801a9e06c603668367c0db006f0037a81bec0e2406ba037a01c780dbc0dde038001b101b9e0514427a098c54000854c132a899c00c6aa57e42c18116c09088442043f899a82aa418ad0c60064a0e85a15a90b00155a08028b2f4315a18d54afc858302068116c08980484420d81104083404b4132b093740a7485a842e2017052a1429bc25941005165e862b42f88182c0c8e0635431b0160c0b28858702b30990108b604844221021fc08360554429d29374c63496a0165ea4c81255093244b028b2f459f8186d09f42632426482f78402e18aa0ae01e9a1ffe07fa03fe01cec0ebc078c03e681f6c4c3e90da08028b2f4315a18d54afc85840242294f8083446ea4c14261c124ca57e8315a116c4c2e056c4325058d8597a18ad0a5a05a853082192841be15aa0c56863542c6815a90aac85844a7d062b47ff8182c0c8e0635431b0979108b625ef02ab097d00908858503f6a97d50a5a061b42a68808909f404c90f53058d0ad30401420d0447012bc84db0c370b2f42c2094f80a4a05a84296a58d838c272290d3604650358046d8200a2cbd0be225bc0236a1ac10d6286b24359a1a6c0d3a0d3e035001a680d4806d8037801bd40df606f406ef0373c0826852e02c6815a50aac845c02c2094f80b50861902e10172413fe853a429da10a5089405210aab04014232811980826869a434e21a6c0d3a06c2036c81c4c13fea50a0c370401438ea1c790d36069d034d01ac480ac160c4b1825a20236a1ac53258967e080284650567a2dc8200a2cbd0d6086b14359a80010d36069d0350015440d3406e106e78104d0a5c24dd02d4229380b8414ea165e845c023721ac50d66869d035001bd00e3c06c4129f016a10b8405c9096304014315a94d808da86b04358a1ac90d66869b034e834f80d40069a036301b341b3e06d8037481c340e3006ba06bf01bb40de8071e0355037780d880413431aa3ffc4a7224364200a2cbd0be205831000295380908845c11f7a297c084a05a842280449c49341552080288df42f8823fc4a7804b4129f88fbd14be0425021402f7c098a09ff42681e1a8cc2a449c0c0e15860be2044302200554829702abd1f7c14902d44100511be8b2f4315a3ffc08ca04660209a72280d34869c434f271a00c6a869b034e834f80c6c06a9035801af80d8406e0037281bb01bfc070a070f81c740db206ea0237227fd090208ff127b815c01f9ca50a02d421760096485b605b78c7e84a7901a8315293e80c448d1f4348a194c195c06931250a1a3418be86420bed0bee4d3fa4638346418a90c1c1c9918bf0594486aa161c159c054c1268a154526c42cb90c5485f802fc8622846f218a909d404ec07af2180c269c1001165c862a4517028bc0f8607dd03f00649c2a442cbd224e053a42d8816c0c9449355224e05d80a750b2f42d4229380bac14ea495424c81264893310ae01f52499404cb498f05700f0905700fd305700f8f0b2f5258016a10c12192842f102fb90d16868c43298195449428689125c24428cc1c17c4466e85e850142126c0ae01a7f451f87e482d48449c493424a9519ba1308228415c07e7c2cbd49428653034582fb90bc4192845b7895e8597218a90d060693059f2317d0bd483120bcc4846165e862b52240191c0b5085a949210401436e2406436f410050c56a46e0236a1ac10d64869b069f01a680de006f5036f01c0008268514427f019280ad4856c42ab214b848f285800b290fff03fd01ff00e76075e03c601f340fb607a947e72132488c4100511be8b2e47ff8119408cc0413434d271a00d362435435801b701bfc0ace023721451090204fe02ca01ea50ff407fc03c601f340fb607b647bfa132409c6060305ef02a78333e05f6431121a2d183e445a080288df47ff8186048542435452f814b40826869a434d81ac01bfc046e4236a1204159c059402b80fce8200a18ad47de869b035801b7008da851442328192847fe104e0802862b422e071a008dc8413435821ac908ca0a5f034d834f80dea06de0870856c8200a2cbd0c568fff118d81cec0ebc078c03e688ca4467423db51f208fd847f08630030a818a10c4e85b102d427ddc0b860514432508ffc08268465377d069c469fa71a00d3a06a0037b01bc88fcc8b2547d07396080287144717a1a6c0d44069a035a10158200a1a680de006f50209a155808ca15ae165e8c2e10d608e802d441c0d0e0a8706434d834f80d4406b006b701a84e7c43ffc0fe2a3851164a8ed90b7423cf471721a800adc0fce42ea22a587ff81ed90adc0fce42ea018a10c160c2f07bfa13844786a3240d67046d445f08b0d107e04ac1152a1a800db60dbe028a213d013fe84bc441904014597a3ffc473c23a002d421c0d0e088706434d81a740d4406b0038981a8408da84134232018740adc062842ec8fce830288a14313c1005165e8fff038a21c551c5ca1ac034d81a740d401ce10e6d01c0c0e3c0dcf0236a104d0b50912702138181418fc856e02d8014e87e741005165e862b47ff818c046cc8714438b238b91c5e869b069f01a800d44069a038181b780d8806b40209a145108da842602138191c0c92056e07e72861c0b508bae0963233f0200a2cbd0c568fff11a2011b908da845c02b703f39469c8bae0314218a50c8e061605b701451458686de4213834f81b9c14ea165e862b42d421c0d0d3606dc070f814510c1406470c4f062b4359273851a7c064721c90fff030a018a10ba8056e1f9d08df4240a16589320b2e8200a17c40aa886ee46efa1a6c0d40069a037d81c04082699780b292155518da265822d811b90d6886a20717a323835022a5822d811b90d6086b3434d81a800e0606c442b7040151732103408b6046e435821ac50d6486b4434d81a741a7c06a206a781bec0e060718035d01c780d5406de06ef01c001c5e0514500028bcd11be862b4318089d90c2804fe0e85a72cc09040582117a21138228417c42aa42cbd0c56863542c18121123a822eb117485a88302842b863f476e1185c1cb323f1062b514688b810c602276430a1fee915028b014592858345b3041342ca2430434d48b4508ca10c002ea88a950b2886a0037f058e8200a104d0d3486a1434d81a880d84071444a9062b50c1218d508b807184ddd846e8200a104d2302233a0802862b4236a1ac10d6486b4434d834f80d44069a037801bd40df607180380038bc0826863542c1816510b1c8c2e1153a189d0c0c155a185c0a5f0ad70401469f81b10082684aa09630b2f42d4285d50e0687044382a1c190b06069b034e834f80d4406b006ff01bf01adc06a1023727e8c236c2cbd167e227610baa18140b0622850fd9062790d6042b818fc9202038ea1c791c7c869b034e834f80d6a0712035887cd0435c11ba11be862b431807eed0c8e0646028a21b791b7e8d3e035101ac80e04046e42408594836181c150e5c3ffc0ff407fc039d81d780f1807cd03ed8132c44aa0514436e21b790d360d3e0381a1cc827a22538383215b8200a237d1ffe2165422d8120408b807b65105a1c0d0e088705438321a6c0d3a0d3e035101ac01c3e0714036c81c4c1adc06a10236a104d117c1ccd041f811900fe28f7f427082a78165e862b511422cfc4456864737bd2182430e818150d0418ad443c860b032381875430489ff42dd018d8097887560c54862b47ff8189d0c50860a4318018d813fe84bc0256017641f9c9fa24ab20317d0c2205ea090521ce8315a2a7843108630031b087010b7421f0082c010050c5087144717238bd0d3606a0035101a680d5c06b5036201ad00826846d4232073343f3012c608028fff0305830bc185c0f7f4270887840826869a434e21a6c0d3a06b006af2005841f887311a7c06da04ffa12f043aa046d4359a1ad10d4006a242bb08be031528728439c8cae034681a54b18c19a00cea665e0d86071642b7062a50e2a4a590cac99fd34a504004939810310938127c20f30b2f42d4218144340a1ac0857031f92404071d438f238f90d36069d069f01ad40e2406b10809811b5399a1876080287144717a1a6c0d44069a038901ad00826846d42328119030ec1005165e8fff0df12738439b40627469f011b508268e2e471f01194084e06a00893831f90fe28dcf02f1016c00a740bee4aaf0fce90bc218282ea018a10b968714434d87088597a18ad0c6aa175438c21c69167e069b069f0387c97643ffc09fc10860f5304014315a18d50e308719438d21a6c0d3a0d3e035801c4c0d3c10130df1211b53814187608dc86b04359a1ad10d3606a0035101c0c0d880e2f0597a4160377406284258a17242d443ffc4120046e435821ac50d6486b3434d81a741a7c06a0036301c0c0e3006ba036501c2c0dbc06c4028a2849d0a0c04e303db280010a9804e20271884cc1ebc07b80af483db80f6084be0c568583031aa13f03d7412110e9c1d1b1027a1005165e841a08db87b2820022cb91ffe2119424a81258125c092f039301d181dfc078c43c701e44c5043ffc421a2115504b07b687ffa10e8597a18ad0be204ba44b7a18f495d482f83db480010a9804cb108221cc40ea607c303ee81f8106bc2cb90c54a0fd42fc018b80e80076325cf20fb41d71ac117dd0f9e10790121141ea07c942218f2f8ca6018990c063d7a0c56858302c1018d509fc04b5106f0f2f8ae182cb90c56a0e242c1818d518fe1b0042cc20538e85a18d840a0801a155e155a11be8b2f42f88160c090420cc495d096f8315a833d0b060635463f865790bc420cc0f331d0b431b0636883cc237d0c5685830241018d5097484fe096b209b33e10b2e431521a0c0d26069908b30b3e87ff81fe80ff8075e03e681f6c09960b2e4315a3ffc41328d1f4348a194c195c0683034682fb90beca0a142cc01790360087ed43cf231fc0886063542c284848315a3ffc400c908f031b043883d4c18000c04801a0c4c862543011f9387ff815304000073b03af01f349744237d1ffe08af022d81204410c073b03af01f3426101eda08008b2e502e8818109c62062103c881650a2c0518030181899221e156a165c862a47ff817e00bf405fb0316818990d208691432a832b80ce40cfe034081a3409a6855a42aca14100afc854002a08bee8301863c831341ee01edc07b040b30400459721254125e5d1e153c815e36661eca409e202e10288132c38ba1f93385504cb030099f085972141809c404e307af01d380e5a07ae4e8d8404d0f648d3e036f01bf40e0010d54e85a14510aa206360edc213e80f66a02242b101e853f26844802cc017902326917e0259914a846f218a909d404ec07af2180cc87c1aa80d9606de0228225bd0982145211bc862a500a017d90d168653033081a4c0d3204754fda8c5f82fb27e5823281a2e339a18aa11be84800278011b9096886b0434d86c68ebb045e82ec11b38315a1c000e3410d60b2919f4383908ce08db0401423201098098a27fe0c5686b043592417d0d360d3e032501c60c274237d0dbc8dbf469f01a880d64070232c308df42400120c95cc237d3fc28d3e0e85a12040b00046e4358a1ad10d3a06a20388038bcca7c1ac80e220716023727d8c313c237d3fa68d3e0359011b5090e0488028a24bac2ca4237d0dbc0700028a212282ca4237d21be1fbe469f01ac832ee046d4243814510dba8dbf434e81a881bde070202c305948315a1b780e34638e11be9be24e70834f808dc84813a1704f93f4307184fbd8719846fa1c510e2c8e2f434d834f80d44069a035a81bec0e0006b40237211b509021ccd240715a60bed05880c890604322b04014237211b5399a1cf24fcc0108c262c1005084c233a0bec864448f7068b8597a18ad1ffe060b04e7072643e7085a402d3018cc0e7c07fb4fb1076283e0c237d08da86b0434d81ad40de006f5023ea15580b1615aa0d36069d06ff01bf0901c100511be86dc436ea1b790d36069d069f01a680d6a0710035901c5808dc846d4313a73cc08268461023ea117030547cec3e821f5e42851f40846fa2cb93e7a85bc05bf830780bec87f34345a11980ca6046d4330819b80d6086b2434d834f80d6a06de028a213d009f604fa023ea1ead08fc04c042239065828607cf5183c1ef00fe71c1c42718f6f82ba01fcd3c543dbe3d14850c028707a6cf99411b93df411b611be862b4e6987c850af4057b0f1f076281efc9f23460f01fc108cc046d4dde056a8e0e2138c3dac1005165e8fff0f8a212640934078d480121c653b14069d03bf21b4c26ec7ba43dee8651064f840090e308719438d21c710d36069d069f01a880d6006d3038981a780da006b80237211b5399a1efa0ec507be5183c1efa3dd4237e383884e33d470fff0ec503dfd3be28fff060f01fc508cc046d435821a6c1b3e06d223371cce20270b2e430f076283d7c85bc05bf030780bec99fb0345a1a310d1a8653032a832b80cf00683034481a443d868c9f080122bbc0ae80719438d21f950e7007be434e834f80a6c9aa3436981c4c0d3c06d00d7e9ea287ff81cec0fe285750f228fce8597218a91ffe0b3e4e0e21a0d0d0884e30329819540d160d1e02fb219000c26856203db2327c20048719438d21a741a7c06d3038981a780da007ae4200a13400f2c98e549d0812a025ae104e165e862b47ff817f40ffa9d8a03e127a410ae807f54f1507b98f40230780fea84660236a470026f42cbd0c568fff0f2fa17f40c64074103fea79843cfc1c1c427187b9846f2237d165c85bc05bf817d90d1686530330819b83b140c1e03e121fd508cc046d435821a6c0d6a06d2026f213d009f604fa023ea1eb508fc04c04224847585778746c3f5478ed1ffe1cd30f2181cec165c8fff0ef9216f016fc0c1e02fb267ec0fe2868b434621a350aea0653032a832b81f9c8678034181a240d2205364d6a9a948577815d03a3607e54f1507b287ff81fd90ae878b211be862b47ff878a50af2057a03fb216510e008d3e0359011b53b140f7e423301fc10f6a84e3383704014597a78610932049a0f11076283bf4786908cc1e1c0f130635438c21a6cc96c706d09c61df208da91c0137d0b2e4597a18a91ffe1dee0e69876281efe9df70236a1ac10d66869b035001a680e0606c40ef9a77c90b7405bc0306016a10bec8c5f4345a1a310ca60655066f819c8133e74da0be063de1ffe046603f8a3078ef9477bc1ffe1c1c427187b68e7b0b2e8597218a93b120b3e4341a1a110d0c8653032a832bc0ce2068b068f019c00bec86400eed0746c383884e30f65062a4315a76d808da86b0435921a6c1a7c06b506cf81b480df60718071f81c003b14061342b10317d383886360271818d50f5c88df4ede813f008fa858c397308df4315a11d83b701d430c6b062b431812088ecf276280c54899f062fa70710c6c04e30ed0876990d6a8d6e434d834f80d8407053b290401446fa1eb908c404643995069e469f075ec3d7411b90d6086b3434d81a800d340703036207628133e0b2f43152317d38389d360271816a10bac04b1425487ae82711c698597216e80b7805f64345a1a310ca60655066f819c8183e75f60940104e133e1d1b3ae9062b46b701b780e341d480c6b04014eb108df8597a18a9183c060c062fa18d83a5a9d424eb507500236c100511be9d580eaf81ef908c804620209a107008b61109316504014e66a11941adc8413469f01070c594237d0c56869a434f21a6c1a7c06dc06ff035b80e3406354ea401ef90b14046309248594846fa118809f8047d42400514827e119b8597a11b90d6086b3434d81a800d3407030362074d82d4416280a5c15b2080285d80259212c5093604a00b018104d09501eba0802862b43de21f9508cc046d435821a6c0da406e2037a81c600c6a858a027e015b1137e84280a61053236671d054e8b873ac236c100511be84260230811f5090204800e85a34f80d860705082c04b18315a1b780e00071a028a243802ca41005165e9c7a03142189d0b6205d5082c273680e068413434d8387ce79c11b9399a11b60b780b7e0cfd9ce4822e860a8200a237d08fa88ce422d8357932a0104e0d6086b4434d81a880e060e2f082c062887ff81cec34b03f3a165e86b0435a21a6c0d44070307179bdf8597a1a690d42869b035101c500e0c6f7e165c86584d29219640b7848d208c471ee080288df42329c7d8e3d84138200a237d0c569c9142a8872b8082684610232811f50902048002ca214510c94163a21c216520c54862b42f4819000c9610ba18bf06b44e5121a880ba80e2f0c5108df4315a11b908da845d022d811f5090e0488028a216510c7c161a165e86b0435a21a6c0d4407030717816a1175c18a2165c8693434aa194c195c068b0342856bc2fb4237d25267026165c920b167d07160df1217503144100511be8718438d21c710d360d3e035101ac00d3c06b80237211b508268463022d847d8200a1c511c5c8e2f434d81a800d44069a038181b100d6804134cb8210702374237d0d6a11b1218d0c1f383908df434d21a790d360d3e0358035b808dc846d422e0118c23ec100111bc8fff02290115008aa047203ae01d790ec007640202811c4376a0eae4e20870d109c00b2e4e21a70710b7805f64346a32b80d226d8a36ec11820c4b0573057781d690e8884e50e0e267d1383615b30312a2fb90d20910b37971c19480121c610d3606b00e12a11b536be1c1c4e148667c312c307c183c0e9f4233075a859721d1109ca199f0312a70710b78060c0df185f68db9862a860f01834d8042cb937b605f64345a1a350ca60cae033e01a080d060693034882cf9380c05070c4b04650827046e486aa1204878c2cb90c548b7e0df22183018be8636060f03ffc0eb4858902a5a11180890074c4df8a34f80d64046d42330307c74fc237d0c568d6e035e81b780e00071a031aa13f80b1410a7028a25dd023ec12403a241394ab5c2cbd0e0a071602d4218a10b62189e0d361c0e379e0bee4dea82cb924ea99fe0c550b2e42f582cf90d068653033f1bcb859721a2d0ca6068324eb062a431c031b82acc2cbd0d860705038b06ee820b005a846178628826d2140426c415b108da86f5434d86b08597a65c120b00b6f0c5310d70b29062a4db426e2537601b4133e904e202720667c0c549b95463706e6018be85ea02fb21a2d0d188653032a8333c0cf0067c034101a0c0d140cfe02940692c0a7a6d7a0d268653034599988597218a90c4285bc0306017d90d16868c4329819540d260cfe36f10b2e459f21a0d0d0a86530657019f80d160d1f034a817d90c549b7b463719278315218850c800c5f431c055983152138036e21b0043161b358315267d131a00c6e031321a410caa06720269874e859722fb90d168653034186d8059f41899366c67d2368c84e30e9d062a4daaa2ffc187e0c5f42f501701094884480a930b2e47ff818852b8005bc0306016242a4418a9368c1b00431606cd5333e06264301074e8597218a90b3019f44d9da31b80c70062643482195419fc156617dc868d465701a440c4c86000e9d19f3165d04e31ebf0400446f22cb935fe843c021e81cf4193c1b1d42cc06c8817dc868d465701a44363c111233e9062a4d8f067d118dc67c209c61cb6361e0bee4345a1a350ca60cae033e01a440a0e062a4d80218950c8006410a950b2e4d8382cf90d0686530345817d90a0e6c0e165c85ab0ccf8141c31346344c934179462fc138c3d8c6794cf7c69f9321a3dba080088de4597218a909c619f44c68a45c431a0062c06370194c2532156b03132198419be067302fb21a410d2485bd02df016f00caa0caf0667019c819de0534420b01031093c04210b01a6409133e8459026ca13d823ac10010a5005eb0cfd817d90a68868b420b0194c3396867821471a080d6021a4d0d2a86530657019d80d1606850cd785f68597218a935680536433b233bd33f68653065781a0c0d241a8a167d0400459726ab10a5805bd0cfd86948243c29ba08008b2e459f21a0d0d0e8653032c819d80cb0695634f40bee4345a1a310d1a8653032a832b80cf00683034981a2419dc06910d0aa2cb90c549a86029a214700a3c051d029e82cf9339685ea02de0317d17fe188608008b2e429981088081884150d0b218045afc698d0a3a1a6b0d3a0a6e8329219590ca60cae0345849d05f7442950cac86584d2925698195c0659034a81a1ccbdc19d919dc99fb4329832b80d0606930346997b8597268d934a60b3e4341a1a1d0ca60659033b0196034ae10a50a6d04004852829b90a3c47b60a5069420ca49a020cad1a4d029b217accfdc691c2b4c66620bca051c029a26770cfdc100123e085f2034a21a550d2c99fb032a832b8195e0534433e819580cf2051c028f014f4ce2c2cb9345891f04349a1a550ca60cae034581a1424ea17d2165c8bee4345a1a350ca60cae0329019e00d060cee059f268690a500534428e014780a7a05eb3397040048dc246350a58487a0a502cfa08008b2e464f02fb92370918d4345a194c0ca40683029402cf9147c47b6165c85e302d6016ac14dc99d633f70653065701a2c0d2a67d60d0a8cae034a9927833b233b90ca60cae034981a3423e017da22bc657e167c99260c6386838ccf86268597218a918be98d1432981a0c31fe0b3e43132445081fc2cb90d2686954329832b80d160d1f0342845305f742cb90c5485bd02f5014d12418317e0c5486764677a194c195e069303490317d0c8018860bd605ed3363040042fb21a2d0ca60652033e010310840152608028b2f423721ac10d6286b2434d81a741a7c069a038181a8c0dac06de0209a16a10a28911d107d199618bf04e30ed50b2e45372488029b42cf90bd4317e165c862a4964856980c4c8bee42fb231b80b56649a09ca04e20ed70d1f4348a194c195c0683034981a34cbe417ac2fb4129426cc2cb90d2686954329832b80d16068521e908df4597a17c40b1804890c74812d0c66c13190988842408990b2f42d42128888e42cf90bd417da080286ab03610407022f417d9165c862a42f695588232858e8200a1a780d64046d42372118481dc658062fc4160259410050832045e457f0444846fa1b250d94869b034e81ad40d6206dd023ea4ba4236c406c237417945f7464982fb432782ad62fba0f38879643cc83cf80f40054d0301832783298189a096806cd038698cd834e869c83050627869f01b0c90842cb91a3e86914329832b80d06068d05f7217d90bc849d6080089de0300018990c4685d305cf81840133e16034269a20b824f42cb9326206264312a1808889c2cb9173e05cd167d06030c4706c22421069d0e3d0dfe0b2d060d030707be827918ea82f68c5f8597218a932360c5f4349a1a550ca60cae068f81a142b5e1896165c862a42f501900167c990b0c4b057d0c75093f0b510400446f2114808a8134e0c4c960a09a704e3321511c70c55110e0d070b2e4315217740bbc0fcf464f017480c0645d20c001356133c26be0b1648fe165c862a434181a4cc7741cf41d7e117f237d10c10d6b062b438c038fcc5144a8d0b16466a0d228cae03468132c8df444b859f41001165c892f315f058318fd062b436f01c68311614520da006d43195063544ff0514846fa1b711b7e869b035101ad40e0446ca0c5486614332a194c0cb2068b068f834b822aa17da30da18aa0c5486390637918382632130d0b8e2f7e09a013760d26317e0d2691870bed05c20b510b2f435aa1ad91adc869b034e834f80d8406ce036981b400e0a095e4268024fc096c04dd42d42171426242cbd0d860705236f077b430181160b06418a90cc286654329819641a3e0d2e03132189517fe62860c9618d60c1a317e30d218720c4e02a78c3b4237d099004c903bca3bbd31145d9e0c5686b0435921a6c1a7c06bb038c01b780916851442c6013c431ac1ad51adc869b069f01aac0d6006c2034f01ded2c68187e0bae846d8200a15d00f1093294bb2859300efa96b0082712280b02a5ab92eac5dbe11be985d434f234f81adc5d9e0d160d1f05f7231b83134237d08ec18544287040090e30871a434d834f80d60069e0c2d2100510dc0434082704014ba3811a92e680413496b0eef8914185283458bee8c2681de5099258160e3411ca21ab18160c1f861202fac04cb2f4d057403c425d302e8e046a4359234f80dbc17d90a2904cb0c19a2bbc0f08854e0200a21b808680413434d21a6c0db85d36080298200437010d00826869a434e21a791a7e869b034e834f80d4006dc06ff01c740da6071a036897998200a1530300618180209a4a8c302e974c0f1104353005180a11bf0401446fa22f82e6817df42348132c2ff8854c0c008600c0826869a434f21a6c1a7c06dc086aa120c28a421bc0aa01e120802974c03c424a8c10dc104e0802862b44370104d0d34869c434f21a6c0d3a0d3e036e037f81abc06ce036381c682fd284fe085d17b4846fa18ad0a2884830279013c0be042fb90c4c8625432011318bec22bbc0f088550026585d58ba2413c0777c5ee82faa854c2e8304cb046fa18ad0ef696340bda01451090004830279013c008dc86b0435921a6c1a7c06ae036301b340e300700025a018d52ee805944324050d846741b710dbc869b069f01a680d645cee0c5484f4027d01df52ef284d64329819d10d160d1f032a817d90c4a869422a9046d435821ac50d64869b034e834f81b3e06d2038c01c780dbc0700046fa18ad0ef684d00b1a05e250a140483027905dd00b28863543c4219182eca04de0efb062b428a213d009fc04fa031aa1df50b061779432981a2c1a3e0bee4313217880bfc31fa0c5486730349826b90c1c317e11be862b4241813c823d0165211be95e903bda5d7408da86b0434d81ad408fa84852653062a430804bdd1a3e8653033981a4c251026ba11be88be0aee011f50d6a869b0358166482ba016442bd2077b4994a58d0090a16ec4b9a17488ba4877b827a013e82b901df62c68598a2c685af2115e077b4271960d8b94a5ccc2c00173f0b551736846fa11d824a4172c0200a11b508dc9734022d841383bda138cb56c1190b4dc15b42e6016aa2d2b08df423b049482e3286b2469f057f886ac237d0c5696ae423b05c510ada12520b8ca1ac10d64869b069f01c600dbc10d5480116d88200a11b508dc845b0b3804138200a5bfd20048718438d21a6c1a7c06b0034f05c112e06046e422d8104d0ef684e32d39046d42ba02bbc0f10962f0f0908df4315a1ded09c616340b77a5a702dd8046d435821ac90d360d3e038c01b782db043562dac16c90b73259890dbc8603069f058310d644096080288df4315a494808da8413435821ac908b6069b069f04ae50e3006de02418160c871c10050c56857409518104d08b6046e495ca1ac120be8583034d816288f9c100511be96bc09290104d08b6046e495ca1ac10906069b095681ab8467410052cc486dc436f21a6c1a7c069a035701b0c082688ce4777a1298127c257a2d545a7a21e28d3e03591664846fa40090e30871c434d81a880d6006b8023ea12142652856d2bc516830b4a93298232969883bea119409c40788445f01190aecc1005165e856d0878a34f80d3c06b206e701c1408da846e4b380104d083a057003c2214f125c646d611be8485023ea1ad50d6c8d6e434d81a741a7c06b0036e01b941bfc0d5e034f059a10ada046d4b37a1194af04100508268570056f01e110f108466256f077b4271858d02cc4046e4457960d8315215d00f1086030ad9818990bec8d1f43482194c0caa06730349819c818be84d243218190009dc09ae028a213e83bec1005081a163d42bb011780c06046a4313222f808c80d1f43bea194c09ec067309ad046d4809822f808ca077d43c4213d825ee910d09ad06000b01a58283134317d0bda17da11be850c0287040090e308719438d21c710d36069d069f01a880d6006ce034f01ae00aa0161b023ea1214aefc100511be84760af4856cc0bec85e90777a4b58082696080235222bc0ef686030313213510d2086550ce5040142130108c263c1de5153c57f209c6060004ef04d28577815383c241608153e1e1a11bc862a4af3841810d16868c4329819540cc2066e0349819c808ea95e8062fa277c2bd2077b430004d28271877b82f710ab84f78112417bc04bd48a305f68236a118c15bc1e220ae80aef02bb15568231811880f10877d497ba1840221a136211be862b4243827f808da86b0435921a6c1a7c07180380018d515fe165225ee861009240d1f8315231780e7a0ebf0ad311be8597215690c42851d222715b302fb22fb9207a15ae468fa194c0d0606932137068d4ab5a32b80c1a47560b782cfa165c862a4312a18990c8005bc05ff816acab944b20345c2cb90c548fff02fb22fb92af8862c02f50190c0c800625468fa1a410d248653032a832bc199e0cdf033981a0c0cbc0672067f01a0419de04a5059f214740b5605ad02f2014140a68857e02ada156108b485630269213644cfc2cb90c54957043298347c0c4a8626460f02ffc0c020c5f48640b3e8597218a90d0606932ab105b30b51062a4345a1a350ca60cae034981a448d3c1a4d0d2a86530657019d80cac511a0d16868d4329832b80ca40cee288d0c5f481f92758200a18ad0c9806500286014400a240c9f058f851140996152d03f401f540fd20735075701f1c0f0807ea03ea01e140c6a8718438ca1c690d36069d069f01b080d78069e0209a11840916844b021201e99153c121d42e604b1820021005165c862b42a7054650a2a0516051701e0c0fbc07e1031aa17480e32871a497281a741a7c14580f4905d2020021005165c862b4a7e21250092c092e03c103c780f240635438ca1c690d3a0d3e035e01a78082684610245a11180896077948a122f780d16914512fd04004315a535d080404030a73053c50f2607e207ff0538431ac53b529088f1f07df14e18315a18d50bb607f34a412514d09c4520217de07fe03faa514d09c451d608028718438d21a6c1a7c06ab035801a780826846125db04004200a23790c5685500a5da10f0087a0e4e039901cf80e820738431aa1c650e34869d069f01af00d3c041342308122d0896072b45278450917bc4672080084014597218a90c5694ab0a4b22fbc0bf005f903c981f881ffc0621431aa522c68fc10050c56874703aa03afc0ec0076403ad218d50e32871a434e834f80d78069e0209a1184091684460225847883a6410010802862b4a422176c1e3e0fbe03ff046f90c6a868b438d2194c1a7c0652034f01031107e104e28cc850728a70f9f094b87ab8597a18ad0be205e002f0816800b4407c142530131128ce1b36165e862b42f8817f00bfa05a102d181f092118046203d6a1379094c06d2434d91eb8200a18ad0fea07f303ec01f2c0f120635494b81c650e348f4f434e834f80d78069e0209a11840896122e165c92f50312a1899183c0601059f21a0d0d0e8653032c819d80cb010a5244d04014207020780828143542ed81cf80ec00f1e03ef03ff80fd085d202a804e707b7c1298262418ad271a84bc0a13a17300ba405cd03f5018d50e30869b0361012c5094c4dba2848142202659421820024d6c59741c98994c1001165c862a4a06217e00bf2074003b181fa50fe8862142a80347d0d24865306578194819de040c4852814ac29b418ad272a0635438c21c650e34869b034e834f80d6006ce036981c4c0da004d009d084fd9237c87f243e021a3522324bde165c93d109d5a1cb50e70873543972138c0c060550030804bdd1a3e86904348a194c0caa0cae033981a0c0ce4068d02fb22fb90a06050502f484f5808d488af026aa16b493ac237d117c0486026ca128c263c100111bc8b2e42290114c08a80473020281d390eb48eae474fa138c0c060550030804bdd1a3e86904348a1a490ca606550657032bc199e0673034181a4c0ce4068d06778136109a885f64917a12b40b7c1296274c07c703f2a1ef125924bde0aa0139c03da21eb925ea4bde165e8462026f213710b92186a09c6060303132347d25ea065303e592c783a081d900ffc07f543f52154025ea12f90f7304cb09c122fbc0e82076403c901f480fc207fe03f5244783d6c1005165e862b431aa1c610e34869b069f01ac00d84070509af217300964841c0250011a90b50846202dd02cb90ba40b9f03f483f3c0f0807d403d921f950f788b3e42718180c0c20068348870623820022cb926ac8516051701f510f60855025bf08de49a2211d00e5a872b439aa138c0c06055003132347d0d228653065701a0c0d26068d081e90a0899484cfd1d7e0763098b074c831524ce826548c5e09840f6e8597218a90bf005f902cc81eb10fd2862142a80347d0d2286530657019840d06068d20ab130b26010400446f22cb9092a092f03a303bf80ef684e30301818991a3e86904329819540cc20672023aa116426a423792616847303a723ab909c6060302a8018991a3e912c0d23130703e381ec909c64ba222308f5e43e5a138c0c060550097a862683bc81d300f4c8f4f42a804bd40f4284e303018626827101840312c347d0d2486530657819480d060cef0852921a822f046a830510d2838121a886dfc121c28a4180c2592189a153e1f5a0a68914419dd0b2f429ca170c29e44abc200c15b40a688cef42718180c195e06920c4d0ade0fcb1002446fa1c610e38869b035101ac00d7206b8023ea110408b6048442c8046e868fa194c0cc241e611be869a434f21a6c1a7c06b006ff035b808dc92490b2d096f425d216d85e7c11b9220e435608028aef0237211b50b2a841d046722b3829cc1064083825be0c56845b023721ac10d64869b069f01c600dbc11ce21ab08df4315a1a7923348d3e02c5035b80e3410d548e5047d8200210c4929c1748843410010858085f081906b0435921ad10d360d3e035101c0c0e3007000717923d890a908684f70c5f8372a37391b9e869b069f01a800e0607180380038b891ec15403ea419850cc686530657019a40d0a1236095d05eb167d069523e10b2e4329219590cb086530657019640cd2068b034a81a1c095c91f0059f216b45f7419490cac86584329832b80cb2068b034a81a1c23e043d2165e86a14923a1a88175c05d4038305a88217040c846fa1a690d3c869b069f01ac01adc10d542372120423ec44304d741a690d3c919a434d834f80e28071a08f390d5823ea16288e542cbd15dc059642caa479d0ba80bae0b510b2e45cf11f583438b3e8597218a90bba05de0beb0b2e490a847c014dc853645f7216b090b41338777c13383cdc100114dc8536490d214780a5640920b5805bd167d051e081910b520f31086490592158597229b90a6c851d02950b3e8597217400b9c2cfa17bc1e8e0a7c151608028b2f424c012644af4457c33b41a15195c066320f30583240704ce0f3511870cc30484443f91f882c705948315a1a690d3c869b069f01c740e3446a20b000b1e02ab056882f881211088415520ba22cfa1a7c1c6a0e3018d60af00aee1dbf062a43269090832986998294840c8324058e836101c240bb412c60b1418d60c5686294314218ec0c8c18d6149e0bde08a121a2d0d1a86530657019e00cf80cee02a4a14d10a3814f60d221896080288df434d01ad40826887f08fb0583028a213f031ac180459f4160c31ac33fd195c19ee16be86884344a194c0caa069303461130835821a6c36942cb90c5485dd02ef05f3888e05a8838285a8887b8bee8259244700bb016a2204c347e0bac16a20b2a858b08fb08df4315a13ec09f8047d431aa1ae10d441c7218fc18d622e4189a22d0189a080090b9081904004597228b8145e0bde0224017d9206c152609a0137a0d34869e434d834f81bfc071a20b3115f18bf062a462fa184d0d2886551a3d06550d130a6e487b0bee8315217b8211e90c818bf06530d170b2e42d7016b00c4c911417dd069c434e8d5e88a9868b8315219a90cda8653065781a2c0d2c44c208fa8514486c06b582f9a445031342ffc62fc18a90ca486564329832b81a3e1164434a91348329865288a98d1f889e9140862fa183032242cb90d160d1f02f9a16f0312c194c349c18a90d16868d4329832b80d260691062fa1830312c18950c80317e0ca6066122810b2e459f21a15195c06632281062642d58b3e827c017b80be6897f4345a194c337432b80d1a0bde02a705f6846f22478091a11d60c5486614332a194c0cb2068b068f834b80be6862543132183018dc317e0be685ee18bf0bfe18bf0cae0d0b0653065701a0c0d26068d21550b2f42da91228200210ac10bc103216dc31fa12bc84c3425b04b482e91118825084f38597a12c90b88257a195c1a460aa0421a2042257a167c86530d0710f20d230c1e167d0bff0c4d076b430807718885869083298d1f868fa194c339c195467f42f3863f434f81adc11f61a7c1aca165e85c202e0864b8315a1ad50d70869b035101b701bfc071c028a216590b2a858121c105364346a32b867742cf90bc82fba195c1a3611be862b46b701b780e00071a086aa11f50b2a848a02c6014510c7c18d60dbc14520a2884fe0c6b064a0a29064a0c6b08df4315a163009140635428a21c610d361b721a7c1c020b1818d60e00071a080105968597a1c140e2c05a84313a1708314c100111bc843b021e089f8342a32b834ac237d0c5686b5035d81c60854c1a6c6ff410051bfc9034434d810d010dc42720c6c18d6165c862a4329242c484242cb90c548661483b2194c0bba05de201d0b2f42d8016d0314c13e025f440f484dc11f50c6a846304ff048b8200210b4813c29fc29ec13d409c4135a0800840703a0109b8259897f834d04138597218a9212a85de0847a40fc62fc2cb90c5485f442fb217740c9c317e165c862a42ef106685f781d040ec8079203e901ff820ec41e6123e11d6165c862a4329219590cb086530657019640d1606950343906b846f2247c091c11d6165c862a4330a198d0cca86530657019640d1606850697040f418be864e081f817d90bd82cfa11bc8f9f08eb08df42488124823ec2f782fb41ac10d64869b069f01c600e0010020b2b0b2f45d7817542d442379165c862a482401238123e050905f7217d90bb805ec059f218b823ac2cb90e7a0740059f214240bd817da11bc862a42398c5f83270178c5f7419340bdc17da08ba104e17bc044802fa215290d1686530cf90b2f46ff21c010d360d3e034d01c0c0d6406c302d4211b90baa102109630430081906530d0108af08d5040c4343a196432c41005165e84aa02e20104d083812ca0902165a0bac12c60d360d3e034d01ac80826846508db0401434f01ac80826846408db068b0be908df436121b110d3606a0035a81acc08fa846208db04f802f704c08315a327c0ca018d6

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 11619 15714 == neg 8 ||| neg 16 ||| pos 22 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 16 ||| pos 22 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 11619 15714 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 54, 48] (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 39 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 4 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 3 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 16 ||| pos 22 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103)) (b8 : f 8 = true) (b16 : f 16 = true) (b22 : f 22 = false) (b32 : f 32 = true) (b39 : f 39 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b84 : f 84 = true) (b90 : f 90 = false) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 33, 44, 65, 79, 85, 90, 113, 121, 169, 180, 193, 206] := by
    by_contra hno
    have : (neg 8 ||| neg 16 ||| pos 22 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 33/2=16 by decide, show 33%2=1 by decide] at ek; simp [b16] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (15, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 15 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b16 b22 b32 b39 b42 b45 b56 b60 b84 b90 b96 b103
