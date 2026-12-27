import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))) (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059))) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259))) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387)))) (.fork (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))) (.fork (.fork (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 90719172731011)))) (.fork (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (.fork (leaf 108312969388163) (leaf 1105927)) (.fork (leaf 8246941245443) (leaf 12644987756547))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403))) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))))) (.fork (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541666164743))) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541666164741)))))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40134926082057))) (.fork (leaf 79791760605864921497911300) (.fork (leaf 92919001325703) (leaf 110511187370119)))) (.fork (.fork (leaf 110512261111943) (.fork (leaf 92919001325701) (leaf 110511187370117))) (.fork (leaf 110512261111941) (.fork (leaf 110512261243017) (leaf 118480929112868742923075716))))) (.fork (.fork (.fork (leaf 118482109704489460334379140) (.fork (leaf 118482109776547054372307076) (leaf 1138699))) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 42333143932933) (.fork (leaf 42334217674757) (leaf 42334217805837))) (.fork (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676)) (.fork (leaf 81000834017453136398098442) (leaf 95118293049477)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112710479093893) (.fork (leaf 112711552835717) (leaf 112711552966797))) (.fork (leaf 119690002524450360552145028) (.fork (leaf 119691183116071077963448452) (leaf 119691183188128672001376388)))) (.fork (.fork (leaf 1171471) (.fork (leaf 25840603750407) (leaf 43432789794823))) (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526))))) (.fork (.fork (.fork (leaf 96217938911367) (.fork (leaf 120295719821861886777966726) (leaf 120295719893919480815894662))) (.fork (leaf 120295719893927177464438922) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))))) (.fork (.fork (.fork (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801122309))) (.fork (leaf 83417800140907063963435012) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371656237074))))) (.fork (.fork (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (leaf 117110136316053) (.fork (leaf 117110136348821) (leaf 117110136283269))) (.fork (.fork (leaf 122108149311589196837830788) (leaf 122109329903209914249134212)) (.fork (leaf 1237015) (leaf 17044108140551))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47830836371463)))) (.fork (.fork (leaf 47832447049751) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))))) (.fork (.fork (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 118209782210711)))) (.fork (.fork (leaf 118209782145159) (.fork (leaf 122712686017380005652349062) (leaf 122713866717090412655427718))) (.fork (.fork (leaf 1253401) (leaf 48929945346069)) (.fork (leaf 48929945346057) (leaf 84626873552489231146975240)))))) (.fork (.fork (.fork (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 119307280490633) (leaf 123317222723171364021371016)))) (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536))) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))))) (.fork (.fork (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 1946378251))) (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 1812094987)))) (.fork (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171))) (.fork (.fork (leaf 6107127819) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (leaf 10537361555))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 10671579283))) (.fork (leaf 12550660251) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410))) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429))))) (.fork (.fork (.fork (leaf 51129237069845) (.fork (leaf 51129237069837) (leaf 51131384569883))) (.fork (leaf 88521223397525) (.fork (leaf 121506840682651) (leaf 103914386186389)))) (.fork (.fork (leaf 121506572230805) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935)))))) (.fork (.fork (.fork (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343))) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255)))) (.fork (.fork (leaf 88521357615247) (.fork (leaf 122606352326811) (leaf 105014032031895))) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303))))) (.fork (.fork (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))) (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657)))) (.fork (.fork (leaf 106113677910169) (.fork (leaf 106113677893785) (leaf 125736550106432867944038544))) (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (leaf 54428711542787))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 55528357404677))))) (.fork (.fork (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (leaf 99517145063557) (.fork (leaf 99517413499013) (leaf 126945623549545180858433668)))) (.fork (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103))) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))))) (.fork (.fork (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903))))) (.fork (.fork (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127005875298439))) (.fork (leaf 127548389367904913555996806) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)))) (.fork (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 26940786663433))) (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177))) (.fork (leaf 128104984289417) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)))) (.fork (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))))) (.fork (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 59927477723149))) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))) (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 130303739125925))) (.fork (leaf 130304812884139) (.fork (leaf 130304812884133) (leaf 129361999467265690067828876)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))) (.fork (leaf 1433647) (.fork (leaf 34637770743847) (leaf 25841409253391)))) (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904807))))) (.fork (.fork (.fork (leaf 131403384971431) (.fork (leaf 131404458746027) (leaf 131403384971407))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033))) (.fork (.fork (leaf 35737416622125) (leaf 35737416622121)) (.fork (leaf 35737416605737) (leaf 106114751783081))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132504104607919) (.fork (leaf 106114751766697) (leaf 132504104607917))) (.fork (leaf 132504104607913) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))) (.fork (leaf 33538661834789) (.fork (leaf 29140480991253) (leaf 33538661720085))))) (.fork (.fork (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 103915996995749) (.fork (leaf 134702859460787) (leaf 99517816152213))) (.fork (.fork (leaf 134702322573477) (leaf 134702322573461)) (.fork (leaf 103915996881045) (leaf 134702859460773)))))) (.fork (.fork (.fork (.fork (leaf 134702859460757) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220))) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 131781917195878797998850196) (.fork (leaf 131781917195880447467618452) (leaf 1499191))) (.fork (leaf 34638307680295) (.fork (leaf 34638307680279) (leaf 30239992635415))))) (.fork (.fork (.fork (leaf 65424633258023) (.fork (leaf 34638307581975) (leaf 65424633159703))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 135802505322675))) (.fork (.fork (leaf 100617327796375) (leaf 135801968418967)) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))) (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553)))) (.fork (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593))))) (.fork (.fork (.fork (leaf 66524816023577) (.fork (leaf 1531963) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 1548349)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 95509714816837451367415836)))))) (.fork (.fork (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (.fork (leaf 134804600693310393056346270) (leaf 4362592317)) (.fork (leaf 4362592313) (leaf 4362592305))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929))) (.fork (leaf 4362575921) (.fork (leaf 8657575997) (leaf 4362543153)))) (.fork (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601))) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))))) (.fork (.fork (.fork (leaf 12953575613) (.fork (leaf 12953575601) (leaf 12953575585))) (.fork (leaf 17248559295) (.fork (leaf 12953559217) (leaf 12953559201)))) (.fork (.fork (leaf 17248559293) (.fork (leaf 12953460897) (leaf 17248559281))) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))))) (.fork (.fork (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54431396159491))) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (.fork (leaf 46734412161093) (leaf 55530505183301))) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805))))) (.fork (.fork (.fork (leaf 55530236715013) (.fork (leaf 55530505150469) (leaf 97926681079912863791333380))) (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 112713432342661)))) (.fork (.fork (leaf 117111478853765) (.fork (leaf 136617030250594996665729156) (leaf 1630279))) (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (leaf 56630687899719)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 56630687948871))) (.fork (leaf 56630151012359) (.fork (leaf 98531217821732469624815622) (leaf 98531217821735768159698950)))) (.fork (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))) (.fork (leaf 127008023044231) (.fork (leaf 137220976660575446774595718) (leaf 137221566956385805480247430))))) (.fork (.fork (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 99135754527527676485877828))) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)))) (.fork (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 119310502125765))) (.fork (leaf 110514274869385) (.fork (leaf 114912455614601) (leaf 128106595147913)))))) (.fork (.fork (.fork (.fork (leaf 114912455598217) (.fork (leaf 119310502109321) (leaf 128106595131529))) (.fork (leaf 128107132035209) (.fork (leaf 128107668906121) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352))) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722))))) (.fork (.fork (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403999518663131274) (leaf 1679437))) (.fork (leaf 51132458688525) (.fork (leaf 51132727140421) (leaf 59929625501773)))) (.fork (.fork (leaf 51132727140365) (.fork (leaf 100344827885064449117683724) (leaf 130305886871749))) (.fork (.fork (leaf 130306155323589) (leaf 130306960662733)) (.fork (leaf 130306155323533) (leaf 121509793800333))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708)))) (.fork (.fork (leaf 61028331806791) (.fork (leaf 44535523106831) (leaf 61028331806735))) (.fork (leaf 61028197556295) (.fork (leaf 61028197523471) (leaf 100949364644900102929465414))))) (.fork (.fork (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))) (.fork (leaf 100949364644900102929432590) (.fork (leaf 100949364644899552838074382) (leaf 1712209)))) (.fork (.fork (leaf 53331750412365) (.fork (leaf 53331750412361) (leaf 53331750395977))) (.fork (.fork (leaf 101553901283135817486237712) (leaf 132505178579145)) (.fork (leaf 140243660158007591654981776) (leaf 102158438020455122562727954)))))) (.fork (.fork (.fork (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506))) (.fork (leaf 1744981) (.fork (leaf 51132995625029) (leaf 64327672045651)))) (.fork (.fork (leaf 51132995624981) (.fork (leaf 64327672045637) (leaf 51132995510293))) (.fork (leaf 64327672045589) (.fork (leaf 102762974708232082422267924) (leaf 134705007206611))))) (.fork (.fork (.fork (leaf 134704470319301) (.fork (leaf 117112149942421) (leaf 134704470319253))) (.fork (leaf 134705007239381) (.fork (leaf 121510599237781) (leaf 134704470204565)))) (.fork (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))) (.fork (.fork (leaf 141453323878914215296663700) (leaf 141453323896928613806145684)) (.fork (leaf 141453323896930263274913940) (leaf 1761367))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65427317907527) (.fork (leaf 52232641372183) (leaf 65426780905495))) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)))) (.fork (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 103367511432038389123694614))) (.fork (leaf 119311441649815) (.fork (leaf 122609976631447) (leaf 118211661586583))))) (.fork (.fork (.fork (leaf 135804116164759) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)))) (.fork (.fork (leaf 142057860602720521998090390) (.fork (leaf 1777753) (leaf 53332287348821))) (.fork (leaf 53332287348809) (.fork (leaf 66526963769431) (leaf 53332287348761)))))) (.fork (.fork (.fork (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369)))) (.fork (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 119311441764505))) (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033))))) (.fork (.fork (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (leaf 136903761928345) (.fork (leaf 142662397308512430458568904) (leaf 142661511833270045606740120)))) (.fork (.fork (leaf 142662397308512430458568856) (.fork (leaf 1794139) (leaf 67626206978075))) (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (leaf 138003407790235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749))) (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301)))) (.fork (.fork (leaf 68725987057693) (.fork (leaf 105181121517887267174711324) (leaf 139103053717709))) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125))))) (.fork (.fork (.fork (leaf 143871470702081848601378972) (.fork (leaf 143871470702081848601313436) (leaf 1826911))) (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951)))) (.fork (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855))) (.fork (leaf 105785658223678075989245982) (.fork (leaf 140202699579551) (leaf 144476007398866557538582734)))))) (.fork (.fork (.fork (.fork (leaf 144474900589715786290544798) (.fork (leaf 144476007398866557538517150) (leaf 1843297))) (.fork (leaf 53332690051161) (.fork (leaf 53332690051153) (leaf 70925010313305)))) (.fork (.fork (leaf 53332555800609) (.fork (leaf 53332555735073) (leaf 70925010280529))) (.fork (leaf 53332287299617) (.fork (leaf 106390194929471083827036192) (leaf 6913040483))))) (.fork (.fork (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 7181492323))) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))) (.fork (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))) (.fork (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)) (.fork (leaf 16309346531) (leaf 15772442819)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954))) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581)))) (.fork (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 64328209031237))) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))))) (.fork (.fork (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 131407277777123) (leaf 135805726941411)))))) (.fork (.fork (.fork (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)))) (.fork (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 66527500754985))) (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601))))) (.fork (.fork (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 108807751488355205487820872))) (.fork (leaf 108807751488355205487820840) (.fork (leaf 108807456308923179341512744) (leaf 108807751488355205487591464)))) (.fork (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 132506789404841))) (.fork (.fork (leaf 136904835915977) (leaf 128108608430249)) (.fork (leaf 136905372803273) (leaf 136905372803241))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 1925227))) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755)))) (.fork (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613))))) (.fork (.fork (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 110016824881924623630630988))) (.fork (leaf 110016824881924623630630956) (.fork (leaf 110016824881924623630434348) (leaf 139104396091597)))) (.fork (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 148707174039094307952623788))) (.fork (.fork (leaf 1957999) (leaf 69826438291535)) (.fork (leaf 61029808201775) (leaf 69826438094895)))))) (.fork (.fork (.fork (.fork (leaf 110621361578709332567834670) (.fork (leaf 140203907735783) (leaf 132507192058031))) (.fork (leaf 140203907735727) (.fork (leaf 149311710744885116767158446) (leaf 141303419363565)))) (.fork (.fork (leaf 132507192107217) (.fork (leaf 141303419363561) (leaf 132507191877809))) (.fork (leaf 141303419347177) (.fork (leaf 132507057856689) (leaf 141303419347153))))) (.fork (.fork (.fork (leaf 132507057660081) (.fork (leaf 141303419314385) (leaf 132506789224625))) (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912)))) (.fork (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))) (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (leaf 67627683438675))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627683438643) (.fork (leaf 138005287182579) (leaf 138005152948451))) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))))) (.fork (.fork (.fork (leaf 66528305913909) (.fork (leaf 68727329169461) (leaf 64328208916533))) (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676543674628493180980) (leaf 139104933028053)))) (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641074869) (leaf 139104664330421))) (.fork (leaf 151125025727869210456785108) (.fork (leaf 151125025727869210456785076) (leaf 151125025714356761367576756)))))) (.fork (.fork (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095)))) (.fork (.fork (leaf 66528440148023) (.fork (leaf 69826975162455) (leaf 69826975162423))) (.fork (leaf 69826975031351) (.fork (leaf 113039213253971786519593046) (leaf 113038991888536552793096246))))) (.fork (.fork (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215))) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 140204310323383))) (.fork (.fork (leaf 140204310192311) (leaf 135805189939383)) (.fork (leaf 151729562420147570182111414) (leaf 2039929))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440393817) (.fork (leaf 66528440295513) (leaf 66528306077785))) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554793))) (.fork (leaf 136905775554777) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))))) (.fork (.fork (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8523833459)))) (.fork (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411))) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))))) (.fork (.fork (.fork (.fork (leaf 16980599027) (.fork (leaf 16980599019) (leaf 16980598971))) (.fork (leaf 17114816755) (.fork (leaf 17114816747) (leaf 17114816731)))) (.fork (.fork (leaf 17114816699) (.fork (leaf 16846315707) (leaf 16846250203))) (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))) (.fork (.fork (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797))) (.fork (leaf 68727732019293) (.fork (leaf 68727731888189) (leaf 141304224768245)))) (.fork (.fork (leaf 141304224768221) (.fork (leaf 139105067245805) (leaf 139105067245789))) (.fork (.fork (leaf 139105067180253) (leaf 139105067180221)) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 141304358985975)))) (.fork (.fork (leaf 141304358985951) (.fork (leaf 140204578889967) (leaf 140204578889951))) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383))))) (.fork (.fork (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))) (.fork (leaf 70927023611969) (.fork (leaf 70926889394241) (leaf 70926620958785)))) (.fork (.fork (leaf 141304358969537) (.fork (leaf 141304358904001) (leaf 141304224751809))) (.fork (leaf 141304224686273) (.fork (leaf 141303956250817) (leaf 4210947)))))) (.fork (.fork (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4309253))))) (.fork (.fork (.fork (leaf 4210951) (.fork (leaf 4227337) (leaf 4276489))) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959)))) (.fork (.fork (leaf 4260111) (.fork (leaf 4227349) (leaf 4243733))) (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4227353) (leaf 4260121))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4210975))) (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4325663))))) (.fork (.fork (.fork (leaf 4342047) (.fork (leaf 4227365) (leaf 4243749))) (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4276519) (.fork (leaf 4227369) (leaf 4260137))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (leaf 4210987)))))) (.fork (.fork (.fork (.fork (leaf 4243755) (.fork (leaf 4292907) (leaf 4309291))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909)))) (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))) (.fork (leaf 4309295) (.fork (leaf 4210995) (leaf 4243763))))) (.fork (.fork (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4325685)))) (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227389))) (.fork (.fork (leaf 4243773) (leaf 4292925)) (.fork (leaf 4211007) (leaf 4227393))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4358465))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015)))) (.fork (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4276553))) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4243787) (.fork (leaf 4292939) (leaf 4309323))) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (.fork (leaf 4292943) (leaf 4309327))) (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4211027)))))) (.fork (.fork (.fork (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413))) (.fork (leaf 4243797) (.fork (leaf 4211031) (leaf 4260183)))) (.fork (.fork (leaf 4276567) (.fork (leaf 4227421) (leaf 4243805))) (.fork (leaf 4292957) (.fork (leaf 4211039) (leaf 4260191))))) (.fork (.fork (.fork (leaf 4292959) (.fork (leaf 4227425) (leaf 4260193))) (.fork (leaf 4292961) (.fork (leaf 4342113) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (.fork (leaf 4358499) (leaf 4243813)) (.fork (leaf 4227433) (leaf 4276585))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309353) (.fork (leaf 4227437) (leaf 4243821))) (.fork (leaf 4292973) (.fork (leaf 4211055) (leaf 4260207)))) (.fork (.fork (leaf 4292975) (.fork (leaf 4227445) (leaf 4243829))) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449))))) (.fork (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4292991)))))) (.fork (.fork (.fork (.fork (leaf 4358527) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4407687))))) (.fork (.fork (.fork (leaf 4456839) (.fork (leaf 4473223) (leaf 4424073))) (.fork (leaf 4473225) (.fork (leaf 4505993) (leaf 4424077)))) (.fork (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4407695))) (.fork (.fork (leaf 4456847) (leaf 4424085)) (.fork (leaf 4440469) (leaf 4407703)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4456857))) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))) (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))))) (.fork (.fork (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863))) (.fork (leaf 4424097) (.fork (leaf 4489633) (leaf 4522401)))) (.fork (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253))) (.fork (leaf 4506021) (.fork (leaf 4407719) (leaf 4456871)))))) (.fork (.fork (.fork (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))) (.fork (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))))) (.fork (.fork (.fork (leaf 4555181) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267)))) (.fork (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))) (.fork (.fork (leaf 4473269) (leaf 4555189)) (.fork (leaf 4407735) (leaf 4456887))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522423) (.fork (leaf 4555191) (leaf 4440509))) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))) (.fork (leaf 4440517) (.fork (leaf 4407751) (leaf 4456903))))) (.fork (.fork (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755)))) (.fork (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4424141))) (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4538829) (leaf 4424145)))))) (.fork (.fork (.fork (.fork (leaf 4489681) (.fork (leaf 4407763) (leaf 4473299))) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4473301) (.fork (leaf 4522453) (leaf 4538837))) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4538839))))) (.fork (.fork (.fork (leaf 4424153) (.fork (leaf 4456921) (leaf 4473305))) (.fork (leaf 4522457) (.fork (leaf 4424157) (leaf 4440541)))) (.fork (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4407779))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (leaf 4555235)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407783) (.fork (leaf 4456935) (leaf 4506087))) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791)))) (.fork (.fork (leaf 4456943) (.fork (leaf 4424177) (leaf 4456945))) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4424181))))) (.fork (.fork (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953))) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189)))))) (.fork (.fork (.fork (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))))) (.fork (.fork (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880))) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179)))) (.fork (.fork (leaf 12080021515) (.fork (leaf 12214255627) (leaf 483339))) (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (leaf 548875))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859)))) (.fork (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750))) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419))))) (.fork (.fork (.fork (leaf 14362435670) (.fork (leaf 1794059) (leaf 1138779))) (.fork (leaf 1794187) (.fork (leaf 876555) (leaf 1925131)))) (.fork (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875))) (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667)))))) (.fork (.fork (.fork (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))) (.fork (leaf 16644137080) (.fork (leaf 9663832080) (leaf 9866182672)))) (.fork (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496))) (.fork (leaf 92368640737296) (.fork (leaf 94567664025616) (leaf 95667175669776))))) (.fork (.fork (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760))) (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144)))) (.fork (.fork (leaf 109960827043856) (.fork (leaf 112159850332176) (leaf 113259361976336))) (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 9664421904) (leaf 14698020880)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 131951059927056))) (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 136349106503696)))) (.fork (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 1335315))) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851))))) (.fork (.fork (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876))) (.fork (leaf 11677319187) (.fork (leaf 12080021523) (leaf 12080799796)))) (.fork (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 1597459)))))) (.fork (.fork (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556)))) (.fork (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14227767315))) (.fork (leaf 14228283476) (.fork (leaf 14362001427) (leaf 14362501206))))) (.fork (.fork (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195))) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))) (.fork (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696))) (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (leaf 1990803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10200834072))) (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 98966247473176)))) (.fork (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776))) (.fork (leaf 10201096216) (.fork (leaf 109961363914776) (leaf 112160387203096))))) (.fork (.fork (.fork (leaf 113259898847256) (.fork (leaf 116558433779736) (leaf 117657945423896))) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 10201423896)))) (.fork (.fork (leaf 15771828248) (.fork (leaf 131951596797976) (leaf 10201489432))) (.fork (.fork (leaf 16308699160) (leaf 136349643374616)) (.fork (leaf 11274616867) (leaf 11275624488)))))) (.fork (.fork (.fork (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))))) (.fork (.fork (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14227767331))) (.fork (.fork (leaf 14228414548) (leaf 14362001443)) (.fork (leaf 14362632278) (leaf 1794083))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 876579))) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283)))) (.fork (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))))) (.fork (.fork (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 94569274638376))) (.fork (leaf 98967321215016) (.fork (leaf 11274772520) (leaf 12550733864)))) (.fork (.fork (leaf 11274838056) (.fork (leaf 109962437656616) (leaf 112161460944936))) (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 117659019165736)))))) (.fork (.fork (.fork (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 11275165736))) (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248)))) (.fork (.fork (leaf 136350717116456) (.fork (leaf 95669054717996) (leaf 98967589650476))) (.fork (leaf 100067101294636) (.fork (leaf 12550766636) (leaf 11543273516))))) (.fork (.fork (.fork (leaf 13087637548) (.fork (leaf 112161729380396) (leaf 116559775957036))) (.fork (leaf 117659287601196) (.fork (leaf 11543601196) (leaf 15771992108)))) (.fork (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916))) (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 12550783022) (leaf 11677491246))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13087653934) (.fork (leaf 117659421818926) (leaf 15772008494))) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646)))) (.fork (.fork (leaf 100067638165556) (.fork (leaf 12550832180) (leaf 12080144436))) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 113261777895476))))) (.fork (.fork (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 14698315828))) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196)))) (.fork (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836))) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478)))))) (.fork (.fork (.fork (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 117659958689846))) (.fork (leaf 14698332214) (.fork (leaf 15772074038) (leaf 131953610063926)))) (.fork (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))))) (.fork (.fork (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907))) (.fork (leaf 13691740236) (.fork (leaf 13825065019) (leaf 13825957966)))) (.fork (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 14362828886))) (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 1925179) (leaf 1532011)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376))) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 16643981371)))) (.fork (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502))))) (.fork (.fork (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475))) (.fork (leaf 14362894422) (.fork (leaf 745539) (leaf 1794115)))) (.fork (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 876611))) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 16107044931)))))) (.fork (.fork (.fork (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379)))) (.fork (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 113263120072776))) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 13422518344))))) (.fork (.fork (.fork (leaf 14698479688) (.fork (leaf 13422649416) (leaf 15772221512))) (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 136352864600136) (.fork (leaf 113263388508236) (leaf 116561923440716))) (.fork (.fork (leaf 117661435084876) (leaf 14698512460)) (.fork (leaf 13691084876) (leaf 15772254284))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131955086458956) (.fork (leaf 13691150412) (leaf 16309125196))) (.fork (leaf 136353133035596) (.fork (leaf 116562057658446) (leaf 117661569302606)))) (.fork (.fork (leaf 13825171534) (.fork (leaf 14698528846) (leaf 13825302606))) (.fork (leaf 15772270670) (.fork (leaf 131955220676686) (leaf 13825368142))))) (.fork (.fork (.fork (leaf 16309141582) (.fork (leaf 136353267253326) (leaf 117661971955796))) (.fork (leaf 14227824724) (.fork (leaf 14698578004) (leaf 14227955796)))) (.fork (.fork (leaf 15772319828) (.fork (leaf 131955623329876) (leaf 14228021332))) (.fork (.fork (leaf 16309190740) (leaf 136353669906516)) (.fork (leaf 14698594390) (leaf 15772336214)))))) (.fork (.fork (.fork (.fork (leaf 131955757547606) (.fork (leaf 14362239062) (leaf 16309207126))) (.fork (leaf 136353804124246) (.fork (leaf 1925211) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520))) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))))) (.fork (.fork (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16107044971))) (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235)))) (.fork (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144))) (.fork (.fork (leaf 136355548954736) (leaf 16643981427)) (.fork (leaf 16644989048) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x91b0b0d8e726506236b094e4c22ec15761c6b0eb58261c2d0e36a09364c7c2c3d1616ab0faa85e8c3f7a1cb49664cdd2437cd34c98b1685e8c3f7a08c50bac8fc042c261d9d0fa14dd263b1a1f8d04b38785c27ce234990388ccc45a933c490a004d526154630c10a438721c38d6166b04c38211c105a162d0bd187f8c5d4217629124c730c29253c4998588dac2589325f11024858da4893140b0f924e12629aa15070e3587aea409324a10a004fe262ee208490ed6871c42f462ae10be94ce267842238994188ec827b132e891c444b626130e0b071180496263ad60a5a9cc4c297438392989938485dc263132d5110c4cdfc43a313e898ae1879725d131cbb0b5d825ac2ed60b070b2d8bd4245131c5114b84f2262b86147d0a494d22610021c65043a4e226129a3f090baa4c2262c7e38710eef4fc262802094d1c844dc263dca1c409384c70b4145a2cb09584c22ec397623098e35825ac130e0b071b04494262eaa390992188a42613ca1c409884c214c2fa521098518872027c13096b0e5d4b82614720b669b04c77f46d0215fc9d04c2534541316e50baa4c826152616930bd14f0263ee2085b052d871ac3ad6091b0b0d8f0843a121f310eb84dfc628021ca91df8c70742ed21c4099f8c50045aa21d190eb482aa4388125f18a0082d8412c21c4098f8c7dc415461c6d0e4282a1410120a090ee485e9265e30aa30e5189844488216fc9a78c233450e124f18fff8742c3f960995054a8787415b92f718a8582c2c10a609530519850cc7ce123718f14872e27ae314010e2087d844ae3146b0e35873aa52e308710538878143a613e718bb8829c438e20889042486fc254e317710ad6826b452613c7184ee8707258e314011980875845001387184d68cac250e30b6b1700881c628d61e6b0e35825ac290e1d871b504aec637f637d111d8c25ac3a363c2096d8c71ac6b6314870a51496c62802091b0e8d871ac12d6141b0f358dac616e226b18f688710275631ead0b568cac62ee21e2d0b168b2c637e217a30a998754c3b5528b18b1685e8a616333310eb88a0c41662091b1ea0871ac290e36a09998c506c3c361c6b0bb58261c3d0e36a09c98c5aac52631bf1049685e8a42632d510bb4870725c631bb504f28755464621f0d0e3a4c8c615461c6d10504f0c614722f509618c538c686314130bd1490c616aa38318e8a8707250631f710eb882dc41662214097e8c214c2c9537d18a0087dc43bf61bfb0ffd871ac12d6176b0a0d8746c16d61d7105b882b443da22ed18e8482cc4388126d18df18251275a3085b0a838bd4265a314010efd87fec38d6176b0a0d8216c16d60b710e8c8fd462b821c4097a8c57f46ea32d510a2e8707276a314010a0d8216c3ae20aa116a8c28e42a3135518e35825ac283608bb0e8d82d54784216a10eb84d94616aa26518afe8e94610ba1c1c9528c50042a0e0b070e35825ac28d6091b050d872ec752130518a00877ec37f61ffb0e35825ac2ed6141b045d8746c16d63a9096c8c5004130e1d870bc3871ac12d6176b0a0d822ec3cd60b1b1d48c5d5438823c21198848a4612363c918e358541a59230aad1b0888a042ed938918a008521c2d0e1e870e35875ac2ed6146b055d8786c590133118ee082dc246231401050d872ec6a231d710b5082d52722315070583871ac12d61dfb05438f1026c230aad0f9a4984628d60b6b0e3585dac290e1ffb1e204b04628d60b6b0e3585dac502314870ffd8c302402317710a858742c10a61653051985aac159629e10bb68b786145a1c2d12f0c6fc43b5a17a294f0c5dc4159216c90df84fb863d1616ab0f9a89b86135a17a29d70c7cc43a112ae1842985aaa65c30aa30a8985c4c15192ce184a9872aa69c308c90a3649386278a17a49c70c50043ee216d10e68894827ec314010fb88261c3b0e17870e35825ac2ed6141b0f3582c6c40c125618a0087dc4290e1e870e3585dac28d6091b0f0d8818274c314010fb8877ec37f61ffb0e35825ac2ed6141b0e8d82dac40c31d7105b8871043e62242093d0c22ec77431c6b04c34ae86296215150eb88e20416a92da18bb5852c4610125a18efd86fec38d6096b0a438761c4f812ea18f4185f8a6d430aa30e518528c3d0632a1982085d8a45430aa30f4184f8c2fe934a1941082a8a49431e610eb08710251431c6b048d8f082414315f509fa8778c295937218f9289c863e8a1bf09d90c50043ee21d7105b887cc415a21ed11290c742438821d1b1890c25ac3cd521218e208f88613ca2e218eaa8d886122a1c1c9310c261c7a821c6b0f988888628361d709e10c7dc4139215c90e844908629a21d089c10c27943aa928218a8382c1c38d6096b04c382a1c4f831ca30a5187a0c698133c18551877ec37f61c6b04b58541c290e1d870b7e8728c29461e8311204db06154615070583871ac12d61dfb04c382a1c688134c18e6185d8a49831c1d1c60c5b0c3cb928c18a438c306294620c18b61870727e831e8304de8728c290e1c6b0f2d8536c3e321ed89ea0c7dc4130e17870e3585dac28360b1b1bc04850615a21d089f20c7dc42a0e0b070e35825ac12360a1b1bc0489062a2617629e20c528c3f3a1c1c9a20c728c488328411c20c578c2ec528418a518c10629861c1c9020c29143d1a08930bd24de063a120ad105b84ee063c5a1bf095c0c592c2d560a0d1ec0c5ab42f452d818f2e870726b0308530a654960638d6141a9cc0c5c4437e12981855185e9429921be30b8985d8a6d030aa30f5e89402750315b50a5a4aa06760215fc9940c5cc43a1122818a658214c3d152c818e2082dc43b8217549c40c586c3ad60aba9840c786c3ae120818f5e85d8a7e031d4505d485d626e0309850f148566276031c7d0e0e4ac0637b229009980c5774383923018551877f42bfa09bd1280c70747203147d0bb14a4063a8a0ba904ac4840628021ca91c004b8062ed61ffa9b00c594c3c65260185518564c172617629900c50043a3215190e54825a42ad238018e0e8a006388230018ffd85dac16d5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x30c115dc8e8644df214870e4382a1c4c3209670e35859ac12d61f6b0ff5828ec16f609fb04038261c288e16070423854ec558a17111b6287e8c3d061c1d048a85b0c704226249d6ac2a8c3bf61bfb19e0871ac12d614870ec38528c39461cc31c20483563f861e930f828e5543bf61bfb0e35825ac28361d1b19c48259c4aab1e4d152a4e556612a08bb055d8829438d61d6b048d8586c424a2a55998a8da542b5a1f450bb68532c159616cb04298594c3aa61d3304b98782c3d160b2b0b5582eac29561c0b0b248d3643e4a08310bd18738c2a461e230eae8230a6d2b2a651dd285ea43b4214cb05658214c2ca61ecb09d982064512b1f5d16ac4c2564c323b1504b38a6e45b723d14938ac59ac38353b158f2688f94662b0b110b888a9927a2b396516f28a45412ce1e4d11f24a4563ee20aa314dc8ce24574a26210a0d8286c38d6096b0ef582dec288e153b0e4882a442a2a14b10ba487d243d1a17a50e0e8f2243f3a3a050bb148f9628022ee510904b796160e096b050d8ce2412ce1e4d17728d88454092ee58de08a9942b5a1f450bb68707429960acb044e8214c2ca61d3304b98782c3d161ecb059585aac175614ab0b248d36437da0831046185e8c2a061e229cb2c24441622171115328259c67122ba5050d8e99612d60b069532c20042ee21e4d1dd28532c159608530b2987e4c27a60a3304198720437e21fa111444ee9670e2176c95d2c7dc45372338913108506c38360a1b0e35859ac12d61f6b051d82dec13f608070b03854ec614a15150a5882684383a0a5d1e8288a143a1130a5909085002414b08bb055d871ac3ad6091b0b0d8a49414ce33891a0c86eda5a4b3c890f46870142a2a16e89492c79342c8e212599c48259a7c4b16670b238285c644926258a0087dc438da3dc49912c50043ee20aa30e368779c15ce26f904b38ab142e2236c50fd187a0c383a09150b618755413ca3dc58e208f4143a12146d0f2285cb43d1a17e30550825f4718136c5855185d8c3fc632b09562c500415462e450b19854cc38a61d530ab985cac2f561dab19048d324395a09ad0bd187d8c2ec61cc30e0e824547912147d0f4687b143b8a1e5d0550856c25c8b14011090850042ee21f710551871b42a2a1c1d0b618f4143a120b090df8856b43e8a22850f5285a24730a1fa30f4185f8c28da097d0f4682a843cb93985855185d8c28fa1e5d0b7e876a439d21dbd0a738526410623df89142c500415463f050bb1851f43cba16fd0550881043b793f058551871b43f461e450a3685e943d1a09b109e24f4163ee20aa30b5887a342a921f49046485eb4134217a50bb185174740b1be30b7e4a816280215070583871ac12d6146b0e5d8e0843881280596fc8528a600b0a7f0a26872fa7ff309f30afc4bfe638a61eaa9bfcc500416e21d710a68822c4388123f99e20857f27bf33a790b244b7e63d861c1c9afcc5004290e1e870e3585dac28d6091b0f0d8f084739126f990388ccc47ef236a10a43871ac123638f91e108b52271f314010fb882e442f2215709fbcc50043ee209870bc3871ac2ed61487058d8528c39461c1d0e2e875543dea0b710ab885e4478412e798df387e3412cd267984988592274f30b330f998714c12a6087305b982c6412b1247984c484f4270f31f710e368552410d920798a8382c1c38d6096b04c382a1c6d412bb9848d8cee638d628c091dcc5e1c6d413db98b3e85bf25b73091b12d8896e638d614b111104a6e628023c2104e4857241236151b0e8d871ac2cd6096b0a0d859ec2df608eb09f585dec3cd61c7b05488b4e4388214b10a8a826842ae21d550a7a8e6242d192d398f688b8c42ae125398eec820e438720a390ad2876942d4a16471d1c498e615d21e5c9d1cc7f9c16ce0ae7101c488e63ad616869e1cc54bc5873158304e8890e639461679141cc721c6073166b0eed480e67a521ff512d48c4642762391918608c2646e323bc913108d26411fa0a47040b8285c3ece17670ef38785c2cce1ce70bf38579c3d261f0504b68d56269b31fbd0b0985d64156a14430bd4858527eb3080105888720412520a990acc87964117a1be916acc757437d935598bb88f9642e2226590429828cc77013e5985368b9664cb2085312cc499663ee20aa30ff9820b473321f2504c28239c13a20b710a0d8706c38d6166b048d827ac3e3608471acc85d8c3fc632b105c48ca626b331d830bf149666146636989cccc7d14118a32b098ccc2e143e4921998e29859ca7d33166b042385f8a6d3313d30e99825cc2d563228994cc74243b123e210f084b2662a521bec9a4ccae8471123b21144cc960428d530998a0087dc4376a3b191b0c4dc663c2e144d09f34ec66574208bb055d871ac3ad6146b048d8586c40c139198f438b6844ac13119910c8f0647c3309670e2684f9a6c331bb5130ccd88416a93a19855d875ac643316871860488663d9209669e0cce064583309671a0cc79343c2d24198a948b5a27033207114e48c30471122fc90a438721c11fa1c6b0b358246c13d61f1b0bf38e7a43bcd25e98b9685f8a73d309670e738291c2e0a16671b744bba62ca608329b74c559c102e0a170b7387d9c2ece15e705368d5242d561eab04d5876ac10a61c530b298754c3fe60b330529854cc3cda35689eb4c58a427d12d698ed484fa26ad308010bb887dc4105a1e2d0df882e242e221f450e8487c942c9209850fe88239c390215d105208e1a63c221d889434c7d143e4a16490bc285f44106217a30a7387ef413861c050ed485d625b53163d0f1e872d24b5314010fb882e442f2208510e048e2a42a2e1e4d0a1b8c304290e1c6b05bd870742d8609150b464e2a615461c6d05b88506c38d60b7b04fd87074122a1c8d0b468744c28d93d298a0087dc474520b910fab876343f1a178d05ab8545c286e333105b84e8a659922a298bc686f9a645317710b16878b42f461bf1046287ef42eb216491f8085ea42a612fc98dda8a8226f930a530e4049f2615760b549de4c500411760abb0e35875ac28d6) (ReplayFast.packedGroup 6 0x1c1d0e3e879742bb215c30450822442ec6146d0e84826f4391a172d0b7e823d47d321d069ec1c50045762213119be4960e38fa22830e3587dac1236080704c38268478421e5d04488f9047bf9228385518506c2a0e33890ab885bf42a360b1b0a7a826f42cd6176b0bbd85e1c6206168c9981c53a438fa31bc9e81c563c29de2c030b308840a720714c51dc04a40e3cba31038ae185d8a420714010b138295c3a3e0af70e6f87b7c2b1e1ddd0ab08e00258071627052b8747c15ee1cdf0f6f8563c16be1ddd19de4dff63ffe1d7f0a27820f411bd33fd8b7e8236410b13dfd8ae18b7f62dfa35fd84de85d8a4bfb17ad1e444e7f627ea15f50ef185e0a43fb087d055a4fbf6280237b515d88986475fb2f7d0e358506c2cf616fb19c48ec843a3615c904b5879ac38f62d390e204bdf62802146b109049df616e21d7105688eb8266fb1c4111bec51ac3cd61c6b04b58506c3a36338894bec55a43839317d842d8296c78121c6b0eb58572428d6091b0b0d8a8f244fb0b6b0bb587fec3839347d8b6d85f6c127217f8943ec7ffc2e7d307d8fff858dc2e6e083d0adb4def6378a1d850afc8290c2f4533bd95d887072477b1c6b042d4f6f638d617da96dec200412821e410b5c4e6f610a60a3294decbf746d7931bd84d08576429d6096b056d4daf63eba1bec935ec223c3c9a1c36955ec23fc3c9a0ab6915ec797c3c9a0b36965ec50043b8213c10abc4e2f615461ca30a518260c69813f3d9c7c894f25e7b15390b3c4dcf63a5e1e290fa74ecf611760abb0e35875ac28d6091b0b0d894f678422a3c9c9ec51ac3cd61c6b04b58506c3a363c210eb8498f64fba0aa29d1ec29f42ec52a3d8a0087dc43ae20b710f98852c43a1214d10e204a0f6290e28a11c8c480f62e5a1d089feec5aac2f452fdd8a0c85a7427d127dd8a8985c4c29192bdd8a438728a67bb09ab190448f76137a17630ff18a2c26bbb14010e9085c842bb129dd8a0088b743dca16e505ca87074388214750b6182c842d1922dd8a0087954386a15150a608710271bb1515106e4a37638d61dfa986ecee844c0120dd8e208535428221c349baec78d44ebb1dfd09dd859ac3a0d335d9dd08521a46bb1c6b045d4f576137a17e296aec5924298a17a292aec713c3c520aae94aec7dc43c921d490bd24f97615461e8312804d9763ee216890ac485e9254bb0aa30e518528c78821e830a8986fec70bb1763142ec25ac3b0d305d8fb384f642ecd3f9d8460829c4659a175293cec2a8c2e2615130f464ce763ee213f5123c827d25b3b13b1057387f9c7559399d8a4385a1c38d61d6b0a35877ec5639369d8dfe85ff410060a2f04b7826bc139e1d450502826142df21cb9184ec27cc10a61cf29f8ec7dc427a217f10f4482a2449c12b1d852d8c622663b17710519874cc499a1bf09a8ec216c290e33ed0e8c8b54429460a5d10804b8763f260a5304298594c3fe609ab1cd64887616d21ec30ffc4b0762b7a16fd0a8382c1c38d6096b0a35877ec38b631889bf6c7bac13360b5b0b088deb267db0a070a83876f42df92ded9f0482c1a6bdb140104ec852842db129ed8a00877ec3ff61c6b0bb58506c16d61d7105b8822c44d6122ed8ad9876cc10a61c530bb982bcc51db1e390e5c4c3b610a61ff29076c728c29461e831bb6c2b0c2ec5276d8bf185d8a76db09870ec3871ac12d614870dfd8a0126adb14a31b508261c383a1c6b052e8216c5aa12e6d8e79854ac15061eb89d36cab8429952a6d8f5c873cc15e608530e2985aac101639ac9c36c76f428fa16fc9836c2ea43a8a27ac9fd6c5bf45f5b147d0e0e4deb613521f9893d6c26143c5213e919d6c56cc276608530b2985aac281639ad990487c92535b0af30e29876ca435b1fff0e0b85e4c15ce16471d56cdf346bf230ad1e108505c3a360b1b04b585dac37f623b89856c505c6e5920ad8efd8cb4438d63b509b96cdf444691272d8fee82d9a765b1fff1e968293c2fba158e9e96c7ffc3fba143d056f494b63ee21d7105b8822c42e620ad112d8874226c5b161b0eb58296c545b2d511916c2da43839222d9300877f2785b096b0dfd4b0b62aee09c30bfb490b674ca0a869c16c7dc415461c850b428f0e27f9b1c6b05bd4bf364b021dfa9be6c2a8c380613b71afc8728a679b17710b16878b473322a710bd186fc43f7a1613126682ad42eb21c0d116649b362b5a3b809d66c58143a8a1f249966c714c3fa522cd8e7c82e743e852ccd842d82dac67e124cd8ad685922719b0ae71a3a870e42b4a1da50a5285a94631a0b110b888599c2ece354d05498cac26a9b324d125a8d9d450e225391d0c8e224526a08fd0a658214c2d5635489926c20042ee237b51be889be44a721e17149a87c1429961ccb05658214c38a616530fc9828cc3d96167309d98720437e215e105c28fd62631b16671b8684ec46f6a37d11a4c898844df22539047e8d2d4526a14cb0bb38785c10a61f05051985aac54e22e589b86c2a8c69ea0a930f498549464121e170b55826ac12ce287104298594c2fa60a53117a8968410021f710551894e457723a1918608e22414e21c710a438721c11fa1d7d0a28871ac2cd609870a23827ac3e360847157a85d8c398614930bd687424105a32b10ec487f443c220a410e404abd63d0632f5841685f8a45eb08010ed087e84390134f58bb88d9d44a7229350a6585b2c10a61d5304b3892d42ece0a330e99825cc2d561c0b0b828c3043c5a14870df8871ac2b5a17db14344d9d615461dfb0dfd871ac12d614870ec389f04496934758b33896d248eb0ba513108980250eb1cb119da4c1d617521d45057c4fed627861ec516924ded6117628a11de44eed6137a16450a2c4ced627861ec5040285e94108a093892dacc2d428d61e6b05b5871ac12d6176b0a0d8746c3b0e1ffb19c48980440e224b51a5ac7a4c3c2d24b58f0b8259c3e0a2554985ac84d43926179305d289804130e1d871310871ac12d608bb0dfd8785c12ce1f051d8a4a4d62eda15ad1dd2484d6154620d50f0b8d28475aa))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x30c1053e87074290e09151c60871ac100d3adb8ad985f2c5fba1cdd0a0c4f36e10021fff0594878b444b608530ad985f2c105a215b0e0e8227437da1cdd04e58572c10321c530b298288416661e3304d58db4a42b71dfb0bfd871ac3ad6167b053d857d475aa1c74912dc5dc411a60a330f6586fc437da1d110fe88285438d2152097cdc20043ffe221b0594878a42ece09bd188d82c2414a2229b0e0e8227437da1ecb042985f4c2b6617cb0fd8873742c420818914dc7dc415461dfb09fd86fec2ff61c6b0b35825ac3ad6167b0b7d8711c3a361d87053d8c8c43a1217630e3a82714723717ad053e889226237177109f082b4c5c3708530519874cc2d562a1b8df8874446da5221b8fff8ffac5fba141916758e06e37da1cdd0f658214c2f953feb8ad9876cc27661bb304298714c2ca609530fd985dcc2d5616d30b3982bcc281614330b8c8c824555626eb8ac2829443e4a1fb11175c52e42ef21e389675c200427d214190b1082884124208690b0e8f5ac2b0a0a510fd887ae466d71fd311b5c714c15e53d6b8bb887ffc4cd60853051987a2c2c56331d0df8853142b5a21fc9335c2b4c14e61cf309f0826142d322cf30b8c878e428e6165304794c1ae10021c810fc98294c2aa608530b298754c15a615b305398532c28e609ab09e585c64641229350fc686f9c49563cab11558aaae27c232ab84c285a62455714890bb84f2ae2ee21e290a4484f8249570aa31b8085d9c137a2d2b059486fb4113a1c1d0b1686fec2f46096b0ff18908a5a570aa309f4876a42c5a17a30ff18d7ca425708010a008700414821d290f288f5c42e421f211c65856cc3b6613b30dd98214c38a6165304a9828cc3c161e8b0f6585aac2ea60acb0a198c824526a1fb10fc686f9c6d961bed044e8eb54383936cb8bb887db429ca161504608278437e215ad0bc482b54116938cb8fff8bf7427d2141918a58214c2fa61cf30be587ec439ba161d0b5c8b52e3ef21e390b3487dcc38a61eb298a5c5dc415460a330b5987b2c2d560bab0b3486fb4641214e50b0e8a22c118215e104f085d9c37e209bd0ad682d1410622a6d0fd8876143fa608330bd18714c2ca61fe3057982b2c2ec616b90bb68561c3b0e08f90fc6859ac12d616130df38501c37f613bd12604a22e2ea61f530e298254c3fa61ef31e8587ec276171bf10bd187e14461714c50f924f42e3ef216b89685c5004154615830e518521c38d614db0efd8261c76022c0b1eb885c843a4235dd1fa08e02a581714010560873045015380b8ae285d8a50171c6d0ac18728c390e166b0eed879ec3df61579115085fd4288a14ac96f9c2ca4283135f38bb18561c3b0e21630b35825ac12fa17950a0386fec49813af385948b3cc65e713e905bc878e279e734f112f84b3ce16521cb90b0e8506271e734b50bf3850042ee20aa30e738779c12ce156705238205c2dce16670af38285c3c2e09b50f268a4d4110a14cb0e6582b2c10a61c530b2987e4c14661fb30f6585aac3ba61cb30b39820cc276617190538871c454660b67199985f642ece09bd1f99882cc14821c511eb886fc42e421d210418850c42c5a14e70df385e8c158a1fe30bb18561c42c6166b04be8736c2bb120b38f16823427e6708010bb88794414a23b338e4087f4437e13333840085dc472660b410e408fb4c5265393394de85062526708010bb88720411a216210f8485c24133229529519c2a8c12c225f10535879ac16d6166b04b585dac27d61cdb0a038556c3b0e1ffb1d80857f42f2a34d304de889f42ec615690ae28fa246ca531d38aa38793438cd3ed38fe88294437e136d38bb88a9c43c5a162d0df885e8c298a1fd10b244d34e3e3228d314be85b6251a709c50a488a5f43db13f5385628271476a537538a8285c143c6d3b538e848ad4e2a7215d10b3c48d4e2a721dc30a494b54e100217c91fb14954e3e0a17050ddb4a54e103213e9048e822a27ca708d105384b94e39821c409b29c50043ee2146b0535879ac2ad60b6b0e35859ac12d61d6b0bb586fac3c76167b0b7d87c1c27d61cdb0afd8711c3a360a7b0ffd8d77438ea34930e608ea4c2ba22a930e848e1e412923f129d49c5e0c67392a938e36857442f4a14ad043c827d269271f710e368c8c42fe2086d0a488fc4e383a1493052e857624e270aa30e36879844092146b0535879ac2ad60b6b0e35859ac12d61d6b0bb5878ec2cf616fb050387c1c290e13eb0e6d85dec3a36155b0ec3829ec3ff63c2113008ec042bfa17951b71871d465e221e30bb18571473c6365d0a564e78e13ea15f504e885e0a43c70aa309f18578c13e936e385518cb8c2ec615c51eb14cb8e3ee20aa309f18578c137a1c1d0bfa87c6415a234c31b614fd8e10021bc909f485eda4ec71f7104e885e9412e214451d704f58e2f4a1c1d0ede82e646d853963841a870d4165a0a1090b1c261c3b0e1c6b04b5822ec37f620a29531cde8c4c021dfd0a838741c160e1c6b0b35825ac28d61ebb09dd872ec734537a384c38761c170e1c6b04b5875ac11761dbb0f35856ec734714d5116e4a68e15461d3d0e6f86ed4409237230f7e49a8e38d61dba9d51c29f438fa32a38bb188a8e383a3ca39e168761a594715070583871ac12d61dfb0e5d8828e383a09150f2a4bc8e4eba1c349b91c541c4e471c6b0a354ec8e12d6097a9591c5304664709710590871027a470a7d0ae285bf42f4a17070eb5874ea62471401055185c843a4235dd056c829f43e3216450bb14888e2e421d21056c4b08e2cc21c409a11c7af470b924238ec385d8a70470aa3048d8261c784233890bb18286c2b8a096b0a9d85e9267870b15198148f0e38d61dfb15844b70e1546153d0e9e826fc3fbe2fc90dda872ec74ca1efc9b61c7dc42db209d9052e852443e921f310f464b30e75fa14009a61c27143a1124c38551871b428360a070a8388a0c2ae233890eb885bf43b7a14f50a8d827243f46166b0bbd857ec28da1c8c98a1cecf45f912143845d871ac3bf6098713008ac22748714010fb882a8c38da) (ReplayFast.packedGroup 6 0x14aa9197c248c2a462d2f8a218740c2f45252f8eb88dfe46501292f8556870541419212f8a0d8746c3b0e1e71130085d8c2e621ec50e8485114611d2c2f8efd87fec38d6176b16664a0be1546153d0e9e87bf27f9f33011a4c4bf3e28d61e6b05b5871ac12d6176b0a838761c3ff623009ae7c58b44dc125cf85238e73e2cce08011c078933c10ca1465054a8542c3a162acf84298594c1596176d1667c78b42c5a2c4e9267c559c7c9e176d0a16878b42c5a2c4f04298542c2a561f2b1c4786fb42aba159504ca82d942b3a318f051182c142d053e4f84008532c159608530b2987e4c3a162a8e9127c7ffc1026087c9627c5dc4146616ab12f04e13e477a146a9427c7b142f49304f8ff282652409f1ecb0ae58214c2ca614cb04d58963a571f150b0e8588e3e10a616530b5582b2c4b1f176d1cc7c58b47b01298f9d5885db2631f08010a0a856743902368f849187e4c10a61f2a9547ce23c37da155d1e47c26542b2a141505b287202711f1d650bae85652611f1dfb0dfd871ac12d61e3b0e8d8ec3e784217a49587c261c2f0e1c6b0bb58506c16363c2104b84e43e3b5e08850f1b4c43e28020aa3053e8ec042ec61dfb0ffd84f8c2bc61c6b0bb5859ec16d623b70e204e03e2ee21ecb0ae58214c2ca614cb0f19826ac77ef176d0f16858b44bc123f78a6582b2c10a616530f65852ac37da155d0f218248a7def140105608a5f43c3126f7840085f4c2a1614cb0e3882a54526a176d0f108f9c43c2a16330e298242a7eef150b0e8582c2c10a6165304a985aac15961cab0bb68248c2c5a34309cbbc85dc2c9a0a4d0ddb485de13be1e4d0b9b4b9de576e09e69b3bc5b045815267784da8757a74ef3a470bed4a9de100232ab1b8085c643bc215e10a39899ac2ca608691be4481de3ffe15b30be584fa410320b290e6e4aede2c9a096699dbc888c280123b78a00873042d8217f49adbc5dc43ee2082d0f168762437e23eb785c4874225d6f16ab115b826aa4d6f09e705c686f9a556f14010ab08b08a456f08530b29856cc2b963f370df64e2de150e096b1b9b4c2de38d61fbb0bda4fcde11ba2df2979bcd10415453737843d85ed24e6f393704b38f8643c9a24570f0b821542f2633d71c1b4e4de4092146b0f3582dac38d6096b0bb58541c3b0e1ffb13008ec045aae15fd1b8c8215448ad3837981b8db042bf930378551829f4760217630efd8578c38d62bdc95ebc5c1412cd33d784c38761c38d6096b0a8386fec550139d790eb8579a53af1e6b18ebca1744c0121d78a1684f9a7daf14250b1282c9464122e1d0b55876ac10a61d530be9854cc6ead24d78a6582b2c10a616530fc9828cc10663757840085dc414e21c710b288254476653d578441822a25aaf20490a35879ac16d636c10e35825ac2ed62e578a438761c3ff632f09d2bc77ec37f61c6b04b58521c3b0e38bc9a2bcb044409124578a00829d452ce15070e83871ac2cd6146b0ef58246c3cb614db0a3d877ec130e14470f3d87bec409225f11d8089804443238bb0ef38df9c7ae20a410e6085f9c39ce16e7040085dc415463c17059287f142ace096705238205c2cce15e7050b82d9c2fb2176704de870742ec615c51d0b82c244c2e2d070a654985e6ece29349d0bc7dc43a12323112fe871d2782f09670ab38291c102e16670af38285c16ce17050f168d79a6fcf1401055185c843a4235dd0f6c857146bfa1f189af3c20042ee230e7042987e4c14661d330e4086fc437820b890e8887f44499a14910aa282d14383a15d904748539a61cf15d30be98532c76ce37678f26881e43c2d3b67949a871c414e20a930f498234465621e170fe88c1aa52cf27130a00888647d4e0aa51300879f43efa09870ac38761c38d6166b04b5822ec2cf616fb09f58736c3cd61c7b0dfd879546bba25f11eb8873043ee221630e0e871d42cba32310aec85fc429213ea79c7987f0c79e62d0b105d8e2ec61760b250fe2828942ace17e704008739c3bce096705238205c2dce16670af38285c16ce08e70bec85d9c137a2a470f168f89c644e1c01188d4f89e6f760853056984f843a523fba9513c7e3437cd32278fb682ca42c5a33c7042982b4c2fa615b30e7984f843ca21fb10a5c87ae42c3a2d4b0ff44cf1e100214010bb882a8c3f260a330e9987e2c2c9616ab05d58720437e22a710fda85e8c14821fe31eb885d8c2e421f2104c38561c3b0e1c6b0b35825ac11761cdb0a0386fec3caa1c1d04be8d7743cba38c105628210c37ce14e70b09850c43a1a1735133c4e91e38d614869523cba1c16521d290f16820042802082d0b168ce1c39021bc1127d8f5c437da1cc1044e8856c3839338785518294c2aa616530ea9826ac279617a30df687f8c113a32a29743c5dc43c5a277b19838794429ca08c105a985d4c3ea608530e298254c146617730fe987bcc37e21fb10a5c820c43c713307840085dc47c0e2d07842987e4c14661c810df88c41e3a221fd1198e4f81e10020aa30a658a4d43f1a1be70416858b467f61c8105298594c135617a30ff185d8c7ff709870ec3871ac12d614870dfd8c30267f714010de08f5c43982215b0551858b414da3efb1e7d8cac27df70aa30e8887f442c920b330e2987aac2f463cfb8ff185d8c69f733b904c3493ee2ee209cb0ae58714c2ca60b330f19826ac5435277b840087ffc6f7608530ad9873cc2f96152b1fdd820b42c5a0a831736872e428a2215b0e0e8227437da1cdd0ee584f2c3fd209530ea9853cc2aa61e39103dc21a439013fbb8f28858b45cd937bb84008500415461f930f658896c37da1c81044e82904383a3d710efd84fec37f61f210e35859ac12d608bb0e6d8761c3caa176304be857146bb938bb8ef3826d42bcd30bb9b9d8579a417737530b1b87414151d373b8a008739c3bce09670ab38291c102e16e70bf38599c142e0b670473884ac60d61bc11eb8873045f363cdb0f1685dc45c360801055185f4c2b660a7309f48dc043b521621043485d9c38e214e704de87e3476da082d0df385d8c42b6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x48618a0082a8c45fe2fcf0a838741c160e1c6b0b35825ac130e08470e5d8c7fc5f921e550bb187c84fe0214110e2050e862c6208531ffc5768638da65c1239082a941726260104c38561c3b0e0b870bc3871ac2cd6096b0eb585dac37d60b5b0aed876ec11f616fb0a8387c1c3fb61e6b0f6d86fec3ab615bb058d827343dfa14d53c50822b4382264a18a2c8ec04113178a18a0087dc4106a0a350f7287044383a0b830e208742437a21f9d0a2e859e42d62375ea390c50043ee21c6d117f8bf3c2a0e1d07058385c1c38d6166b04b5875ac3ed6091b0b6d87aec28f60b7b0efd8261c2fd61f1b0bad8776c27761efb0423872ec39f61d3b0a3a827342f4a5fc10eca851543dca1c1d0e2090084b04278210e848232452ba174904c682974134178218e0887622b0430aa30de88704438b27f010a3c89db280436dc10de89af02bf8314013be08e3742aa977c18a0096f04db826bc10e6086f42b78314d5041a5af063ee20aa30e369b7043a1208ad0b628778c5e796dc18551870443e5a7f010bb1597063ee20aa30b7292704f90222fea4e0c50043ee20aa513008261c2b0e1d8705c385e1c38d6166b04b5875ac2ed615db0edd8541c3fb61e6b0f6d86fec2b760b1b0f7e85354106a1c35059682bd42dea14110e84859e4388215390e0e82ac439d21f9d0e025bd063ee20aa326a09f504868213cd0be687f342d7e1caf0b7282744299a6d80a1a0d9504b2817d4184df8a68c299a2dc2a6a0c4efc2b5e14cd32c059506174a3c21114888bfab283558134a0c533427cd49418a0087dc4154622ff17e78541c3a0e0b070b838812438d6166b04b5875ac12361e5b0efd8261c3e36175b0423872ec3a7617a53bc08226428b208590a088704438821d090e0e82cc43b8a1d150f3885d8c2aaa14790fea85f8aef031f710551827142b8a1d090bb18734438221f2d0ec454e0638d6096b04c382c1cbb032601117f5b606106a15f51d9186eeaab036e812f405960615461c030b018780c277e16e504e884fd42cf21d7b0bb586f6abd03260123405ba063b0e096b0f358812446222d90a340c8bfc5f9e0b071024825ac46222a50a940cd8042b9562818f658f87c2b957c818a838741c2e0e1c6b0b35875ac123609870423874ec63fe17a50bb187714fe021c110e845fc067a467b010b358256c2eb623eeab80c594c29561522a380c518439017b018551824ec3a0e17a50f8985bf2a6032ce10dd958c06149a09e6a180c500414ca1e650e1a5b406623e21df0fe9850cc38661c5304a98754c3a560b0b0555856542a4614e30e8e85a0abc0309530dd95b8063f5a14c8a700c7f9c4c0176019e108aadc583a1d190a2d8716c7dfe166b04b585d6c2a764201842c853642f495c018b9882012d803085b05ad8541c3a320859153f8aadc11321e6b04b58556ae0033ba10bb1540061546146b0f35871ac12d615070ec38e4042df92bff8aad8226267ff15070583871ac12d6146b048d8286c556e238898ffc74b46b3121ff98be874627dff085b0a2d871ac2cd61e5b0bad8226410b122ff8ade86ed43bf92cff8dda8d3fe2dca15bd1bae4e3fe147a1e3d0aea4c3fe3ffe1edd1dbf4fdfe2ee20aad0ad68f7bc52e13b7f8f8e86fb256ff154d1d6a4cdfe2ee20a710e38871446aff17890df8495fe11c225710e204a5fe1002311f11cf871c27cff176d14c78b33c10a626f69d3fcd1fc2ed92a7f842d82d6c67fa1e189e3fc6ff42ffa1e229a3fc28b4385a2c4e9c3fc222411a1287f901f8724c3d2614250b1282c943ace1e670f738505c2c2e0817050b8785c64122e1d0b55826ac3b5608530b298754c2fa615b30a858572c2a660a7111378dd5c37da1451047384f9c108a15831a9f870743bf61c6b0aed855e42c5214a90a0c82d9a6a7f1c7d04ee898fc2dfa15fd0ade87ad42bce1d650aca498fe2a0e1d070583871ac2cd6096b0b6d8776c150e16790b9187b0c2a71203f840b8285c4fbe2a9f188f49f7e553e21df0be9820cc10a61653051985aac1596176d15388779a63bf3cdf0e0e4877e6dbe3edf84ca89e7c2b2936df8a858742c10a61653051982b2c765d3cdf8efd86fec38d6096b0a838761c4c0209fc906fc5f6c38093f5f8b548504438b1375f8e02854e24ebf08010bb886fb43d9609cb0ae584f2c10a61c530b298754c2fa60a0b0a858242c3c6615530538871c46eae381f0eda856d458de1e950f10872043c2a1c511fcfc50c437e12f9f8bcf8297c37d9279f8400829c438e2174111cfc788439013d9f8e7682bb42dda1eed0fb68599c7d3e371f1d4f4fa7e641216ab04298542c5e3d3a9f964f8aa7e2b6a1de6994fc541c453f1c6b1e4fc77ec38392c9f930f8214c14662f1f0e8582c2c2ca609531c8f4bc7e48de1de69b8fc76d4623e2def158fc542c3a160b0b04298594c12a60a331c8fc2b2c28663b2e988fc7e4c14a63e1f84298594c3c66381e930fc5f4c1416150b0538856543aea2c6e960fc7dc4123634c3180f4e07e2fa614cb1d974c07e2802146b0f2d8536c38821f191af64efbe3cb614db0f8c8276247df08990a2c4f7be38a21bf096f7c20043b6a3c8e92f7c5dc4103213b30dd98594c12a6140b0a1987c943e120a709577c2b043f3132ef9dd78500245df0b490a494f3be38621c809677cbdbc51dd34ef8b6d85f6c12721ff89477c5f643c522fdc9077c74243c8a176297b7c56cc3766085304a987e4c1466143311374f5be3a1217630e6185eb42925396f89da85db252df31af04004c5be10a61eca90b7c78e429713e6f8f9582aac10a61d530fc9828cc3866226f85388fccc38e12c6f840085d0415c9246f8ada86f941329286f844287c142c6d206f857287a527f5f1401040285014158a3baf8b9085ba2575f0b030bd14cebe3b6a267691d7c51142ba2157896d7c20042fa614b30ad9829c4635f08190ff482d044e5d2eaf840085aac13561dab04298594c3aa617d30a59856cc14a615330538871c410321fe905a08fccc4e5f17d904544ecbe7ce2176c9597c7cac559e) (ReplayFast.packedGroup 6 0x1f2b1e3f8248c2a461bed0e818272c2b9613cb0e298594c3aa60b330f19826ac2aa617a30e408704c28261621051087c942c921c890df85592610021fff0fc987c2c3d161ecb0b158720437da0921051085ea437fa1ffd0f518f1fc10fa08ab0e298774c2c160a4b3fc4850b43eaa1ce51d4087cfaff131775051682d42df1315b30dd98214c12a61ecb0e558f1fc37d95b898b81854a497131523298085062a7134e89040058e26100217d30ad98b6bcf1121c7105388506437da162105a09662627961c810ea98554ae31315b30dd98214c12a61f932f44c28cc28663756a744c5064103209293344c71a4390146898ace87a52f51308530b2987b2c276614ab0df69a22410314289ab8082b2af91317030a919b2263e560aab04298754c3f260a3338845e2263e562daf3444c7674124548898ee685dc2e1135b09042985f4c3e563c7f0df68572c279616530ea991c22ce131fff1c0d51c263c6615531bab56c263f260a330f658dd5c37da1c331e3f8754c15555d0984a88fe72da136609042987e4c14661ecb1bab86fb428665e0117ee52426a2121770b884c70cc6ead5109851989c84821316ab05d58584c2f456e098fdb8225c589176098bb385f6416cd66098fff8eb6a8c131e590f4c5e8263d7615bb0e35875ac2a0e0b871116588263d8a1762a104c954c50de094eae04c5004387208452404820a43852140f0f0787c3cc6a20858a404d04c4fa621fe70a009a9c4f1e216650f328515c2cbe09812728945c4382251f10e358261c4c0222ff0e8382c1c2cd6096b0bf584eec3df60aeb0e5d92ac42aaa71f10fb086f44a06171f1b2a09dbc2a3e31c6d0edd85bec2a0e0835117f82e4c115976f1848d85b6c130e2601117f8741c160e17070b35825ac3ad613bb0f7d872ec3a7608350aaa879542f4a167135e05e3c62c2e140128b89edc4dce222ff13008261c3b0e0b870e35825ac3ad61dbb0f35856ec41b97b718a0087dc417221f910b3c9d5c438d615070f8388bfc2f260b9305c15d5c63d760987130088bfc3a0e166b09dd87bec29aa4ab0a8b8c576cfaa21ddaa0b8c2a8c38061e030b3c5b9c6280215070e83871ac2cd6146b0bad8fd7c38816a718a00876042f020a813e38589c627ce375704b35f1c6ff6222ff0bc982e942c2e260104c38761c38d6096b045d86fec706215550f2a87984bb417fb18fb882a8c2a0e1d07058385c1c38d6166b04b5875ac123616db0bed87aec3bf609870bf58776c27761efb050d872ec39f61d3b37588700c3c0608630b3c9fac4382209890f1a5fac638da08ad2de05bac6280226013e588e0c42aaa0b210a6a870d438224cb0a558c2a8c38da1c35041a87044f6617cb1a4a085e9480425bc0a658c500415461c6d0e528f08437a27f310f9087a8429aa1755041a9ecc4b6617f318a00855543caa17212d9896f0415461c6d3d98c778c11595b318e36859e42a721c1d0e02898fc378609ccbe98c2a8c38da0b3d0b9e8758c28c6282f0e83859ac2eb613bb0f7d85164106a1c110456504c614ea14170a0097d4428221c110ff396f442cca1e650b2f85e04c46208bb29c0872eac46315550f2a85334c0621c6b04c38980445fe1d070583859ac12d61ddb09dd82bacbfa150318a54855e2c0631ceb0aed876ecbfa31f61041a852a415ea16f50abc59f463f16164b0fda87832b7a316170a0087dc415467ad10a838741c160e1c6b0b35825ac28d6091b0b6d87aec130e14470eed84eec108e1cbb13008c7fc2ec61e670e2087424abc21dc532e08552487c17ad18a0087dc445fe1efd05d289804130e1d8705c3871ac12d61d6b0aed822ec3b761bfb0add85354106a7f5105c887e442cf20af523305fd46cb824660afa8c7dc415464b5109e68735c2b3e1f7f1a7f85e4cde824a10a5a8d3944dca21fd73aa858d4616b6175b3ea8c71ac2cd609870e8397602eaa361510e35876ec2a0e1c35117f89804170e14d50eb5856eac2a31ebb04c38980429aa2f22b728d9e44b4a14e518a00879942cbe430117918c3743b755a518a009d14438b216a90e20851ac3cd67c518e35825ac3b7609bb33305d14628020aa305ad85d6c3eb61c6b0b35825ac28d609870e8384f6c388222ff0ee885aa44c021c030abc59e462802178129c8936449382260113d095782a7230aa30e018280c2c061e030531956429b2322ff1c248bc8aab235a91117f82a94174a66910e358796cfa2216793f489ea4428b17e918bad8236c2cd6176b0a5d85eecb62166918aed91c442cf17a91ae4882262b5231d070583859ac12d61ddb09dd872ecb6221678ae48c500438da1efd0e6c9f4442cf215d125889c4448e221c6b0a4d87aec13f66e61333087eb4277614c90b3582c8429761554a388c22ec3b765b11aaf085bd43c694b118fb8994443a1255e111ae8246afa2315db09ed871ac12d61ebb0ddd99982ca231f710ae885bd43a121e3513518246ae223094d0a8a85ac4abc2168d1fe6822eadc2314510538538462bb676119ede85012ac2317d30a198214c12a61ecb0dd98e4ca94231fe73cf082e94394a22ff17e78541c3a0e0b070e35859ac12d6091b0b6d87aec130e14470eed84eec108e1cbb09f3850043ee20aa30b729998428221c110e2087424abc2154904738c7fc2ec643e1ade085bd415ea329f0b3c851f446a555e18a008bf243e421e54bcf0de984115e16e5287088bfc5f9e15070e8382c1c2e0e1c6b0b35825ac3ad6091b0f2d877ec130e159b0bad8716c3a7617a538709538415462cff3f80874b42ec554e18fb88504438221d0904e28226413520858b870c97c4631150e18a0087dc438da0aa50ac989804130e15870ec382e1c2f0e1c6b0b35825ac3ad6176b045d876ec2a0e1c9b0afd879ac37f615bb058d87bf48cc2094d33308504438221c410e849b9842aaa0b210e909b802dcc314010e3685a8439426e00b330c5354386946619d2887952f4c314012ed084f9c2dca486113008261c2b0e1c6b0b35822ec2a0e1f3b17e4879543dfa1f21042e8a98c1129)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dfd152e8521c390e0a870b43871ac2cd6096b0eb58246c2db60a3b0a3d82dec3bf61e0704c385fac2b361ddb0f3d854ec15761d0911808ec047cba17630b3e86f8c27c61f9d0a2e8217452ba1e5505aa8279479e620490f5496be42f4a20df0aa49cbe2b5f31f710b6282324e5f315390f46829e438ea7cf99f8e877d2b9f30aa304b1953e299f3140105548efc2a9f31e1704669c3e42bfa147d152e88a7c290d70f99b60881e472223cdea07cc2ea460da13e90b1c824742df21c9d0df659de6158614a30a438721c150e1c6b0b35825ac3bf6160705838d8243b7a1dfca6bcc233476d975798b55826ac10a616530ad98572ce0f208190a0c87b1c3f522c98a0bcc54a428317e79840085dc43e560aab04298754c3f260a330e1986fc414e21c71393cc7144421152798b2186fb2c4f317a30b558214c2a561f2b0b418548ae8f314190a94991e610021419040c824a43f5217a93ddc5c1e614a613b30ae5850642a5250b8afdcc2004283208190494854a428d208693ddcd662437d95bb9853e85b62d77317710b7882e2411e255b90bc287c94281616530a559d6e629c61522aadcd7ae43e4a080b0a058714c2ca61d2b09d9852ac283215230f149aae2bd731e8504c292ae410a615b30a9587cac28321523355cc54a42d054ab98fc9874cc3f6609730f6585aac589e17a30bb687f8c105a60b90e558254c376614190a9485b9ca17353890df6582e61246152304218710c10260a430a218240cf3b21da90b738200428021bed0a94874742a3a14190ed98714c2ea616730ea5854b413aa1db504da87a642e321e590bd485924390217d105208230428a25239351c820a414521e770abb9384412f16a398a9f940e488727038a91cc500414ca166504b28747c293e0a9f0dfa825349fb2167aa21cc50043ee21f910f4b97f642b2d7039859f9bf62a0730aa30f01856bc2ade5fd9bb0895762dfb31d273bec53f667f9a168cbbecd1f6438d655d90f9751f6628021c6d0a3582dec13f61dfb0e20870743abe1d150b1f878fc28da094d0f4655766133615db0f54855e2f3b308010bb8820643b661bb30e298254c2ea61dd30b398752c3a5614330a9685a0c2daa09d50f6a853b42a521e990b8c85d642f1215110e38872043ea208c0ba6cc20043ffe6de92dc496fa48ab21bc90fe482d1c3c022d530ad9876cc27661bb304298714c2ca609530b5585b4c2ce61c2b0a05872ac124615230e8185e8c38261f2505c2850b4397a1be10f4c5156610021771368c852042d221e910f788251c3a2e1d970fcb8235c2dae1bd70b008740429e20af13e8c9aa6480b208530bf987b2c2d560bab0df69f72410321d9d0a34826743f5209230a558594c281666190b09826b412ad40598be9856cc3fe6150b0f95829c4283208190f928248c2a4609170b14878a43b521e850bc28210c3b3a09030b4b86fb4139615cb0a16855d438a616530b2b8242c135617a30e218290c2826175704cb85db439621eb52d4c97b2438ad5a99ba8c87dc2d5331bc52c4c8214c2b661f2b040c8248c2a461d9d0e098740ca9331bed0bd18572c2ca609aaac4cc7ffc3f6617f30f6586fb4fb9208190ece851a43f5209230b8c87314115616a30e2985b4c2ce61c2b0a16872f437c20998a18cc798458e17d198a659ea2415956d198b73938629a3331990df85d466f992174d0a5287294154a16c5248c5a4663ffe6e18a48cddb243a121cd10abc825c44e2a1ddaaf0cc7af42fc56e198b8884ed29c335a193ee48291cab9166198bd1873142f0a1f24ad0cc20042ee26f890df68506410321ecb04e58572c3c5208530e298594c2fa61f2b0f59855cc135609230a918740c16ea17a305388704c10260a4327a482b842dc2150105ac859a2b7d31ded09f685e9c27ae0aed37c49c22428321e2927a45b7a685520a17040085dc4c1d214810f48856443b22160123d487cac11561cab04298714c12a61ecb0b5582eac39660af30b058292c37660b0b0a0c82064cf5217750b8e870b4285a1bed045485e8c39ca0b9d0ece82674157209950de2859b42c2560e9840085dc4b7521f01057087b84140215010e7891ea43e5608ab0a55872ac10a61c530b298254c2d6617730f4587e2c3d9616ab05d5872cc15e613f30b058292c2816178b056586ecc16161419040c99ea4385a142d0bd19fea43eda0b9d0ece851a4133a08a90f1c9e1a42cda0a130b56826543e4a34890e7287ce42ee978698fff85db42c2616b50de284ed415721d750f4a5fea637da0b290fc287c94118a17450b3459ea62e063d56a3d4c548c2e066128add4d7ca4bb5208530ad987cac103209230ece900a2bb531f93051987b2c2d5608010bb8828b4385a1bf10bd185314a55208ab0a55872ac38a6165304a984fcc28161bb30f928506410321f85059492aa63a5266890df654aa612461443201450aa63a1e2d530ad9876cc27661bb304298714c2ca609530b5584fcc28161cab04918548c3a060883221457ca61002177104328719428be09010a76984a43e5608ab0a55872ac10a61c530b298254c146616ab0e598292c28161bb30a0c822a411061775044487ce4385a63c8b094c248c2a461d030441988a4115214190ad9876cc276608530e298594c2d5613f30a05910a2c45314b30e5982acc10a61c530b2985aac10161bf32214c5e8c38261f25051687e129053171d0b94940a63d2a09210e40500a62ee215230b818740c11060a2d0df687b2c2b9608530b29877cc3fe61e3304d58ec2ac7931bf1118585e8afb931bb33ce48254c3a061cab0a9155726103253890ece8da3af39315b30dd98214c12a616ab0e5585e8c28860922bf64c5f9413295ec98ada878543d294ec990cc876caed93091b1e488746c1636096b0bb586fec2f0e48c8b964c5e1c6c1152c98fb88246c650220debe64c72c42e9a20df0e02871ac3fb6141b0b35829ac2a3620491f9e5232666023608b864c51ac16d61c6b0bb58541c3ff633010efe53d261002177137c485064103209292b248214c3fe6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x154d294a5b756102e4dd5b4aa8779aebab64d5228a9fb54d3aa0a3328ea92d52d3ab74d52d6a85aaca3ab0b6504298542c2b297ed58a6582b2c10a616530fc98742ccdab2def0aca8759437d95ad584009d3542d5609ab04298594c2b660a0b0a858294cd1aa1c80ba6ac5dc464123bf6b26ac572c701e78d58b298cf72b1ab2de10bb85a356100217710aca82654282a0921040c85fa42a4a171d0bb686fb42b96380f0b2982b9413562de0a5aac200414661e3304298594c2b66150b05298572c390245150aca82654282a092138ca5a5561002505524449c954dcaa5c550519959543c656e55840085aac1356565584298594c2a160a530ae5872048a2a7ec8b92ad3154b8aa16ab2a2a826aaf8ab08e50aca5715664122a710bb65315614661e332a2ac214c2ca6150b0ae5914542b2a246f382ac239437d9505584008532c159608530b2987e4c3d961d0b228a85654132a246f0bf29ae5637da08e50e405ce562ee21f9305298214c2ca614cb0f1989b342ed975958e10852d2ab2b1f410b298742c2b29799599bf8fdfc5b51699599d685062932b0ab904545c65637da171d0bf458656399a5294a0cac2b34952a20490a35879ac16d61c6b04b585dac290e1d870ffd98092952b72253e125ca563f6a0a0ca94adc3e4c6ca15fd328a8d822b92b0acd298a5b256169a3ffb244a5d2563d2628950f929125661da1ecabc4ac533440921754b44ac8f0c1175489585a698d946182242d24645025616d62e0126f257c5638e20a710b1082d04390157158ad98542c2832171d0aca56c562fa6150b1f6f52c5629966915056554c5640925d24b18ac270c29463457141e5745616ba304eb68ad8d94e1f215fd11809945666ba2a5ca28ac237416ba1becac8ac81244359691584298594c3f260833290a584562a521419050e85a62bc2b17a90e405b8563c2e0b4d05668285ca02966158bb887e4c14a608530b2985f4c3c666be4a90ac200414e21c7104a888422b82b16310f7c5b0562a0e0b070e35825ac3bf61c5b380a5e0562f96082b04298254cbd11701592f897b92a02b1771170e8c8242d561dab04298754c2fa615333138877dc386e1bf735f2c29c438e2143129f2c594437e163e585518260c164617630a3e879729bcb146b0f35871ac12d615070ec38d822b3cb77451d68871ac130e36090583825ac38b65ee596a8933e43a314ee58a008541c3a0e0b070e35859ac12d6146b0acd8716c58922d510e8c9c384383a15a90b2e84f042aa954e58a008541c160e1c6b04b5851ac3bf61cbb0baa82d543dca1c1d0e8a87102decb77650f0b53d96767a2618bbb2d819488ca1647273285a443c8e0b1705cb87b5c2fae4364b1b2d349415454365970e8c8242d561dab04298754c2fa615332cb2989c2f2cb1ebd1120565963cce2048b4b2c77f42a0e0b071c88871ac12d63cdf04c382a1cc0494e659024897c439ce4c6505238599c142e0817170e8c8242d561dab04298754c2fa61533313853196381e1d0f19d68b54ac8cb336b055c5119628d60b6b0e3585dac2a0e14870ffd88fe2c0cb1f71055197494290a1c85054285a14278e17c70ecb85e5c16ee1fef0b0f8718c12c615ef19048b8742d561eab04d5876ac10a61c530b298754c2fa615f30479854cc6eae1d372092850043bf613fb0ffd871ac2cd6176b042d8576c11761f070a4387f6c110e0b6b0baa82d54394614a30e2e8210c3f061d390b1c9cc943d1e4f2505d79fc9438821ea10b5085fe2fe4b140109e09bc962da21c78a792c200428021d790b7c85f0c10d215153592c720414821c40b992c50045aa21d1905549f4963d421c40ae92c2a8c824a4d258efd86fec38d6096b0a838521c3b0e69258afe877f4394614a30af188902824b6625054385a1c12d61d6b058382aec6ca166258a518f104d44a2ded0afe5a896af8a0b54a512d1094280172258a00877ec37f6355118285f09628025fc50e358246c130e3c213012910962d0e1e871c48875ac2ed60abb0f0d8d442c04b0aa30e5199f1429455fc5845d8521c16aa14a32be2c7174383967c584c18ca828f8b1e291836998242e320a1d19555cf1614ea75c536e258f1679e650c50e35877ec9b896dc58fff8705a9b8b29c92cc25d7162dce65c4aae2cf3ccb48965c58e73947128b8b1c9d0b4e85be2b38b08010538871c43ca23ceea8e2c205cd58961c5840082064283208690e94872029d8b0a730b398214c38a61f93051987f4c44dd6ac5840085dc4e68a16910f4882644128e1d97046b84f5c106e3209046685aac10a617d30a388245ce18b744510d6543162802085b045d854642eaa0b550f508a422ee8b146b05b5871ac2ed61ffb1d6856d162a0e272337c252d1645ea0b66b9a2c50043ee27a4505c8821442c121e090ff8850dc119a0aa30e369c3e42bfa1dfd152e8521c390e1c6b0b35877ec130e1e7b0f7d8d8247cba1df509f1852b2f48b0a172a225691669e270f90afe8a974290e16870e35875ac2e761dfb055d94812e88b34f110245511664121eab04d5876ac38a616530ea98792c109615330fda8591c148e6b84b7c2c541c160e1c6b04b5877ec39765984bdc2c259cb70b226f04735ae16b40a0b890ff3916143bf61c6b0a838521c2bfa34b5046682b9c54b965858eb4854628b0b69851a5a5e61628621c70acc2c94242801698584669fa142bfa72851e208e91c28d57e8585839c3e412d60a870a518a0146182084305d7877bc12624a858f5687832e50b1f710551857f43bfa3c410a438721c150e16870e35859ac12d61d6b048d85b6c2fb60a3b0b9d851ec16f609fb0f038261c2fd6159b0eed879ec2c0e169b0a9d82aeca40a540512f88812463e23e5d11808ec043a1265052a82c7e8c3b7965058a0082a8c38da17630a36859f427c61f9d0a2e82174476e1c410f5482c84475e1e8d049c871d4280a7cf8ad02c5dc437e20b090ff397012a40b0b5512188e22410ba0894ae02d73e43c2e08cd057399012a80b16e52330590163ee20aa31a789c3e42bfa) (ReplayFast.packedGroup 6 0x152cb476dc5b47cde155d04918548cc6da1443058185e8c2d5609ab04298594c2fa60a53113756db63ee208a50b6285f8c3e5a1d08b1b6c28cc3c66153304298594c3aa61f2b0ae5876ac8adb09230a91965b61606526cb4b6c7af49799496d8ea298eb2e2db6e8d1f379f1b437da1f030a91579b61556766d0ea9870caecdb79853f3c559b638d6096b042d879ac556e1518b536db6b4b3c94a6d8bc987f742e45526d8f81989b62f4614430df65f1b62eba155d0df65b1b6120a0b050ab78cfc42b5d646d8a559feb42ca616c912245a1b63a8a5cad3c56852ac53c2165312245feb62ee21f2b0a558214c2ca60a330a058a7846e417bad89e0856a2b75b164304915aeb63ee20aa3044982324278963ad8f928b87428162ee92ce25b6b63bba1c1ca6d6c5d74b95975ad84fe877f42f3a1c1ca2d6c56cc3766085304a985aac3956152304918290c3c8617a30a819be229d5b60cd05515dab612361d08ab56c5f4c386608530ea985aac1556152304918290c3c8617a30a8189d7ab95b1523049187c0c16060a430f2195262895b16530ae55e2b614661e3304298594c3e5615cb2396582b610021ce705238599c102e17e7050b85b9c2ace5e2ca396c548c12461f030f2186fb2965b08010bb887a442b2214970b4b878a4283229ad0a5c5d4b6147a093d23e685b3a8a5b1d9d0df65e4b610021f3f0a93874fc127e171f04fb8255c2dde5e2d94f0828cc3c66093304298594c12a615b30a858294c2b9645150a0c82064bb9a1bed224699a22d85b0ac10abc530b639d21c04ba16c76a4abb21c6b0efd8b7e441bd582db7e685dc2d05b17710519874cca05b16490df8580b62c661c530bd58584c53116fcd8b5687ab4596177cd8bc98785aaf9b0a710a28855e28f9b0aaf12ae97f549d921418a5e6c711463fd73cdb83c9b734bb9a1bed2246822a2bb9b482904005b73610022eb70e9499a22ab9b69cd0a969ae3415c617192fea5a7362ee2092d0a4485e8c153208c50b8c5fb3613a217930ac18733427ea167b0f3d855ec3af61c6b0b35875ac2ed616db0e0d8721c17361bdb04b887c8c3d521e790dfc854e2899b15cb228a9c1e2b19b09850f925a3362fa615b3040c91bd4283160cd8ec98264c2ec57f4d8bd2859e43bf21538a7a6c5dc4130a70790f148594c28321e330b99826ac675a434d31a6c28b437e1434d8bb887e2428926f0cb6a6c5dc49a9b1f89044486fc2aa9b590d20bc595362ba617d31f295e53615461ebd19515a5362ee21fff0f148261460da6b8d04789893411ba45150f658772c10a609530e79850acef1a14f30e5e8238c51d9624d8bb89c1e4e8f2428d0b29856cc3b6622ed0f398214c38a608e30acc85dcc15e6170910b7581363ee2091b0b6d85f6c3a1209392e005de362b660a730ff984fa4bfaa16590f925ae362ee27d8d228a9c1e4e8f2165329465f6362ee21ecb0ae58214c2ca61ff30f198dc828b1b1f673cc6cc1b429cd598d9e10879c2d31b0aa30e0e8c77c68461bfab0c6c7e6c3fb632ef0bfc57a3662de4514b746c7b2c2b9613cb04298594c3aa617d30f198554c44dd4a8dba3c826146759528d8f1989c846759428d8bb89c1e4eaf216530bd1878cc281608c5268c5123610021bb305858206428320b9d0fa087a52c11b17710538889bc6eae387eb786c5dc42cda0a2d0e168b57437e1470dad0685dc2f61b08010a6e9d364841a520d2c868506410320b1d0b948548c3e561cab04298254c3f260b0b2814564362ee215b30ed984ecc376608530e298594c12a616ab0ea58502c3956152304918540cb41b17a30e0987c943912152ca906c5c743a3a4b88a106d2fd4103277f52206871a4edea1bed18b78282a881b08012efa872043f26155304298754c14161f2b09e582b94124646890df65dfd62a160b0b04298254c3d961cab344486fb297eb1bb337c48254cf3921cab3adc5f7d614920bacaefade7d428321bb337c48254c3b3a1cab04915e7d610021d290fa087a54173a1bed0f658214c2a561f2b0a9193bd629c61682bb7ac200438020921103751bd6be2a0800bd7ac599cb5eb08012c7a8219428ca169f0ecf8517c152a150b0e858214c2ca60a330b5582b2cf1eb5c550ef3563d62ace6574b47ac50043ee21ccd0ac18274450e21ca30a438721c3d0e1c6b0b3585dac1236147b0eed879ec3c363c2104b885cc4396208b10e84871d438821445165e84fd2caeb0a1736ea515d6ecea1770bcbaca5fc152959758400853742a466f89040c872ac12420953058582652dceb1c530fe9871c2eceb0a330b259b1d437e146758528929d2f4eb096b0543569d627ca0aad0506529d6c8ca0a70b93ac20043f26164b0e40828c4102a090cb63ac50c495094c758a9298ed2e8eb1705361a98cd4c76a176d17b89fed4d26a08530ad9954d4a502381ebfdac200496aa1c811c0f8f9c410a61fd30a1987b2c38a60953228a8582c376668d4b1dac50942c4a320919d685aac135608530b298542c2b965534bcdac7d3437cd59b58fc98294c10a616530a65986d6135641b5ac6a85db2fd6b46b52e8a92d54d16a45150df685d942b2946b5a15a828cc3c6608530b298542c2b9645153c5a50ad6d16a45153c5a8542c3a1608530b29992d62d560acb3f9a5e2d6ba2a70550aca5a2d63d9615cb04298594c299640b584d59fcd62eda17710b5687ab45261773596d88837aae6b1ca30efa8721c2cd61e7aad9ac505c96696b35841c87d9a966b13e70af39865412cd63358fc98554c10a61d530ad98542c27965535a28a95c54103209952c9ac2e7437d96935840085dc414661ecb0b55914546412176d3d1a86fc4125a1c890bd18284cc4697a35840085dc411e20a49162785b8cc46b1f2519d68502cab2a1418b61ac200429960acb04298594c3f261ecb09d98742c8a2a15953dea850643e821c80bfead2224eba95fd58f148caaadfab32cd0b4553f56100217d30545829c43a8215d4bdeac200427661d0b040c82484132953d58583825ac150e7dd58fa68c302bbab))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14192554820629f876bbd14388799cac8660c30af48541439ce0a470b338205c2fce0a170b738559c13ce17673b04826143c5241c30f648a784443221ad0f19856842ca644cca0e1dfc0c2c9a26b704b38d284435a15a122668594c28e61e730a05826ac64121f253661820e4d66a399934a65b30e3bfa5b350f9e85664bfaa1de135c685c62b1871de135c65a30e2c9a7af53861c56d43b6a15deb061c285c39ce0a470b3382d9c102e17e70b738559c13ce16470bb3828e4c6ca5295387c857f42bce2a5d0eda85a1c3ad60a5b1d8087d9c3bce13d91e1885684556e221904b3874142c9a4e032f21ca4d4e72a4e438a65933b415955643bcfe84ec43d921d052b418285c148e7c4305b38591c147263c4be21c57a439ce08173b049110c2cce17e73f815110e3f1a1f71055185f9c2c8e17670df38d284e7066365370e857f4618217f10a439901438d61fa3053e8261ccef2458cb9c1c50042b4a14a50b52820e4d66a306d0a738270c294614870b43871ac3ad6179b0efd8d3bc2dd60abb101c85c8465de1f61048a827943ca956838ad0974943bb20a39359a94cf439ce0a470b3382d9c102e17e7050b85b9c2ace09853f8188bd45c3a25390fc6875143bf61be70a73871ac138635b0bf81c5dc4fc0615a138819e7f4ba4a6b35299e85b9c2ace09850f1488bd45c3a1f9305298794c3a8a1f4504298594c12a61cf30f19853cc37e21e390528852e2e20709e70b2387184755a0966bf01d480ce93a09e6b701c9b4415454e038a128589464122e1d0b55876ac10a61d530be99c80e2a66226ea901de7f42ace08013bfe9acd4a67a16e704c2878a459de6e8d17b793b1427d214190df685ea42c3a61150b2c8a9b45c3a1e510e405dff6c6ca70f90afe8a974290e1c6b04c38ec043ece1f7105518591c2ece7285183685fc429ce64050fd199de28bfb1eb53c7a5e7f62c8e096710248eab293fb08010bb887ffcee3a4a9d0a4a936f437e20a330b19878cc126608530e298594c12a617d30ad9829cc3fe614cb0de9855cc14a61c730e389a334e53a17d13e9e9953438020a4105a0875043a625cdd09f4998243fea1da9050e9b9f4eafa1dd7042f87abc2b061ca30a438721c38d6166b0a3d879ec38ea082d0efa5d5f61546617d2f3e854f43a7a16af057e8560c160e7a750e51585f63d6a1bb514c78579abcfb4bbd3d3e5b9f63ee20aa309e685f34395e15832b9a5e9f6d77a7c7d0f4285a943e4a1599294a8e664299d7c7d855199ef4c6ca70f90e0e857f43bfa147d152e87e74290e1c870e35859ac28f609870f3d8f9742ec6443909f1871d43be967bd8a528239c29ce15833a165aef638726d14a5dec500414ca16650597879542b060abb111c8728a9b7b08010bb882a8c17121f45319e879445ede42ed0ec2826143e7213e90bd4872043f26145305298794c623e08530e298594c12a61eb50be98552c2ae61e4b0a398512c38e27985058c87ed42f12152d05ac826d4277a287d242e94cf42bfa15070583871ac12d61dfb05438728c29461403259e96e743ede7e84a59ec567c500a0a6ea99ec70e42ecd633dbe9e994f4db897d3d8fb882a8c390a16850a978560c4871653d840085dc415465bdd042985f4c2b661df30ff98552c2996654d0e389e6143e4a0a4105a085f4410921e852e6e84fa42eda1da90b7187ad42a5a1f8504da852649fba443d0b3193e72887b515d0f738a974290e1c6b0efd8261c383a3e5d0fce851f488726fd8a7eec2a8c2b3e1e630bdf829bc8f3a1caeadeec20042ee21f930519874cc3f6609730f4587b2c165616ab05d599a7414820b410ea09ce742fa208490bc4850c4e1ba5cdd3b6e84ef4b2ba4edd8dda8579aedbb175905ac9f1743f520b190f928ceb437da080b0a0c8287438a616730acc5737615461c030f01856bcc8ba1ca33d8e82114390e1ea90b358566ae1bb755d0f928ceb410161c0b0a0c8bf7438a61d530df6859cc2d960a1d0acc85db416321eb505ac84ef490ba715d0ae7856bc108a645cbaaec7a14c8ba7c5d09de9a574b2bb485d38ae5a5763d6a33cd0ef35c5763fce515d8a0096e74294a1ee70b238799c11ce1be70a738edb450e238bd04e1871042d0e77350a8a875ac2e4227c8be2ec5d6416b21fa9058c87d0c2f0a4908b22ec2a8c380615af20b88a0e43945485d8551854f43f7e166f057e8270c160e7a750a5153e763fda1fbf0b3785abc8f3b09c30ac19a8e2b73b15fd1a5082a7ce1f1739d8e3887f4c106614330e298594c12a6167309f98752c28160acb0dd987c9427d2141917ee86fb4143a769d3a6a85b8cb03a46090fc25da76f1da16e30fc259a76100208d10e408774c3fa26e74a54ed527413cd729d840087944390217a90e1084fa440ee1e29338e5d276553e7af4aa4ecaa7ce8e9649d84c289eb4a13a33ad0fd49d1e42c3a1beca84ecc1b43c5209850f1c87c943972236b04055dc7617521d45258e59c761632149d0eac5ec762b061ca3141c879e2963b0801228e8214c2ba617d30ad987fcc14e213e90f9287ce4168208d0a28ec5dc41466177304f986fc4106230750b1c8bdbc92da0b3909f45b876c6ca207939425d8762eda162d1fc459876943a461d84da8779af43b176b0a1d568762b9614ab290e52876565e380f290eca2542a45621dba6c875743eba7088ae0ec79ac63ae2fcea60eca264b309741d8a00894843ee1641d8a00829942cca1554ac0ec5dc42cda1e2d1ccc940b2a03b1db53fea580762f424700a00ec5c0c2a06152caff6c7b2c2d56626ca7f6c7ffc3e5614ab04298594c146616ab0bc582b2c276a41b4a9f6c7e4c14a608530b2987fcc2a961f2b04d58548c124615030b8191c32b3db15cb144a9c1e293db1ecb042998e22a3db1f5d2dc49553283db1fff05c58532c72dd6eed8a0087fe4100a0aa10b7459bb615a21d88a376c200414a615cb0e4087ca437d972ed8f499a3b2a5db1e1904dc85fe285db1f25170e87fcc28164ced84298594c146608331137513b615821ea8bc76c5e14170a) (ReplayFast.packedGroup 6 0x74533f998257413ba1c1d0efd84fec37f617fb0ffd871ac2cd6096b0eb585dac2836171b04cd82d6c2bb61e3b0fdd859ec140e15070a4387e1c3f361cdb0b1d85dec388e1d1b0aad8761c13b60a7b05b584f9c88160966b605c270cddd94c0b8aa9851a43aa613cb0df65102e3ee20aa31e108aec4eb6608993ab987a14114a55f3049c96fccec121645052285d8c3a127b730df356fce16ce5df33af986fdc38ee4c6524598751412ed5df38a829e1cc916614aebaf9de3ccc3e555f38a008560c13a2276304b8871d4164213f528f9c5b04388161f3849c99bcc3e9e1fcf0e4f874bc9166306d0bd759bcec5e614af09e78753c91667479049787514675962f38fb398dcc284a1d450fa2993cc159e48b305a7593ce3c52624d35c65e3ce3ee20aa3042285914148a09390bb187424f6e61c9f0a17852bcc6e61d450e3785cc4c3197b738e6185eb43e621f2304b8873d41519637384008b874675a1419040c874a4bc2975738bd285514ef664bb33b049fecc16ce6e73233987d3c6e7a1d2f04c285414d3296e73840085f2410ee16770a8289eb28ce71f710551871b4c8e61d090568825c4e1661cb10b9682cb4278a1dbd0f8985ed413f964738b629a1ccf0e716050a82824bad0e760730de784f3cc166154eb039c239cf31a1766bfd9c7e3c37ee1c9f23d9850baef67158304e89fd343e4547b38a578541497664a8d056752ece280257a30e20826a41642085904b8856f415a237ecbad9c7dc4154661b30bd285714138a17630e8485cb415a270b2b0d9c50043ee20aa304528c48c38821cc10b60825c4b9661c7509fa857d43a461de31b2e85d8c3a120a7d1177572ce3ee20aa3246987cc439621f190e8487ba43c8a5bb90bb1522ce3962618cb859c500456461d88b059c2614675a5fb8bf99d3ccc27ce3ad50df353cce37ce2bb904b38f084a7aa4ed31a7d8c304290e1c87054387a1c72321c6b0b35825ac2ed61e5b0b6d87aec16f61e070a23827ac3e36159b0bad8776c387613bb0f3d8211c2a76087b0f0d8226429aa6a33232984f9ad4671f710551871b427ce51630bda9c74c87a608a53be985bf47cba3fad0bb1859f43a5a1e450b6182174476e1d09050887cc42c6a168d0a7a825c2efa70aa3370186f8c37aa13d5056885d8c383a09710afa85c34791143d38fb882a8c2f4a69d30bb187c4c3b8a16fd0e8486f542faa66ecb4e9c74b43d065e18b8e9c56f4fda608592bd1826a2fda70aa30b228feb42ec54ed39a7d8c304290e1c870543871ac2cd6096b0ef58796c29b614470423854ec10f613e70e369458c91a617b50f8c9254af1a71f710ee287b1476a548d38fb882a8caea608a50ae2827142ec61d090f41826f44bd157538fb882a8c2f4a0a450b229ad4e3a12391b0bb15cd4e1546158336a985e94caa61c451d1e5b54e3ee208a51fa95d54e597a1dd10bfa5954e3ee20aa30bd285114388a3d6ea4a9cec04154616fd0f5e870742ec616c30ae28524c77de35ed0bd6852428ca7158313b182744d1ea08a5179e5c94e2c0a15050a739a3d411cd7c538a358a1c438d628c10e5f5d14e3fba70532c295914e52fa1518a229cfbdc388178539cc48528ab0a71cbf0e5b9214e50e24392b829d814ca72614b6b029d1e4c37f61ffb04b585dac3a360b6b1e108aadc4159479395dc8f084972633b90a3552e4e556e39193eea54e4e50e2096721c9caadc43597d9399049764e2eda1c2d13705364e641275939ae785db2ab2715a1052382004c5261ce7040b85f9c142e16e70ab38279ced4609670b2682e8410c21c810fc98294c10a616530a65878cc135645fca949c591465e962938dda8739c102e17e7050b85b9c2ace0ae70af38a1c4afc60b673bf18259ce426097d34898e674137a1ca30a518d5b42b0608430efd8eb5411ce1c6b0df38741410b6351d0a8c8c8043ad21da90fb38539c3a8a16313609857e464122ff90af95a44e280242130e35877ec6ada1c870b43859ac3ad61e7b0b038296c3a3221310e20876f42b8209e511505c84e678220792b1185bf2842714873d5187a0c39456c139cce826f42946356d0421877ec75aa1c6b0df38216c6a3a1f8d0a8c875a4531e1da90a7390e84299577e389d896452afc715e93b5191f8e154609670b8288bd43f26145305298214c38a6165305398532c2be6172b0f19851cc135645fd0fc685ec437ce56a31d6a8a724577230c10a438721c150e1c6b0b35825ac3ed61feb0b6d828ec16f609fb04038261c288e1ddb0f3d8581c108e153b23b187f14ec121bd90ef487d9c96c6097d04de85d8c383a1fe3044e82454718208e90ba1857e429cd4763b8b1829642e32736325b1cec042df97363855187cf412fa23dd0bb397f5411ce15833cb18774413ca22a10ede5e58e603e2c1f045282b1456a57163991287d9aa2c7446523518739c148e1667040b85f9c142e16e70ab387f9c15ce7823047398d94a52a33310ac19a5942bce1ca30a43871ac1236406309d887b242e0a70630ad097494e2057063a5118279c8f465d24a031c500412ce21ad1e108274488463322abd1c500429822aeea3d1d568c3ee20a090a779368c38d61dfb394285c1c3ad61e9b0e9d8c7c29b470a9b0f1d8c7c2ab476d15294a9c3e43bfa15fd152e8721c2cd61607295187dc415466e1d0bf895414c80976a389d8886b2ad471507341182c1a8d471fe72d515ea8e140e1dbcad51dc48c16ce25f1057394a8e28021f71055198d94a52a70f90efe857f454ba14870e4382a1c38d6166b04b58246c2936147b05bd8781c130e0b3b0f3d854ec7cba3b013c118239c88461c410f908beb43a420b210bb1859f427c61f9d0af288a8413ea15d10e3a874243d1a08c90aa48a602e2470ae731b29c3e42bfa2a5d0b43875ac14b63c3105b35588e78821c1d0b43851743ad60a5b0a8c5288e2c9a72238eda94074c9aa0b25228a8dc7cfdaa1bed0eb28f9faa84708f30b798a3b2884736770a005e08e3a721fe727e15a08e38d6096b0efd82a1c618160238400914547e6e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f7f0b1685e8ce4b61443040985854156970bb988f874fc10024b3b042985f4c703e1c710b198714c13166b3b0e408a5fceb296b3b85b293f529677080109e9828cc3d16553b0e4082d942bc2799537ea8e3faaa7717710bf2852d43e6a1c491dc05a4ee526a493b8a658732c15967ed504298714c2ca616ab0b399a8ec3eda08bd048e893c4f8761598b51dc6fb4393a149d0b1685e8c135a4108be1dc5f942bc21c80b61dc5dc4623e5c5b149a8532c39960acb04298714c2ca613d3051982cac2d560bab0ee985a2c10661d0b0538871c48bb61f6d12788a5fc2fca15e10e288fdfce3b61bf1059a858b43f1208310bd187d0c2c2545db8df686f94152a0b6530465276e5bde1becb8edc7594117a15d4b0edc7c0c16065fecbf6dc5f4c106608530b298255cadb716ab05659d64a8db709ad0b095eb6e45d61470ad6dc52f42f0a1698a56dc204c2f120ab4a96dc5f7ce72a1d3ea16dc259c2dce08010ab38205c142e09e70af382184174258db8e409a36e3f260a5304298594c29961e3304d59d352beb708850f0b5bd6e15ae13d7041b8595cf2b61c56a3adc532c159608530b29828cc10665b84a9adc7cac29560aab04298594c3aa60a330565870cc7ce27a5aa2adc4f5cd435795b8f498973ab2b708010bb8856cc27661bb304298594c12a60a330565850cc91127a5b053887a447ce17a5b9a5a85db2b4b715eb044d8e1a294b71d830ede5c96e12461e231e3f858742d057c5b92bf85002b8b743cb3b555b16e2ee21ef1056b8e73c2cad645bac2d8261cacda1d86ac2dc7dc415465a9b0bb08aadc2cc215610a35829ac3cd61c6b0b35825ac3dd6171b04cd8216c3c761fbb0fc387f6c3a361e191e109fa6c114a1ec50b6285d8c3a12172d056887624a3361e1134b6856a2a3371c6d2e0e870442f697e9b8bd299a6c2b5221010bcc85914a001669b8fb885114650252ecad4dc546410b6145b0e2d8296c38d6166b04b5875ac28d6091b0a3d877ec3e361e7b0a9d821ec160e161b1e10894b4299a1d4d0e3a9946c28021f710551871b4114a1ec50b6285d8c3a12172d0568966343b1208b10e208204413821bf50af185ed4eb59651b8bd2870743ee20aa3208d8d1f469de17310ee1883ba82370aa30e22851142ec61dc329645d86e8c36606b2cf59686a8c373b6d0ac69686e2fce401ab50dc20042ee21e9104c882b5c122e165704ab821c4983717d304198214c2ca616ab05659364ab03708cd1e798d3c4ba4a1bb534899c84a80370a470b738559c2cce0817050b8259c9bd609870ec38edb49af21c6b04b58553413ce14870dfd86f9cd95655eaa6f5d81ac9dd575eb8e66910aaabd708e7379590f2c3a0a76aaacf5c5634394616870eb58296c2a323cf304f385934171a7452a775d2bac2a32085b052d871ac3ad61dfb0b43932aa95d73cf33175871acaad562eb8a0087dc41546146b048d85b6c2fb61dfb0403870743d864a6d0e4385a1c2cd61d6b04f587c6c108e0a5b0f0c82b0438821f2105908797441be14050a3e82294394a16c5049c876e42ec669d30e84852a42e5a3868aab5c50041546099b042d87eec2a0e14870fc3878642e460ac10f6182b0c383a176309fd86fec2ff61ffb0b35825ac3ad6176b0e6d87f6c120e1d1b0aad8276c16d61c4105909c6ac2952696d0f8c941ac38da17b50b3e857f2a0d70ac519db581ae28020aa30ac187a0c2ec60ac30f628d3bc38d61ceb042d8521c2a321e190a518f3cc15821ccd0470850043e420b210e0287f6c1076166b0eb584fec380e3e5d16c05c6ae3ee209390ad485fe4137a16450b62880f42fc576ab84008c47c6dbe1c71053898cac14620a330e408214c2e8214cb054a850342ed96cab8ac1932ae5bf21722ba55c2ab427ca176d0a6582b2c10a616530fc58592c3a1624f10fda969d4393a0994b795c50942c4a152505928c8245c3a16ab0ed58214c3aa617d32995c54ccc6571c7125e5829c2fa5714311266851c43a221e410e40554aef1da1f24b295c78142c621c70bc95cec04280216fd1bf39114ae25715d10ec4544ae109a1c4d0b9b504ae13ce084d05c682934985617931300829fc377e1d87123a825ac3cd62ab6b915dc62cd5161ea52cc5508ae3ff62bb10bb59b0ae16d62ab6a615d90ac397e60530ddf590ae3c2e442bb7459da8af0572bb118be88df46311482bb8c59aa2ae0571ccd3b51540ae2c86292eb015c59642e31402b944a8e4ccb43a0923040c9df2e163a452cabe5c2004512a45ad0a0c820641682207aa5e5c20042ee27985393c86fc2879717d304199772e10a616530519992d2eb972fdd0b345572e1002688b19d68b874d59608530be9873cc3fe650cb0f928794464121c810f55821a438a613e9103b857cc2e7245c4b565c200413e616ab190490bb43e4a080b0a058714c2ca60af304199432c3ca21bb10e40821a427d21739057c5432e10021fb10e18872043a5213e90fbc852e2ee9708010519858cc3c6608530e298594c2fa615b30e79857cc14a608f338a58ebccce1266090b4e872743a521c810e1887ec42e7209f8b8a5c5064103261c505949302afc970aa30ad98214c2d5617a30ff1820b47aba1762bd25c5dc43a8a0ba918369a22c103215850ec2856cc10a60a330fd9825cc13e616ab0df882c642f4608310aac8204c2bf1504b8aa69458ac0973ad518605012e4cee155ebfc5c78a4130a6d090e4187ae2ef171dd10abc55e2e15461c4532a985d8c12fa3facb5c5cc23c9b1636a104c385e1c38d6176b0f1d82c6c761d4d8b8a4382a1c38d6096b048d854ec761d598b8e528f084611e2bb8b8c5c506c3c361c6b0bb5877ec3d0e30c0b745caadc28d61e6b05b5871ac12d6176b0a838b95ad51739190eb8852c474c230c0b145c5004158214c10e2c5722e2eb6166b0e438c302e91714010e6082b0412e21c790e58854e2d11733ad170e98712e117084d0b2682e342c8e7b0abf85c270c39620804b785ceb54618221ad0b43875ac2dd614e0bd85c5f9cd6155b0b8fee9214ad617) (ReplayFast.packedGroup 6 0xb2b0b5582b2c16160aab0bb697154132a14bf049195ab42b3a141304615115ec32e1567040b9015cbeb634b531409815ef8da1e16a02bd7e5c3a0a4796afcbc785ce5da4796a7cbc2a4c2d261625059297a1a8f2f34b50f0b822142ace081729ad8c47c2a467a6704918877c14ea08330a198594c12a60acb058585db42b2a14e30a0987474c4f161978fe19669c3dce43870551871b43fba08170b238e75c27ce15673d33854942f8a1d050f028239c29ce55672d0b87b14158a4d17298b82da4962e176304c38561c38d6166b042d823ec290e1fdb0f0c8546494da14a309dc82aa43d9a140504d89f16a962f09830f5e9b45aa62f0aa33ca69385c2ec60983368bd245c2e454d17855187b0cf29a4e170bb18260ca22e64e7248bc521c822e1c86a88bc23ec29f641178e35859ac123608472db65385e130e15870e35859ac2a0e09071edc5685ed02e09870ac38761c38d6166b04b58216c290e1fdb0f3586fec67e22df925369d39c645a1e18b40bc500438da50e70e35873ac10b615db047d8521cc9ce4a6d0a5187b34dbce0b690f0c85464155274e73e2d820ec3e421d6b0e039569adbcf08010a0085dc4383a13fb0bfd8b0bc2cd61d6b0fed87cec2ef60a7b0a3a8779ce9ce1e190b90823843e2a0a410e60871e427f20a2d04c6872b4c74e176d2cda86fc429961c8104298c41ae9cf13b90e0c87fe2c9cf0aa30e3682b0c138617630f668260c394550e78a3585cec3bf6080716fc8707428020b69106f90d9c2d0e1d6b0b758296c67e21e19059082aa411c143678a00980942e4663e5058685a842e29556784529259c80ce091b0a8d9859c3a35496784c38561c3b0e61678e35859ac12d6085b0fed86fec383a0b69110e826e43c317a6789f38559cd4cf47a721335299e2b5a2988b933c5dc414663981198e5099e7dae0a711008825443aea7974ba33c5c1416cd5467a27685002c8cf0aa30efd86fec38d6096b0a838761c41021dfcb033c260cc41140678fb882a8c388a14450bb1874243fc60b8914c451e9e2fa6083304298594c2d560acb19048e9fac74f0a330a998214c3aa614cb0ed58c8242ed955a7b1f285b0c94d945a7842d88c2438b559a7853a8591cfb0e43870af48205c2ace1ee72ba392a9c2a4a1e050a739d86c16d21de73a559dbec37cd4aa7a09390a9c37ce6f2b2e2d50a9e3fea154d1a508adfc577251633e299722c618214870e4382a1c2d0e399d0e35859ac12d61d6b0f2d8536c2db60b7b04c38511c3bb61e7b0423854ec14b6792b044c9249c2bce68db23238c8249c0616ab04738214c2b0608450be99b844818d4927b1638239c9c06311f30235049e2ece502737959380c950e1be70473977542a9a34a115bf8aee461827c530a438721c150e16870e35859ac12d61d6b0b6d82dec130e14470eed8211c2a760a5b31635409e1546311f2e2d9921c37ce5dd50aa68d28456fe2bb93e298c304290e1c87054385a1c38d6166b04b5875ac2db60b7b04c38511c3bb608470a9d8296cc58e08e727218261485da176d0aa28284c395a4ac70bb187d8c2f4616ab0ed58214c3aa615331c0f52b1e398614931b408feb2c58f14010fb882a8c2b065ee534b685d8c39864f472063877442ba21c410e8487c84164217ad0f465031e2af21679267c9006c2a714f478f5282294af155747859287894623e08172e2d86f9c2a9a34a115bf9f14cb91630c10a438721c2d0e1c6b0b35875ac3bd61e5b0a6d82dec130e14470eed879ec108e0a5b232387c64c90e176709ec9254c3ecd46479cce9e4ac113260470af39511c15964e430b298239c106615830422852a4af99544785519d874105a32b10ff185d8c3d0609bd0b2285f8ac08f14010ade85bf47cba538704739390c2eda082d0e5688edc38821f210590883043d1953878422852a410b14387bd7a82d9afb0f095d0fee82d9c2ace170522c38205ce8e945878dec9d8243ece3d9f143f5261e15460b7b04c3898f42ec541878e438c0e42af15e878bd18b8742d5608532d8a55a1e27ca2c90b343c214c2ca60a330b5582b2cb8a94a8785b387f742ace1c6d040b9bcac37ce154d15bf8c304716e5162b243c2004d6f61e250be287094860e148509e38765c16ee176f0df787fbc29de0aef0e9b85d3c3b6a1705326a9a36cc60e7307843082e8439016307a6fd87bba860f14013e0384f24105214290ba38745c2eee14f704078583c15ee0a370a3b87bdc3a0a1e050b829d1ec3b6a1e770fdb99354d1b615830fee937ec3c3256fb052d8b0b43ad6168725365f01eeef64f7b04f385dc4880e09f10af89156a880f09670f0285c14cff61e47058b82e5c10ae14d70f6b8725c3cae64d5346d937ec2aad67fb852385f9c3dce75fb0fa386f1c284e09a70b638249cc9aa68db0e93937eed2760800bafdc2d9c3fba16e70e738579c2ace08170bb38539cc9aa68db200d82da4edf61be7307d95beaedf72b7f0e0e55bee531e2b8f3f6a8532c39960acb04298714c2ca61f0b0fc585a2c11aa1fb52c7d8578416ca71db054a9e3ee153a1becac7dc200439027275040a8727449e160fb84009d2ac526a0acf0dfb924ea9ef72a9f20255ddee2cce09e7386192224148e1ce7216d5adee1002177122bd87a44132209f10af882b5c122e16570e2b851c43b6a7edaa2bdc5f9c10026a7b04f6857b4147a163d0f1e82e8c2d4e14df0f5b85b3c2fbe1db5385d82184174252db0e405a9ee148e15e70e739b1eca8f5627b8f16858b437e24adb0bd15b1eee8f62677216d5d1ee3b6a42daaa3dc559cb0f5647b8bec84fa288f715b334dd84ecab0f70967040097eec10ca14650a8f876d4563e0a94afddc5d9c3bce09b5326a8279ce4466c3aa3ddd2fd4a1717bbb8be9856cc2a561f2b0538871c4cb7628950fae9ba34da9a1f250bc285a0ccc3965bb8a0c8548c163a08b931c45a6ee10a61653051985aac159674d4a0ddc2004526a14cb0e6582b2c10a61c530b2984f4c14661e0b0f4585aac3ba61d2b0419889bc14e2632b10598700466fe))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b35046692abc16cd406fb6578259aff5f475b126b98cac14e21c7109f386f9c28a217d104668d3c42b062b7f18608aee4290e1c87054385a1c38d6166b04b5875ac2db609870a238776c2a760a5b380a82d9c955e1f6739a99b54c3d4a4f770b3c858a42a7213e904e1876a4ee694aaf8f16927f2e55f1ee72e5785254d76e7cafa5978259ab95f4edd04f35b2be2bce1d673257952be2fba1e16b257c785c2f260acd2c57c50b4b65d68af8dfd88ec4415970af842d8716c14b61c6b04b5875ac3bf60987058385a1c78822f370b7e5ecbe68ae722aad97c4f9c69e277e2a597d90bc39aa15672b178279cbf6e4dd505b39b8bcf8da1de73497891bc825e53ed0df65a4be2a161d0b3897c214c2ca60acb26a7504be48de09950bf29c1dadc5f542f0eb39df34cc5d562fa2e78779acc5f742f0ef38785cdeae61cf263b8532c15961be704298594c27ca1f0b3b6b893c2e85f5f4f0f0b550be3fba1e16b217c2004d19e09e73ee784f242f9216f727a79935488f63f6321e782574db5a1fdd04478fddc2b2a099504fb8559427ca29350efb9ad3c845543cfb43b9233afb9f15e7326a97b3cf8da095d0eb393d3c919d45cf8f658572cb39f08530b299273e29961e3304d597152c39f201135ab9dd5c86ad5ecfb26a9a36cfdaa176d16678214c2a1666d4bd67c548cef960922b567c20042ee21fff0bd18710c3c4617030b6e87054293a150d055a9042438421789046287c42d19f5fb704f35233e13ce156736ea8785c16ce142d2fa7dd7ac27cd6f4f8bb48b5429e9f1c6d13008c2dc130d674f8ea29a1b43e4a44953e365ad3ec69e3e4f0dfb875343bed634f85af875342ebd7d4f8bb187af415f96d4f8e298792a9a9f15b531db5d53e388617a2aaa7c50c4f30a1ead0be98bf442c19694f8fde85ad2929f1dd9051c820e43872221921048291c2fce16e70ab38785c3cce1ce704b38205c2cce0a170ff382b9c16ce4f8f0f4984f9ce89e22f5310e5d13e3f260a530aa98214c2ca61d530f95826ac279628953027c548c124617030e81989b2df1f17030df653e3e14ea094d0ab385b9c8f1f1e170f499923c39ce0967040b8599c142e1767359a82d9cf51e22f52cf68594c3c66140b0565826acd81e15e70b728bf24117614bb0e35859ac3d76098709dd85354f41e082d041a5ea3e2aa61d5309e58a254e91e1cd517e494fb411761bed0e3582274793d748f8af38e2ecd1b5648f8ad08739c28020967040b8599c142e1767359a82d9cb3da16530f198502c159609ab36078579c2dca21633d079b43cabc2410f1eb8851ac3cd614c13e285b43e280208bb0a5d871ac2cd61ebb04f584eec29aa08350e1a82cb429820a10a087c50043caa55e1048a871042982229f0edd820b43c697a0f8bb882a8c3d7a17630ff185e8c2f0a1f250fa2824b437e16c0fb30e9eeec10a61f930f658a2548f7615030bd190a34118a6bb8a807c9804130e1d870e35825ac3cd650c4a7fbc787437d977f78a8b87934286d67f78ea38793414cd7bf78a00917dc2d0215810ea396ddc3f1a757704538bf24ebee55f70e635d7de14725dd4aafbc57a491ee1f60a2fbd7bdc5cf179f78fc98794c5c3a085304a9856cc39e666090a798ebcabdef62f7364a5bbdeceee1400a77bc7d9c2ece08170a738c1b411cd7af7a464857f414fa6466a57bca98c621e52f79651857f2c5ef14010b52828e496ee65771f0c829d42dca55e117e4923dc3ec21e81287b523de39d65d770b75543de28021c410560873049eee7823047353dde74ae30c10ac19061aceef0b550baa854546e115b778ea3871342e4d4b778a3582dac69e21c6b0bb58a044f2ed5d778e35875ac3bf63218babbc22ec51ba29c8b2bbc22ec51ba3a18bcbbd25dc296e1f8d0e5f525de389a1d8d0e5b545dee78a6e1537b2505de299a2fc8bf3bc7c1480555e778ed48f5a2dcef28953a6c539de512a636cbb3bd7254159a4464b33bc2334a2c546778b729e252f4ef2c2f3536569de45fe15070583871ac12d61dfb0e2d9c382f8ef16291916876a46d394c778fa69814ae8ef14a904229b00438d6146b048d9d802d0ef25cf0b7b521de392214c8b83bc200439021bed3e369f152ff6f1fdd3af557ede102e6fb7b6e2828e439ce16e733dbc559c9baa0b66bddbc8044fd695bb78fa6920aad76f13b13edb9b712e76f1d19267c85462c76f0a330b5597152fb6f79b72adb87ddc3c1e1f0f2f5b556de15ce16170a0b91f5af36f1dd9051c85f9c2dce1567040b8739ce8ea0b66bf5bc2b9cbd6f1401055191f5c279208290a14828a42eee14f704078503c2c1e4737053a9a99cf3ae1d050f0285c14110a095d0f3b855dc3f6e148f0f0c85e4c10b60a5b0e35875ac2fb60987057d85a1cc9ce4a6d303387fe28e6f13f7249b8724c3d2614250a9282c9464126f2b270193e5c291e16ab0bfb879dc12ba08530aa685f4cdc227b1ca49bd88dc12ba4ad7216b87edc291e1e190bc98216c14b61c6b0eb58261c2d0e72370bfb9d2ac2bed72378551855344f816237b1eb96f5c291e7037188f96c5443be08530419828cc2d5616530565971542bed70378e82878142e0a1e77161687edc2b064a6d0fee85a1c4b121e18a3ebc5f9cf7af1fe7366b56f5e110a68ed368052f5e29fe17930fee9412ac7af08013e6b96b5c2b2a09950b2987f94102a0a530ae59ae52f3af0801353391e9c2a4a201135ab85654132a1f650e40878843aea0870bb6bc52743eaa5686b36bc5db4385a0a2d2c1656b5e3c660acb205a52b5e2e0a45153a3a82c94c50142d784429cd5af9af150b2ee58742ad9af08012fab8219428ca1d6f0ecf82a542a161d0b04298594c146616ab0565971542e3d5f578f3398d5adeaf176d04d69299aeeaf1ecb0ae58214c2ca614cb04d59764ad6af0a531b00966d2e6af1e9331409f1b2c6af1ce732ab50d5e1002159504ca87d942eca1c810a0a86fb2caaf44570e4985e4cbeb60817188f98a042ace5c5b302b8877cb62a08330a19870cc10a6165304a98754c1466) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3999153b65a062ee21f93051985acc2ee61ecb0b5586fc42f4614c513d68ceb4c93a6acb18838a3bc2cd1928185238559c37ce1f8d21e58a63cd1b614cb1cde92c7bd90315830e516b2063ee20aa3048d8261c288e6b52ea40c58b42f461bbd0ea185d142c258481aac995713f1030aa31a508adfc2dfa30c104de9c004290d88819e799606c733a604ae840c7ffd3e019081840b85f9cbeb60a170b338291d9e01bf018f118587412459f01843e858542969af01842999f439e039b01160c8785c2bce1de74b80c26d4e72a293529ad971bb0e03159d0b0a7ec062ee215ad04d68b2c3360315a1160c85dc42c8e1e170af38e2ecc9aa2b2f7c0086f9c129a1de7149a8532c39960acb04298714c2ca60a330bb985aac17560af30e958734dbc0285018f1686fc42b5a910104918788c2c3a0b030df685e8c293a14c50b0964406b2da28b10e098290c620e1e3916de82983bc0314010fb882a8c11ce84010421858b42f461fe305218539c585e1c1d05b4824545aa2085b0a2d8716c2cb61c6b0b35825ac2ed6146b0fb58246c16f6080704c38211c2a760b070b5d8f6243cba17630eaa825f4388a1d8304f2897a438823d050e84610062c5a725afc00ca63cb5ae14cb0b298214c109616ab0fda878b48aead0018e218a2c320031ecb3c7db000340033f9f0a38700063f161fb515c05fffe3886164337ffc5e8c2a061becbbffd507c3d9615cb09e58214c2ca61d530be998ffae7ff15b30f95996eac7ff1e330aa992c7afbff17d334dd820cadbff6e8d398f537fe10021da10fd08291c2cce0a172c6d8579ad3ff7cff0bd2527fe142e1de70af3987fee72a45cf15978a4d488f622f50a658732c159608530e298594c2d6616ab0ee9872cc106664ff05385f3fe154615790e3c8760cc4121538aa7fc2574d19964ff944a92874fcee461f04915a3fe37ba1c1ca47fcb0c42ed970ff8a7e855f416fa15dd18ef5fdfe4c0209870ec3871ac12d6085b0dfd97b928eff1fff0adb8793427fd6b7f841b87934122d737f8be9850cc3866561104298254c3aa61ecb0dd982aac512a741ea2bfc7ffcb37e417f0f35825ac3b0e79bf13008705a82ff14010fb882a8c40922bb116dc82dc44c42141b0e0d871ac2cd616db0bed82dec3e361ddb0f3d9e6fc154a6bbf3bdf85d8c12261e1323df8523429621f310e58871043a1215390e3c859e43d821f7538955defe15461ee304f185fd28f7f0aa304898784c3d196bbf8a0082a8c13ca1c1d0e20852c48b7e15390b3c8760c11ea17630489872328b7f1bc326165e6fea37e6dc4acdfc245444fa204915d88d882a37f4abf3c1f9d0fc40921e610eb0851ace1922c710e3590254b83a0a07252d95762957f14013e9f8aec446fa0b711bda898846602141b0e0d8286c3aaa1c6b0b35825ac13ca16db05bd827ec3bb6153b0e2085e9429621f710551871b4a67e17630ec19fd3469c21e8ca59fc760c3a5a17f4a99fc2a8c11260b130f465f4fe154620490f3085d8414aa17950a35829ac3cd6156b05b5871ac2cd6096b0eb585dac283615db0f1d87e6c280e1d1b0ec38276c3ff6097113b1872c42a7216790ec185d8c383a15c50f8982c4c4c71743f95d888df46f6a33011c445e0fe2ec233ff2115820f446fa37b5141796612807f15b50b9f5ff7e39921ca504e4857247842308f048d8546c3a360b1b0e35859ac12d6176b0a0d8576c2cf61c470f3587b6c2f0e66df0ab88568440922ab7326f8291c39ce08170b338285c2dce15670f0b82d9c13ce0a4d26ea59b7e29621cb13a0e854e4fe4a16790ec18505c15461c1d0bb187ffc382e3c890b86820b42be964df8ef39137e2b6a09e6bc6fc500412e20b710a5897d7c38d61ceb0aed9b0b429c15f5f8a00851ac2db61c410b609d22c3bb61bdb0b3585dac390e1d7b0f918223427e9435f8e528f0849b16091b0e8d871ac12d615db0f6d9b17af2bf14010acd85d6c28b208590f60826a2c2bf097105689813438d61ceb0a439d97e28021cb104e1894b412e21f230f68873d429c21f210b9085a34380a7a1d0fbd5b17e13a215830f91859e413861538a22fc506ce3161c6b0efd8f1c290bf14010fb882b443da21d090b6285e943c76153b0e35825ac28d6347d050d871042e423388a5cfc246c3a360b1b0e35825ac2ed615070dfd9cb229b3f140104d282e944c02247504c38761c561e1c6b04b5852c4283615db0f3587b6ce9161c40a74fc2004284a162519048ceb45c3a16ab04d5856ac10a6165304a9852cc2a1615cb22669808c8a2a1419040c9cf343ada589fa84f87d042e5259350b4a5427e10021c810454824842e3a1694b78fc5dc43a8a2b0105d487c942b0a357f1bde56c7ec49a1bf0b58fc5134e9b14b1f8fc698caae63f2895288f54c7e130a2cef0f1490bb437da13e905a282de4ee96161d233a86fc2f23f33af2f215647e28320819058e927b4f59d511f9f379ba34124615230f8182c0c37da1d9d0a218babc2f45461f8dec9287c37da1d9d14b75287e10021f6d0a8182c742f4620b30ff48290c38021668ba0fdeb3c1031541faf368548c124616430e2186fb42a0617a30b55826ac3b5608530b298754c2fa60a53299555fbe123a6115301584fa2f7df154d0baf56fbe3d6a562f395787354d1b62b2f223d9d7bc292a6bb70f739f2baebdf09e70eb38559c3dce1de7149a8532c159608530b29828cc3f16164b04199b1bcfcee0b67051c820f4b8de09670bb0850b495df140109f387ed4299a422b1bda91dbc3da20ad137b7871ac10b621311ec187104e83a1be71c9e82ab42fa217310f068250c29cd6f6f8bb887dc412361d0905c48ee028edf14013537874642a32213132b7871ac28d6179b32298c8b4388209e909e0859743aa9656f8a0d859ec2df60b711e108572413921d1b3a0e825ac38f62d38af37c2744d4de5ee50a35879ac38d6096b0a0d8746cf8dd6a6f842d8296c38d61d6b048d8586cf8df3c2105b8571be49ae41bab637c785c2f2617dd20378935c14e27faf09f3851441472) (ReplayFast.packedGroup 6 0x20490a35829ac3cd6156b0e35859ac12d61d6b0a0d878ec2a0e1fdb0e8d8761c13b63c217af08539cde3e1f67113e871f42dfa1f3d139b7d78615461cb15e707578627d21da94b708812410aa146b0f35871ac12d6141b0a838746c7842a1e10f1c8539c2d721cb10a28825c343c317710fff82ea43ece1e2d0df8856b4168a162d0bd182af42c26296709de85bf32dc30aa31bda8aec595c20ba90fb38fbf42a2a14b10eaa8960c3839cae18a73ab38414b23efd0de0859a325c31e170bc996cbcf65e82e18ec686f9bf9c3179338626f38650ea09710bb18591490bdace185518ded448ea2bb114dc894b44c42141b0e0d8286c38d6166b04b58796c2db617db0a9d8226450ea17630b22826f4f2bd90e184c288dc3c1c35c1d10248aec46f6a5984ffb0c25742fbacf610f0b9ac7cd2820966e7b0c585c28021f710551a4d841722179104288275c2a2e143719809ac7c3bf60b570e358506c2cf61f070ab88715473f993618a0b8cc043ff6176b05b5bb5843c2e6b1f09f3675864a5e1f70f6b0c259c40922bb0e6b0c539c3bcef561b8a5856cc3766085304a987b2c2d560bab0e55b258437da1f030b118290c5161c961ea408790c135a2baf0b1174586142ee160c8b0caa7ccae9e161e760a2984db89c1618b558c4255e81fe6184e182b15ecc214870e35877ec69de08e90e0e7d987d4c24ead0ac38761c2cd6096b0fed87b6c37f609390e0e823a43ff1ea6198608f28ce46dca61907682a8b14c3c2a10ed28529410721c39463087ad5f8c2164d3cdb7f18613ce1bb50af385d9c3bce162d0f16a060318c31401595085255ad42b06147d0829942cca095f0467820bda642306d0ac687e343f5e1e55556082a7b60c3177104ae85f743c5e1dcf3a3c9e92c130a1e29383c8ceb42ca61f450f1996c7b1f430aa36dd0bb6843a7a09ff0f67870bc60dad2a10ac687e3490b9dba185518700c14061e030bf685ffc2b9e162f0b918c1b5a54214870ab787e3438d61c7f0bcd85f6cd815eda1c6d08b065a5421dcec6d0ed685a542533cdad0c5634389a1f8d0b2384f9c3cce14010fb882a8cf04616850be785d3c3bde306d05d78270c294614870b43871ac3ad6146b0bcd85f6c3bf60abb360587fe44a7209150b90947cc3ca9d6a18a00850a41452148f0a3b829dc2fba306d6950855dc2b1a1f8d161687fe474ee14a2d950f8a8413cdd2a197b793b152941e2a18b268aa7cf36dc2a185738505c2c2edca0de50c5934a939dca18ff39df35194254af5a508279b19431e170eb3b5c836943164d154f97adb294309850f148a3bc85dad8a10a0cae084ce11d8a18bb89572cee960b450df8829459e4213e90ad9876cc27661bb304298714c2ca609530bb982bcc28161433137573c8616f214f90a5c8cdac3f61d7218b238799d4e41e7218dda97bdb4e4314017d10829942cca096504c085e0506420b1f2511b8c843e3eb32184da9790ba64309850f14bc483c6431c4d0f8f826d5b7818321e31086ed5ec4208cf04c2878a5e242158d0e2687e343caa149f054f822ec29761cbb0e35859ac12d617eb0f3d82c1c673a15fd0f419261be2436e8d17b793b1459de42ed17cf850642c3a57ef0fd9851cc10a616530be98294cb38a5422fb10c8bfc160e096b0575872ec3ec2641ce310c747d8b821de6fd10f5f05f842a5c10a4a86ed51442158d3dfb62887a44213e7046694a53a4431551053887f4c38a60af33fc585d9bf843a0210a4aac084dd1a2f6f2df793b15b04214cf67e0826143c522cef0ebc90bb428321bed5c10c58753f81d8218a168e2ec623e4e430bb69d874ccee3088d810c71342bce38bb6de08779b404368c30eaf8557c136a791f75e0b6f033f8354232bf78594c28e5cfc18bb8851bc299e531f38a575f062932d9c152e08779df78208cd35de7ef079782ebc109f376f062c5a1e2d58e07af06389a24d737ab72f06717617710fb892e7c2b7a22ff1f0c84f9cf4121d070aa8853542cd60a7109dd85f4c10a60a330416828b4146a1bf10e088fadb4b8385c10ef3717062b6ab9c0c2e0d137c13ceb9c18b2698d5bb3835bef0ac685934389a1f8d1f0cb470413cdb1c18536a3b03a3831de70df3972bd4383162d5960707062d5609ab0ed58214c2ca61d530be98294ce405cec18f269b7fb1d83dc4140c085db42b1a1d6749408279c3cce3e190b238785c3dce17677960acb03558309c3055d888e42945f2c18bee8279b658314010e36820b43c5a9f4104738560dd902084514388adfca2c614870e4382a1c57721c6b0b35825ac2db6080704c38776c3cf608470b4d854ecfc96755360a0871043fc678d30a8a8beb4656217a505c487724383a23af2f3b8e3033e83b6410429b2d035e8308010bb887aac13561dab0e298594c3aa60b330529854cc37e208310fd8893343ca21d110e4072d062ee21f7115bf8c304a2c62bb90a438721c38d6166b04038261c108ede410f55856ac3b561c5304a98754c2ae61c730a9982c6437e20b890e84829158282b1410e0e82274122a38c10ed4881db628313bd053e87d9c7332171105ac705061546f8810bb1825f57881de41855185e8c3fc6f8810bb1825f47cba5292db20c5dc43ee20aa3051985aac37e217a305c487f8c56fe30c128b1be204577214870e43825f43a121c6b0b3582914130e08470bb1af1067cba17e2ee20c20042ee214cb05658214c2ca61f930519874cc2d6609730f4582cac2d560bab041984ecc37e217a30a628c41c39021e510e9487ec45fba13e9041885e24679a1668ffc0f3e042ecdbf8184debe204c94216110b549de2b9f03162d0fb882a8c105a1e2d40c08239c2b06ec813abb8a1c469422b7f28b18521c390e0a8715dc871ac2cd6096b0fb587fac2db60a3b05bd827ec100e09870a238566c3bb61e7b0b038211c2a7699810bb187f8c65620b890e8488ebc288a75530f546660628021c450bf19d54c12fa1c413cb1870742a2a1f671f1285c847181818184c2878a52d0208530ad9829cc3fe6660909f487c94117a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x91f04ff850dc2ffee6b1703886efc171a09d126cf829fb10e31fff0a8785e4c291dd071e3588759d80e1e071a80ea4ec4aa55c071ffd882b9d3761ffb18fb882a8c3ffe13cd0be68567c12fe1d7f0fbf853fc395ee6b11e3885afc3bf6158304e8871ac2cf61df4cdd8c799c11ce1ee70b0b8591c282e1fff5ed88705b27632a9f71d8c5dc4fe6a5c550bb68284cfbe9bdb1f358be6c42b4a16a50f0b84f9c78e209d10ac1877ed9ea21c6b04cd8576d0b6354670abc7e6c753621ca50f528c23c78e21e16d4d8c785c78e21dfb0dfd85fec3ff6cf510e35825ac3ad6176b0a0d8576c3c76167b0a438746c13b60a7b05b584f9cef6608a52af979ac6109a2a9f20da71ac63c2e90310473baac5d5a29fd13a4e7aac62ee20aa3785885514114a14a50e5287c9516620b850bc286fc42f461dad46588780ce93a2c39042684efb196314016c58a92c414522c395c5884fdb49631fff0e0bb0cc50662b8b18426ba143b16314010fb88210428820b910bc8b7cc3e16314010fb8b80c53e6208410a2082e442f2209d70febb7cc739a20970cf98c5dc41546ed315c9882e2437e28b3159988700ce93a1ca305c6821343d0e1c7f09df85dac3e6209d10f0d825c316630aa30fffb38c366631fff0eb38705c145a83316198dc22ce93983318a008299412ca09813f668527bda6316a50b0b8591c282e1d670f739d27539a2084d135b84f9d0a63158304e89e37b72631f710551a44c4380614670e518521c9b161c6b0a229dab3226314014f18820a4145208c70f0782e059da2d3d0cf18c2a8c3ffea6316718c54f43a7a0aff3a4e85bf4109ad4d10583698c628021fff621885e94388a1445511887e04174e16810ac09d274171a084d04539bc2c2e4da2318a0087dc43a12091b0e8d82c6c38d6096b0bb58521c37f617870e51980942b721fb90bc0b4f4388631e3b0a9d871ac12d6098705438e2f5d902b2d1054f8527c3b1a2a9f3ddb640c6705aa450f018c7a942b4a09c90ae48799c3fce0ae777e867f46109a16bef7e8c2a8defa21c030a33bdb43efa314170b2387dc415461d0926c5b3b44611e0b1b0a5185dac2f0e17630a618759c3dce1c1cf9e8db7143acea6d0e9e8c2a8d0ba2091b0a8d82c6c38d6166b0bb58506c3c761487040d85e1c2f4a14a30e518e2f42ec608790561876c412e185d18fb887424288a99d0ece8c5cc42ff199d18fb882a8c3a121cd10e3c8576c3bb61c6b0b3587fac130e1c1b0e438e2f412e214a30e51876c41306376ce768c71141306f6d1a6c58728b6da345c5207c99c242e326114d368c7b9db5a21e16c368c6ed48129fad18a1285894a2eddad18bc987f9d55a1ead184e89b9f355a316470573a8b4413cdf2d18f188592365a31dfb04c39809325a30b5f0ec685d7b45a317dd05668505db9a21fd75268773463ccec0d0ce68c506c3c361c6b0bb5877ec130e1e8730127534612d609bf0543bb20349a314010fb882a8c380615af0e518521c3d0e1c6b0bb5851ac12361e1b10248f08576a1e0d1bd9785695f621c0d1ffa89065411cdff51ac57972bb7ea31ffb67a8a7d462ed60b6b10246bd4627ba1c1ce7a8c50043ee21dfb0dfd87fec38d6096b0bb58506c3a360b6b5da8c75c416e21cd10b688bb4356a31fff0e9c85414130a1e294a2882574e0f214190b29856cc3b6617b319d6851cc3ce60b4b04d58214c38a61d530a1287e4c3d960af30e9585c2d94a21dff05d38775c2a1e1c1f042f875fc15fe13ff4d2882b7c159a13dd0e0e877ec37f61ffb0e35825ac2ed6141b0e8d82dac7842204915d882dc53ac215bf0a28879bc3d7217450a4185e8b34a31fff5428900fd64a1ca51ee28aa144553eb251f1288213584a255ccf128d407486ae55cce128f0144297a08bd054188bb3b8a3ac510a4785f7415edac5184f385f7412be14ff05338247dfec194518ff382b9d08a1a4518af782134e93984518fff8705c282e1ee70eb3b4143d0a32a9f0bb66a146bfaa37010b8c82964b186694ce828f2e443d6a16177fc88785b80a3306d0ba2b8243ff2317930f33b6e44292a4dd5042685634e11615a50a52820e44d6e13e70b2393bdc88be09c30e589857bb723ee9104f386ed42c8e8f10e5c8c585c3cce164748c88aa7cf3ee080168c887694d66a09e70f0b8c1b4159a5b2f27a6ba64427d228ef0bd499c2439021c830ea89508c385a2a6d0b2982314135617a2f4c8c56cc675a22ed04298231429063fdce8c8e7a4413cd91918ef3b2a44292aee914f488769599220acd0f0b67a4759221e16f748c5094641233ad0b55826ac2b5628ef0a0c8214c2ca609533384829cc39e608f30e398b3cc8f8a1e38e548f0a4413ce69550ac6821343c2e13e70bc99458b85231da504f38785ccf6e158d04269e08c27cdac918bc99d9db9923c0910a4c826143c528091041c9acd49dee1e17183696cbcc62a0a750df3aec44b5ae165309d99c1e4a84628ef0b0e99c23c12317192d6d85e8b8123533d4048dd9dc3c2dff118ddb82334296ddf1185d29ba044c01ef118dda8799c12ce8f11e18887694387208390a0b96fbc2b1a5bef5588aec43f62334572ddb6ec469dee371909f398c5505c1ab11ae5794cf4d66a09851836b8c45f9c21e16f188fc84473327494e188c505c3bce5caf2df78563525c21fc30bc6851346e32f9110df36d4461546146b0f35871ac12d615070ec38b7f3f223a9111300891d43b0e312110246a447d822cd617ab0872c5e422176773088812428d60a6b0f35855ac38d6166b04b5875ac28361e3b0fed8746c3b0e09db1e10bd783cc2337b515d8ab3847dfa0ac50a8a87da43aaa347d0e35b2846383a1c7d12617c8462ee209850f149c1e42832165319d688bb43c6609ab05818e40c2f45ec11944a87d743aba1c230a1187b2c139615cb0ee584f2c10a61c530b298254c3aa615b30e7987fcc28561eb30ab9857cc2f561e330a39826ac29e6155357f0826143c5290e1197987c935fc308010bb382c65abc21d290e4086f050fc237b515d88b30b0fc3) (ReplayFast.packedGroup 6 0xa6f0eb14c291c39ce438704f3698a62c9a6bb6e314c52554852da290a0bb28a3b4531fff1d968253c107a13fee514c7b9c3ace161749146c8a6155209690e20648a63fce1fff41149df34382d82298f0b82b9d5852dc298fffa70a616ceec29851c8705b58536dc50dda8799c16ce16472c0d8e75b285386f11f0c790a657625e6ed214c785c765a982936e27e0a6eaee2a08dc14c2a847ea1d82999168546330531401055185e4d6b9208290a14828a43eee140f0f0787c3c3f6e0a390f0c8216c28b61c5b052d871ac2cd6096b0eb585f6c130e1607058385a1c3bfa15fd6ee487af42ec615130f898528c3ff2158d05a682334159a15770bfb84fdc146e1e0537958935d7691ddc9855187bdc3b7a15e30e5182334285a13f6dae4c7b9d5391d5c985518795411761cbb055d871ac12d61d6b04c382c1c2d0e6924d4e4c505da391c9c98a0082d542eaa73253dd6747262c2e1f717564a07242a12a6c8c0e4cb82415ceaec90ff3bdb242ec20966d764c225c289e76770b1b7db27cd925d24db64db8244be217610a8b79b26159a0966d364c7dc412121d470e6382b34147217612e927ab262762d8c90e82878143fce1e670b238b82416cefcc92c0db932427cdfcc98a9782ebd999225f10a35871ac9b45ccc9bba28cfc438b6096b0b4d854ec63e1e4c9dc64a1b444be284c984739e9dc29cdb8c98a168579bb1939f4905538735c289e0a396864871347dae90c8e864d99dc2d7d90c9926ba0324169abb490bdf6032688ca25f15da4a89242f7d9f498f33af92415cec1490b238b8254e920b674ba4d749488ca25f0d3a4c2d35c7e224d70df3aed26100217710fff99854cdae7815290a850b42fa61fd304198214c38a616530519874cc2c961ecb0b5586f2c2816178b09da82ab4385a0a2d0bd186fc42862434d378687c94620e1d350a9a872048212160d0aa1879d42cea1bed0f948c3fc39325d08e0a4c5634389a1f8d7d246f926284a162519048b8742d561dab04298754c2fa61533258faa9242b1a1c4d0573be9262c8eba498df382d9c27ce0a3944406a9265c12fad0e524c57a59de20ae749249df34db8992498f0bb89263fcedc48d124d95dcddee153f0def826d5d781dc498f33b3fc583126dc57a248505d7711f4498a0087dc41546081d0a0e8700c140616030a3384edc3e4617055e50871343f1ac7890a438721c3dbe13bf0e3f856bc38d6166b0bee851ac12360b7b0f3db9e243ba215d10e20874242a2a16b10b4679e2627ea09e52e6e71e263a72098570c4a29837713a1890eb38aedc57ae09e704b3871343f1a1ee709f39d5dc2c8e1be77390ba9842bce14870e43871ac2cd6091b0b6d85f6c3bf609eb0f8d8566c3bb6a98928b189864f04614a50b528239c2b068b08d4c4c779de3121e6d7fc07c6262b4a16a5041c823f473d1e1898f14bba43431317dd173b7062612ce17055e50bac24284a162519049380c7dae6f2b19d68b8742d561eab04d5856ac3b5608530e298594c12a61d530ae985f4c14e668cd0af9823cc2b961c730a99829c438e2095d0b1c851442fa2b6d10a0bae225691209e762449b713691314010414828a43cee7b1d09fb712279e12ca09484486f9b71130aa30e018280c3c06645d0ab78228c114a14871ede820132113fad10a5285a9427ce14e7047393ddc138616293b9a876a4c8f5cf098dda9ee142bce1ee70b0b86f9c74ae1c1d044e99c242a520a1d0acc85784c119eb09e9508591c282edd08c584c7dc4383a546727bb88ebc14f21dd10e84854e47ae21eb122df774263ffe1c170b0b96fbc13ce17dd6104b28243ace08e709f38560c69e2ec813abb9458c290e1c870b52871ac2cd6147b0efd8566c3bb61e7b2cc2a38243fea1c754f048579c71769280cf04c50042dca55e1172984fd31c138a090ef3a1824159616530419829c428a285b0c304c5004526a082d0af388edc2dca55e10e2072826977a149ec504c239c27ce1be71d2b9d5dc717616e5105170826e312a3f10bee8239c3dce1d676604baf043bcdcc098df38e95c743230c10a438721c150e1c6b0b35825ac28d61ebb0a3d82dec100e098709dd82c1dc0127479359a8aa043ecde0099c5d9bbdc29aa29dd1b4087074113a09151c6089064ce11cff18ac6a9fc46ea609675e50b1fc5a2c2ebf0d3f8c74e5d7e1c7f19f6b9bcadb7e27bef05af76fc6169a08cd0e5f7afc612ce17055e508279c169ae3f11f6ba8fc437cde3f1846684f9b47e317710fff9c624962a66150a1699b5ca42a17d304198214c2ca60a330e9985acc2ee609f30b5585e2c2c7213b548f8858c4145a1c2d378686fc42f46144905a19705323e308010bb8828b437e2434d0a188c41ce4ce1c8104949d72cc8f5cef189d8aad443ace1e170b0b9b7142f26eaf0d378c5635b1e1c6f18f73a1bc6282e1e670b2396cbdc1a282e0f578f03c43d6af2f10a4abcf43e5e3a8f1497882b9dc9e192f18fb882a8c279a17cd04bf872bc11be4dd50426856342d7e09d10ac1bab443bea3c71146e859ebc9e398f10a0bba3c582e21cfd0f33b63c6e11609e6cc78c5635d1e34dd504f36a3c6384e14570fb78567c165e1d1f26ea85634109ae570e078c2b9c282ed97104ae85f7413ba1ee70e0e877ec27f61bfb0e35859ac12d6141b0a4387e6c3fb61d1b0ff38799ddae216471e108239c13cecf514938854942c0af2710a7386f9c13861cb10f918febc37720970f6b8c56343e9a09e70df38aa7c98eaf270eab8c27442b061578f2b8c2e34293e8331054f87a942b4a435eecb8fb9c43dceb1710ff38239c3cce164720ca6c5c79ce2c1710e57bab453fa208dee0b8c279d24e2084d0f338591ce4a613e6f738c5634159ace71c8b08279b1ce315a525cf8f0836ce31c1d3ca6877ec79220afcd338c2a8c28d61e6b0e35825ac2a0e1d873ea77a9c6174a76c91e10729c66602431967a87c9c6171a2a9f31eb749c613a24d9ec938d3a7c899a16530f198502c169608cb0565826ac3ffed07144388705c2f26095f0a7f8299c3b5e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb710eb887b4429621c40eaacec5642c8e89590b278531c2d1e1c4f0ac785e3c2c9a163760f485684e11589598feea32a45cedb1598b23b79645ced915984c38761c38d6096b0a4386fec78e2ea60ef2cc285c13ce0b8d6b2ca3ba439ce081705239c22bacb31ca50f528c23c78e2598b35c5872fbf4b308010bb8877642b4a14a50b52870e414720839442c82204290216910f4885644128e1d97046b82b5c27ae1bd70e2b8755c3e2e149705c685935a7321757048b9117d0a62169704c2854143c5214b9259697a3439e58859850ba4e642fce09e705c6859343fce1ce70f33b6664148e2e0969cc8205d9732a8990b73a8da43e8e1df70dfbba98488be14874298871ac2cee16db0bed8541412728498e5ccc2ddc2ede1d37677885d3ba7330ae7477464e6612ba09dd0f338279c171a164d0ff385f9db332e5994accb56654b328ee90be3b8663ab331bc770cc65666398ee198f2ccc7385c331a599840bb86643e8e1427652485b1bb3330aa30ab187e9c161e0a1f0e2f85bfc3c9e15cf4774b2923c33317711e38877ec27f617fb0e35859ac3ad61ceb0a0d8266c2bb614870fed8276d25321df109e385a9c164e14c70aa387c9c158e1ec7684c9b17cecbe09c73c398c1b42b8d92998573b426551321ce7564c85e3c113e1df70f5fb3bc4399dac999be89519daae209391704977ccea5a84990b73b3bc4a67984998dfb871dc2cee08773f858c1b412eda899859b87adc386e16370a9baee23a13315a1477485e3c57621636e04cfcfa53c3215a117048585c2cce0ae7618c85734294e0aa70e6b87fdc27de1e9f0f3f85dfc11be16bf0a2787f75e2d2f319473485adc399a2d9cf98cc294d61d2165325eb826ad80d217bee18cc9cb4142e4889326fb4464148e0b67728c84ec5aa32702b0b9397d3baa33abe905ab654661356c068f28cc739c27ce09e7040b90b6c2ace096747348294d61d216533afb826ad80d21be6e88cc200410ca14650fe3875bc3b3e14ed0b76b2ea42a3d9e1984f3820042ee2d7e90b4887a441322159104f8857c4128e1d97046b82b5c27ae1bd70a788755c3e2e1fdd051c8aa7cebd60917043885f4c3fa6083304298714c2ca616ab0ea582b2c6412176d5bf485d5c2a9a34a11d6aba984577251633e298521c390e0a870b43871ac2cd6096b0eb585b6c16f609870a238776c108e153b052d8255c8ab64d933163854b42d2e14e30b718741494e9b7e985568255bafd30a17052387f9c553ea6292fdb82b9c16ce1fdd0b0b8799d97d1abe98e66b12a397d316472fa78259be7d308170e73a57a42b9a14a7046b87fdc3d3e177f046fbb7a5dad2153ef6f4e24a5e2d21f9305298214c2ca649cf0a9f657a62ace64df70f484f1c3b2e176f0df78587c29dec9e976b487bbb93d389290fc98294c10a6165324e787bbbc3d31e6740f48279b83d3cf693b51607a62ee2fae90eec8569438728ee9737487bc4f5e98ee98ad0871842c2e13e70b23b7da3cdd316e7050b8291c2fcee368fd74f53a529d215a10e308591c2c2e16e7050b8599c148e89290fc98294c10a616530a65878cc1356488919049d354b5ae13e704b396cd554d2cf68ea74fa3a529d31667627485e9cf5e9c4e9852385b9d3ad1f8e9a80e99354164a45152f677a3a62dce0a170b338291d1252b0e98fc98294c10a616530a65878cc1356488922fe6fda62b6a1eeeefb4c259c399a21ad1be88f1c39ed32bb11e3863da62c2ead690fee8739c142e166705238205d16d187698fe082ad42a1a1e9d112766da610a616530a65878ccc3698b6985b3b4da4109a09e6e9b4d222586d209e6f1b4c559d46d3ca49299e70da62dce15674eb4a24a4553ef128ceb4c779ddad315b534aa6b5a752d20a3904f38213439ce1667050b8291c2fce0817154fae5a3f2d315052c666e5a7e25215670b73b24a4df6da969db54856343fcea168f8b4c56d42a7db16984c2874142aa27adb0f92685a7dcd209e6e0b4c4ef42c258169842d8716c38d6096b0efd8b623dcd32a9f05738799decd18e69b98382003ecd3164765348291c102e48890b738599c2ace0a1705b3ba9a503528928f534c739cb5e9aa69bcda8259b94d3f9a9263b85f9d60d21ded0bfe87ff413461da30bd384f5c15da1ea30a3f87cfc2ee21fff055684f94b4ea1e4b04a58714c2ca6163304458562c1256142d0faa828b46c2208b50df885c4410f9b069d1d48205c39ce0a470a16a01a380d332092d6b601a62ee21be70b738779c27ca0aad31d3a62a4299608530f8587a2c2c9616ab0faa8d844116a0a2d0e1686fc42f4617890409854339753171f0fff9a4bc392a0add0be59c4bc3f95a3a9840085dc413221d9104f882b5c2eae8da904ab6b6a62972309d057c636a627ca0aad0b068592c3c9608530e298532c3d567d92fcd4d2224142efea905238599de3520966e4d4c7e2cb39e084af8d4c2184174216e704008559c3902081740d4c739de251fea984b3820042ee2f6a90f488264413e20ad771547daa6148e7bd6db54d2224c9be0a17565484ec4389a1667040b8291c39cef1290400a4aa413ce086105d085b9c2ace1c80c954dfadc13cde2a9843885f4c106608530b2985aac159632092ec98255b595316677a54a54a319536e8b40547d2a771521e670ff38591c15ce6e8b04b3712a63ee216090f04b7ca371531fe70573b02a331536f572e2a82a4c3d5615ab0e298254c13161e4b0f158722d8651c0a9ef94b9ca3015370af16a8aeca43a31df298a8b8e3e4e15e141b0f0d8b54438d6176b0efd87a1cf0a5e72984b39c2bc5aa21d190b23aeca6280268af3c298521c3d0e1c6b0bb5851ac12361e1b1e1082dc570521d70e194c5dc43ffe13e50556850b43eaa29891b08822d42f1217110a8687a7410f99529ef1485685a2520a470b738739c13ce08177494664a627ca3610f494fc4a42acec92985b3a24a6c03a0800f894c294cf1aa6b56e894c21343b1a512b0a778295c2c4e08df391585d7bbc53d6290426853bc14ae08df0a6f823bc144e) (ReplayFast.packedGroup 6 0xb66f042c2b351ce2ff051024bcee3fe0b146b05b58984438d6176b53388521c3ff62840fb82c2b9d50f2164763828799da60a9b04e382c77643872533d050b85b9d94919b05d6488259bd60b13b11513a081415ce0a174982b4c16285a5caec982c205c2c8e1e670b73b34142e0a2e0905b3ae324812a25f173bc73416e31224d71f6b86f9ccc2a5215336b85f4c3fa6083304298714c2ca60a330e9985acc3d9616ab05d585b4c2f16ae05170482d9c8c3a15e7204a969dc4be2176776fcbab235c0b08010bb887ffc285a13b545fc870b4145a15350e9a85e8c37e214c5236d8550caa9e17110e8882d0c37da16750e40859a42e525d09323d85f83040b1be7050b8205c3cce0ae75402828e5680a164771f8a8363680b1eb52e578591c27ce7dff1e7982334b036652b1cce8539c9af2ca60d402dd19c16cea0050b739bcadfff21eb54940972bb400b1dd90e1c85b9d8bb1fff98b73a3fe42e4e08cd368a85b1c2fb2c188c7fcf8fc4a2c613e6dbfcc568588f21eb5663c84ec415ce16470f33aafe5c7e213e7779c8e2eb57f3497779fc86f9b17f389790bb87cfe63bce09b50556ac7e43bb21fc576fc85b9c16ce4b455ebc854d50bf1edf9bba28e2ed9ef25a770bb384f643ece645319eb877ec79227af6c2fcc5dc428a60a530e298594c16661e33051686fc4286224ccd8fcc5dc4717608170b738285dddf222f55ebc8514c14a615356cbc7bbe628021771170482d9c812a5a770bb3b9de59ef22d510e8ca93e5b9f208f10a18b8be410a617d37bbc851c4378215510e2082aa411cde2f985198cc7520f20b450fb3879a429cddcf9fa7cac5e43ece2989322987f8cc8cdf4f98bb88c8243b561d530a9998d3349f308010be0a83e58ef214250b128c8245c3a16ab0ed58720410a61d530f2085f4c2a66adb8d07cc2004280214310b88bdde43ece085304b487e4cd649cf79842d8a3748b4df77984008534c2fa6d8b9053079de63c0a1d05426471de61002fd790519878cc10a616530a6985f4c39e61ff30479829841282298958b487f8c11ce64672cf27f5e6c69a1770debcc5dc445ea17050fc98514c14a608530e298594c2fa61e4b0f19828b437e214310a38825d42c19d9798e298594c16661e3304d5a25e6145a3f9f37866c5e6100217710e16828b52cf21bf114c4858cc118a1fbd0e29980b43d66157305a18550c2eb208210534659e6100214310fa285924166617330f99822cc38a6165304a98754c11161eab04d982dcc3b16086b0faa85e8cd29e1fbd0a10870542eb2161305a1829a398f30ae704b382b34ba4a1e670b238e2ec2b4ab3b8e23cc5b9c142eb878fc3cc28e51951b879dbdcb41e415ce142d543ce3ce590f31e670b2384f9df9c20966e83cc50b580f190798bb886fc43e8a682ce03cc2b9c102e2a27346d88bd45c121e670b2384f9c16ce08cd42406dee6b95e0ae7705cb8ee42b4a2e090b2386f9c3cce08170af387635e25222f504b3bcee6159ab3b9a51295394dd02bf38f1dcc205ded9213b10e26bc4a4968a77450b238799d1b71adb98bb885495f5718db9840b91e9de25215e7040085dc4b4ee17670df38259c3bce0aad31d3a62e4b5ae176d0b298532c399616cb047985bcc129608530e298754c3da61fb30f8587a2c2c5616730e0587d5575721e2509eca92e501721c810f20beae6145aa000dd5cc20052572b2b90e5a822d4277a17bd0a10ad2e3657317710b8898d33257308010b8cbb2e42f82a4b90e40870942c820941054c7b2e6396a08b5405c84ef4382ab4b98afe91bb4d82ab1690473692e6100217c10f88872042862d8b98f20851c3317308010549850942a4a32090f558714c16667d2b14c4782e62bce13e70466be0a3017308010a10a1da37e737225179b8f10415f9ef39babb8bf235e730897051cbdce31e730acd7f887dce6112e15170566b12a32e731ff505a682b9d59b215e9551c877642b4a1c39041c995dd0a721eb56e9c8568439ce166705238559c2dce0a17040b85f9d8bb1dd3985aa8e2ec122a36190efd84fec38d6166b0a438241c29461cc30b3ead9c30a7316470f33bec4439ce15670b738285c148e16670bb38205c2fce0967712488bd43f260a530ef38214c2ca614cb0f19826acb8aae7210af38559c2dce0a170fb385d9c102e09677124856849bfe3e19751cce3343bcdaa398ab3bc8e3947317cb334387f2be47316e745ac8591c2cce0a170bf3b70e43cce7b2f04b36f0e671f21516ee1cc4ec42e0a1e670e738205c2bce0a471c5dbe0e42b424dff2e92a50a496ee47e2fc1cc875c14ea34a17530a456458223ad538318521c390e0a8715dc9722c3bce1c6b0b35825ac3cb614db0b6d85f6c16f6144704f58776c108e153b44ecaa764284a162519048ceb42d561eab04d5856ac10a61c530b298254c2fa61cf30ab9823cc2b961c7362ec852641632a5d904739572c3c7214e71679bf98437da1f670bde87ea42ab1a5d98ac1a17638bb3ca490bb361766108ab2d90416879b58282aad90e386a767ff02149950e06276628020aa30fe286f64ec121f672469872943d4afad90473acb642b061c41736c87e8c5f5aac810b7e8d7b43b3223aef36cc2a8d828217631b2eafe03f5b31d397f308539d7ab2162d6f206ab66398678d30be8a4b642f49b2d98ee885aa49eed92d98a0087dc4388215150f4685524383a1d0922df82a245e79acd98ab3bd3641472e4d8fa6cc7c5c2c9e098f0427bc363c9b38b596c6c85b9c2cce88d8fc6cc255c98361470ec6cc219c2fae143f4440850b43b7d88d98bf3b4363e1b3168f0e27b8363a1b308170e73b8366148e9f58d06cc799d2e91c0d98e258292c10a61c530e6598edb3eb38f590f338591c285aba48c7acead643bb21c39051c995dc391e08970ec78731d8c521bb50ad0a6d666c323001377b6ad6716b215e6e5accfb5dd7818b598dda9b253e6b31bb50b7294bdba6b38f69604c85635f4b216670f33b7563fab33aa305516f5663c5ac160eeacc2b9c2c2e1fe76aac6b5662802)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa3658b818740c37da17a32ff685ef4118a46daf6b2c261c4b723f60e6b2c594c2b967c6cfab2c20042d92092514f0828cc3c66153304298594c3aa60a0b0a858552c3e560a530ae5876acf8da09230a91904bc803a1bed0a21856742f461c950e818550415c9ae658b818740c299608532ff66d996d1fe73b6eb32c51ac727a1c6b0a5887cc4283638e105b86e9963e56712f0a55669961106428937ab6a996292a141718a1b5695934a24753d979d8247176fc64e132c73bc136a16eefe32c739c2fcec7a50f0b8779c2bce1567050b85b9c11ce0b670fb38205c148e16670bb387a4c160a09850f148d1d42d92082514f0828cc2c661e330a998214c38a616530ea9856cc2f5615cb0ed5858b4512a17a37d8086fa4c6da1fbd0b0982ea410465422e3d2cecf50f4b140115d89d0fd538a2cc30a0d82a042a2a14b10e35a8e94114a1c1d0e3e8c07b474b3b3d0eaa8707438faa9c512618286c38d6096b1c118b07c2e5a0ad12d2d75696174a3c2115d88ded4e87e091b14dc8b30c38d615150a58b28443aa9c9a5d8d2a14953949f1a58f49be893634b1401055182a042a2a14b15492b3a154d4a09a50452859152e4a262154e285d8c283617ad0e3587074288e3c88d352fe6144c42a9c5123aab0942f4aace10a0d8706c38d6166b0e0e8796c14760b7b04038566c2eb6089935d6b1c9414ba1e8cce52e8495194a782b6b92ba293194b0aa30452859152e4a262154e285d8c3e62141b0bd6871ac3bd6149b243b7a2963ee22bb1479285fc43e62ff2504f287b442ae2161b0eb582aec5c41ff258a008710428d61e6b0e35825ac57fe37ecc792c500446faeb250e2075c9759c2ac24cb92c7dc4148a2db90e8471c9615461c1d04d48245410b209bd52927ac963ee20aa304f2b149438d6091b0bcd8796c100e09870e8482ba4113226010ff087074122a2a050eaa88c042976166b0bad9e57c776aa52584be8a40b8a4b08bb171061496db8aba250a8a852c4282e16175492e84959d0a3b3d0eaab0494383a09c504488cf0b424bce85198070497fc4a1c6b59127f8963ee2091b0a6d82dec13f61dfb04038261c3a121c1d13008291438fa14e9691294cfc7485fa25fb428785b744b16170a0b87ffd644a1c6b0efd8705c66023efcd912c506d5389d22585518261c4c02176304de8f9042df9fc258f6884fd3784b3301387f8c23c3d4ace84d612cecf59d0a3301130c7d097ed0a0a66da12dd13d12529d68ca12ffd85de22d1c4d212c798458e2c1c4c212c4ecc2b96289530e2760963a9a2620cc12c7b2c279608530ea98554c45ea68ccd812c5dc416ea08897d80854b4136a176cc012c572dcd89ffc58b55826ac10a616530f958572d4d89cfc58b81879d5cf8a165304a5940ad9589e7c58bb8878cc3f565ad70df8853142c261bbd049a86fb4141a6d4f04e57cf16136a4a1d149a8d604c3b5e3c58f8182c0d878b16430e2195263fb8b1fff44e282b7bbb8b33af46e267717eb8ae6850fffacb143b4d8dc5eae28279beb8b17470e8bb9a13ab8b0a4752e2657163e56238f0a55697162ccee684e2e2dfffcb43985c5849187cac10a6164b0b558e63c3c19a9c58ea68b6e52d0989c5fb428277be38b1e4305219bffba38ba1c51024970742ecda1c5d76286f9b838b14cd707060716565e4a1d14c78248c29962ae13fff6bb162e9a722527b263b1629960acb04298594c3d96e6c58a55a9b16512a0922e362c5aac135608530b2987cac2b96cac5144a96eb3958b15cb37c796873e58b09b50a936cb17ed0a1c66e962d23fc124592c58a0090254d12acf7912f885d5416aa15190f729f493d98b14d30e698214c2ca656dafa62c7f0d668ae7455262a4d13c98b22f5258f69317618af0c50eb3aa313f18b0aa305838761c2bfa79650efe6a31688ca16470f3397253e18b8b450a006c3163acef685056485b24124a1d256d228279c2cce0a470e7385dc42ace17e7040b8285c2dced745c72286fc32e8b892934aa79d163acee3455ea2b6d150c8a1e67692276d1614ea884575228799c2c8e5162c5a2c29942ccad5c8d9a2c7ad5468a93458eb3b8d164432f684d1a2c4ec5148acd450a4ab75137a8b1d67637877516b95e1d670f73850b590f1cd458eb3bda14124a1d256d2289adc13ce0a47050b85b9c37ce16670bb8b251439ce1dcd14f072516146616330f198214c38a616530ad98542c13160a530ae58559d12529c453c96858f43c7a9928c722c28cc3c6608530b29856cc2a160a530ae5a71130c8b92d105c682134397dda458f338591d9489ea45854f82e343a3dca458f73a4213148b88450f338759da48bf6850e6487b24124a1d2504b387d342c8edc458f73ab113388b8929154f954d3588bde850e738559c148e16670bf385b9c13ce13e714f0821343c6616530529b211416ce1fdd7c3c72117125260acc422c55343acef6850e6482b242d921ec90492874943cce164767c28259c3dce5b0b05b373e162bd209677ac2852542dce0a470b33b561414661e3304298594c2b660a530ae5b0e1488be1567040b8285d0b0aa5850473b26142ecdc3858a008299412ca08f70bcf8297d0b0aa5850597b1a14119df5858f73b7a1413cdd5858bb885f9c39ce1bf0d2c2c294d125244ccc2c2e24a4c045f9858f1d854ec38d6096b048d8286d2d09c9858422a14c3130b143958c27c6163fb26452d8c2c86242a31d1858e82b07046412b320d0c2e39a54c51c185855684f942a19fe858a358246d3ac1de85f068abd443ff69f516742c77ec4b723a60fb42c5e4c3dcefc84eb42c55943f69968593be87dc3cd0b68db4494be3a38d0b158304228274427ea167b0f3d875ec38d6166b0bb585b6c12761c870ded9decbc50bed694494b0a163f2659cf05297f216282edc84de42e98a439bddc85e9ac852542fba1fe7464273216a7ca1470c642c585d2e721667052385f9c39ce1567424271216376ae084c242edfe5d60a08177b82b221415ce16475842722162a2e08970bb0abce3610b09670566a4217f0f2) (ReplayFast.packedGroup 6 0xdab584f2bf093356b0ae7615a7aad613a20b70d55ac50043bf61ffb0e3585dac10b60b6b0a8cac8a43a31c2b589d88505df96bb4d5049287c14160a0905589a852543b6a0a4d5b2a8e03cd1b615a16e149f1b4db8a0b674b9a850b42c2e90b505d287a9437ce08e709f387535f6c990b58a738239c27cec0b584e8a7cd4db5afc350ea6b9f533e6b1f710551877ec37f6e0d50e35825ac3b06212ecb9ac7fd5d2aa5ad715c78594c1096094b6a9a822fc38da1f2f0a73bf0d4db5a1dfb0dfd87fec38d6096b0bb58506c11f61d1b05b58f0859ea216cd053a827443f6ac5350f38754d627caa5356b42872534a6bd0012d3a714d6100214010be8822c438820a410e4085084392a090d0eb2949e3626b9bd50ffaaf854db8adc2905b38585c3ee20aa30e36aff542e5e086f7e1a9b6b43bf61bfb0ffd871ac12d6176b0a0d878ec11f61d1b0ec382dac78429d61130085b3413a21e71706a85cc43b061d090bb185114509dfc358a0087dc438da2c2f15168d8b410b6145b0e2d8296c38d6166b04b5875ac28d6091b0b6d8261c3bb6153b057d9fdfc78429d610b66827443ce217310458874243882144505549a7fb7fab083d0473850b427ceafd58a66b90a39fab14010a8c87465b0521d6905548a003cfabcf516c148216c14b61c6b0eb58586dfd099bd58fffaf8553baa1dff043f82b7c149e1eaf0f37872c42e9a317d6e728e4f4d1fef89539db677578baa1c7f0f6f8793c2ade1cb1041e85d341472317d1c9e9b1b38babdc2905b38279c107a1be70ba68c5f5b9ca151979b28f0843a36096b0f359c05526c9a1d58fff82b7c2ec20a4eff6ac56342f1a144d0fffbd35575aa1dff0e3f87b7c3c9e156f0ad784efc62fa0a39041e88df467e1bad5b180b70a5f9aab2d50fc78c5f5b9ca3b3d61726cb56107a68af616a8ecf462fac2e4e16ac52bcbcde3004fe6ac7ffc10fe15bf052787abc62fadce511bead993e9abde1531806d3579caa2a2963aa876d437cee955446a8a78571ab0a330f198214c2ca61f2b0ae5ac35311ab380f1597ac356f8dad0d584919fffc2a45e0d58a0087dc43bf61bfb0ffd871ac12d6176b0a0d8576c3a360b6b0f3885cc411621d090e2082aa4475dc7558df3850b48c3ae95552aab4d54565e5ad70b298212c12961fcb56aa74d5653c20a330b19878cc10a61c530b2985f2c3e561e4b0425ab5563f6ad0010fff8248d7e0216dd054e8eac41419a555e0aa8a785c2a985558a668ded48456598528079dd13d2ab16ab0ed58214c3aa614cb0a998a784531d91558e1685e8bc2ab68b5144aa071382ab1e330a998594c3aa615cb2d0ea00943b567ffee72ac7fd5a22a1617452a6d9563b6ad394eb2ac72c43ae196558519878cc2a6608530b298754c3e5615cb0ed59f1b42a46f1c50491629571b2a1db569ca8568590aa1cc90e928a78414661e330a99a391410a616530ea987cac2b961dab3e368548c1246636d78e2b70a4285a6dc505b384f9c3a9a422b18bebcd9390ab1fff7342850b4701e2b2f3e36a70a43ffe1c1705b384f9c3a9a422b18be9b6b4bcde2d5104738c8b4b95a14e6ebcac50043ee22c2f1b16879c439a216d115168216c38d6146b048d871043a121d690b6294b23a72bc39514f097b3c701e7c6ce1cac28cc3c6608530b298542c14a615cb1c479f1b493b58d95dc4a877642b4a14a568ca856843ffe09e70bb082d9c382e533d2cf68594c3c660acb04d58a784717674d4e8cafe25416ce38bb774a686563ffecc951d9eb739413ce1c171fe784f9bdd2b14010fff850b5592a29e10f19854cc2ca61d530ae596875004a1dab78e2b3254767adce504f38705c27ce14e7198088df5538a59bf0e588506c3aaa1c6b04f285f6c388245bf0e0e6b257192acc958ba698d3b192b1fff6e728279c382e0b6709f38cc041072ea39359a7e2563ffeec28dc4ac279c2e9ad7150bb08c5f4767adce5347f87ffc382e1de71c5da3c54526ac9a90a658214c1466164b0a1684f9c95de743ec78ac7325584aece510eb75c563ffead151024851ac3cd61c6b04b58506c3c761d1b0ec38f08416ce1c1713008779c7176142d09f3a605411ce9d1514f0af4563c6644ad273b67457e78a8ec5149a6b457b9ca1fff0e0b8cc04285a13e75532891d5ab4a09d16c12aa7148afe1c1b050d82114388a166b04b58581c160eeb64e88ac5634149a144d797285685f3caae155f0ac279dbc2b176105b3678563dbe17610f276b8562bd2901536e28585c6e3209e70f308812458e2146b0535879ac2ad60b6b0e35859ac12d61d6b0bb58506c3c7615070fed8746c3b0e09db0ffd8f0844c0298150473a90542932f5e14a128539c53c21e330b298294d0849a4158bb3967b42ca61e330a058a7859029981584e889d8c114a457ee40ac239dde22f96915408551535c990158bec86f6415461fff1b8c8279c382e16170fb385d9c3ac21e6110248b1c5484a146b0535879ac16d617950e35859ac12d6176b04cd82d6c3c760a070a8384fac39b6177b0e8d8761c3ff63c211300b17951bca08a50b2285d8c14fa3d630b7e63796154617a50ae285d8d6a2209bd04d4908038bcb09d1042292afbf3cb1dd90ad2852942d4a6dc5051c870e4107209e70b0b875844092146b0535879ac2ad61c6b0b35825ac3ad61eeb0b8d87f6c3a3609db0f0882d9c6e3217672cf68594c3c6629e14d72827446b6d9ae5849c93bdc91661cb10de182013e5cb1fff18be8ecf589cadce50e0bb0b9759ca0a390f27a23942b1ddce58dfd88ec59d09ece5d2728f60b59cb371905b38279c2c2e2bb1041e8f60ce87ea4e58f6891dbb89cb15e90b0b825b5e1ca15a5674287ffc382e09e74472ccc044a71f0e5cbb2b3a15daca13e70fff88df471761c1713008279c6602aa650ef3827448afe08453b04a1e9472aa1f66cbb2c72943ffe1c1709f3aed9413cdfb6584e89ff7b76cbbc256ad276d97bb8a8b650aef7ad96383a0aa31c3685d8b16cb15b571427cd96db5ae3650a8ca4d96645a092ef1b2f5994bdc9)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d031f7060736585efc351516872c410b61c6b048d8f085af2a1bc30e0e6db362e06d3b4eb66f8ec43e4996cdf186872c4b31a16d10e68871043a121d690b62b67442c3209b9184762b362b7afa2541668279ba59b5ad70b29852ac1246e3c50a9160b36142e1567746682574db5a1dfb0dfd87fec38d6096b0bb58216c16b6155b05b58aadd5e9a08e705828779d74ca80ccf466dd1dc11ce0b05486685684556e4b2f2e0e643363bceba6522e79f1b5019b9a650a918248c27cee3c5487a86f9b5e9b14a929c3821142c3208990fac8c23b2e9bc2850a5f79d362b1aa74db180bda155aeafdc4fda6c724c2f26260104c38761c38d6096b042d879ac37f62ab736d697b95130af1850a8c874643b52162919168da7460baf54d0ac6904abea9b156704f387d9c2ece08e70f0b8539c160a098533a76e5362e9ae94d561266536e87ee94d902490c65be224094c4a6c20f42ec23b3d2115a7ad462faece4d0a6e0534110ad174c0a6fde343ace1fff6326ac934290a13c70ecb82ddc2ede1bef0e0f8587de49af685048f719363ffe1ce104a387d1c378e14270e5382e9c10cef4257926c7f0d0369b24db6e2be8943f861f05058282414149a144d5b46a0135309a8c4d0ae68267d60998c4de226ac134294e08d70ffb84fbc2efef774e226c209c3f2e08f705b78297deee9984d8b488791c162e0b970a6b85f5deee9b04dff6a87a9c2dae0a0f0bf7859fdeb19804d955e89af463a66b7f0a9b876ddeee9af8de5388cc04e1fe94f4fbc6c20042ee21fff55c682204290209f10af88745c2bae13d75286bda14106dab8da444ae634136ac58d0fe18749c2bee1eef0a9fbf633871b1c4105549bc93fb1bc26504fbbb6356b1a08b6f6c6c7fb43d4e09d705cfbd6363dfedbb4dac6c555d5eea1f1f0b8fbcb15f969c58db6e28759ded0a14bedcc6f4a35a2ea1f0505828559c3ffe1ce70a16ada354a1a13fd043385f5c2e1e161f052f85dfc3dfe15ff0b2785b7c3b7e1db77946826bb6d1b1fff0fd28509c10ae14f70bb787a7c173e1f9f0e2f8547c166e098f0e978227de51b0a390bb0b9433a51b14954586af2343e0a948d0ebb875bd7219bc8d8fffa3235721a14f70fcfbda143cbd8c8d8fff84f24121ef6850447652363ffe1fc30582824144b9e15a10a16b7c35721a13c90fa382c5c16ee08f70ffb8283c121e0b0f0e1b85edc3bee16775d86825dbbe1b1fff0fd28509c10ae14f70bb787a7c173e1f9f0e2f82cdc113e098f0bd7874bd761b0a39617ab02d43a9ad2710f52bed93161b1ded09f6ae433661b152304918740cea9de30d8e36bf0d4db5a1dfb0dfd87fec38d6096b0bb58506c11f61d1b05b585b3478429d60ca86f0bd5ca1b083d57ea69436148e16677bba61436293a0a9d0a5a6e436292a0a475206af035f81a1f050a6e8739c1002820d0dfe8200c2b4613d7047682bb478fe142d37c487cac11561cab05558214c38a609530ea987e4c3ba61cb3057982c2c3866892910ef85654132a1e2d05b2872042ea209212cba87fa4144a17d924ca6083691128dc4fe06ed035d819bc0d8bbb8203c2e1ef5c4f606c7ffc2bfe15d70a0f855fd3b89b40de7baa3dd5ed0a1e1f6ee2690363ffefdf54c0685ddc283ef6850f0f6603628021fff73fa820a428521d170fbb8203c281e1e0f0a8785c3c3e1e148f0fdba21c4d1b61fdd051cbd314285a13f70e66828dd1cd24936f3fadb7154febcf757b42a3dd4106ebb7574aaa5464531e16530a658212c12960853051987a2c2ee214bf055684f957ee9fdf5840085dc43ffe1fc35c7a85a443d2209910ac88764413e215f104a38745c3b2e1f97046b85b5c2bae13d70deb87c5c285a0a390eabaebd42eaeb4f50ea69b16c845615a136d6a43d462fa21ff322985464bcde14970b148c8b4152e1da90b4b82614132e1d450582ab6a375eb1ff515c7a5714409e7c6d5a7abb3d4160a09050b4b8265d85ea15a137ad70bd7816afc3505d2872943d4a308f36d67b3d70b8a1523527aa33d6fffe3a6d0bb66d3d6122e08857c6c653d6394a1ea51847693d62c86080d0df6875943929b8f5850bbc3d3b1eb90f518be854643a325e6f78c29f1dbe1eb17e70e73bddd3a1eb7c6d2097643d63a9af5753c15683d6b83a8985042d8c37502d1bf758a1687ed4141a627b0b066bdd6136a1f3ee7bafda1411fd8f75fb4286ffbeeeb1e93773a6ddd752ea533d0b238259d54d2a5857ac261dd6284217c1045a6edd63cce1fff58bab75d43eee140f0f078543c3e1e17f70a47a21c43f6e0a370fee828e43e9af4c4eebac7ffc382e1fe75aba6b5d6109a412b0ddfbd5d684566dacdabaf70a415ce14170f0b85e4d72ea1e4f54ba87e3b72eb1fdd0b0bbd31592eaa975c422b491392eb1cb70e66850b4397db1758f64b45d63acefa2536e2785d6c8a6085b0e2d871ac12d6146b05839fdfc5501ee758fe1a06d4db8a1d677b3ac799d94ea0a390b2382d9c3e0a1ee7057387f9d856a221904b3a4ed51b6a1de6e53afc9d4110ab274f93af89d564eb09670b238505da369e27589d887b25336a1fe70a168591c15ce1417463aa4ed4717649fec63ac2d9d5f6a1de704da8a4d5d98a380f15978532c39961ee70b0b8279c10a61c53051985dcc2d560bab0579a2ed411ce142d09f3a42052e0226010ad08761c62427f7ed7dac20f413cdcfb58a00851ac100e1c410bb4879732f6b08bb0b5d871ac2ed6146b0efd8596d6cc9dbb58442b0ad4136debb58bb18980465c215fcc5daf66d5a309f3b58b4682d2428d9d3b58e8197fb3276b6dff117a87e4c14a6155304298594c3aa61f2b04d584f2c512a456cc6dac26d4285a61fedadac78cc2a6616530ea9a0094b43acac50ed58b4bb736b1ffb1980766d70a021770ccdac76d5e36ab654d4daf595453da6dad1b167c6d63d9268db4734746d63ace1ee70f3382b9c3fcefcb4c0dac759c3dce2c190ff3bead33d6bf6b505d29dd14a18a28dd1ec47dad6415a2619045d82aec38d61d6b0a358586d5ab1fab58f338591d3569) (ReplayFast.packedGroup 6 0xc89d22e788bd4512a595b28f6991e37d3bf89d404e8257415460b670ef3b22748b9ee49d4ba28548c124609e74a4eb5274e1fe33010df384f9c3bf61bfb04a6871ac12d615070fc38761ce87e096749da88bd4b2b608e72c8f9a5b437b276090bb187d9c2b7a0a7d04fe752775cca6f56ca4ec2ab519e9e49d8f9599a1c2955c49d85238759df13b1ee70b238799c15cea89cf44ef1db43d1da89d8ff3bfc73913b1f9305298554c10a616530ea98532c3e56ce1ce04ec2b2cc369809d8af4a75b3fe3b971d0bf385b9dae3a15670b3382d9c13cee4ad44949ebd3ae3b15e94b0e65c76292ab61d0b7385f9c2cced51d4f0ea4c7412ce13e723d39ad5c2ace0b6725a2ad6d46ead931d8af386ed44286ae1d05b38559c37ce13e74a8cb0554cdaec6c5345a8594d8b8a8ec4ea8ee7875523a14cd1bda8aec4b95e0b556f8896d144ca1991d8dda8850c82eda91d85b38559c12ce5caf0af38850c74121be721e5a546582aa1653052992d14963d9e1d8e6a8559d4a19ae1d8ba6a6d639c3b09ab09e58a255cb99b61d8af485f9d2c3b16675cb6798763c161e8b0b15a14342c2ad08104d6822d3343b1ce70523b1db3543b15a10fffaf07427fa15a30ed185e9c10ce17d70f7f857fc1472c76cde0ec7ffd07da0a1945f6a60743b8e1bc705cb85fbc283e0a1f041e9b6b411de1ffb531485dacd8561536cc0ec7ffc2dce9fed0eff8769c174e1dd70487855fc39fe0aff5ff6897c4600268fedff6c7ffd69da0adecff6c20f56fda1ce10fa38729c134e84ecdbf6c291d0fda0b170a6b87b5c13ae98ecc3f6e6fb4161e0b7f0b7fa23b337db488963b6870f4141ed76cc5f6c5634149a1e4d0a26b33b46ffa307d041e8f40b07db1fff4376adbb51bda0b970a0f8287c1472e9ecc6f6e97b4162e08570a6b87b5d4a1a1e56d2f6c5b9db852e9ed0b7f82c3c16fea50d0e1f7a7b639ce08010bb885b9d43da170109f885a9d4a1a1e26d0f6fbbb53dda1c3d0507859fd4a1a1fdecf76c5f9d8ed9eeed8fff8243c2afe1cff5286820fb6ddb1f470de38509c394e09a76376e9434124d86ed8e6a82b9d19da0a4d0f268513599da0a397676b8bb585da67f70bb08589bc5db77f70bb08295b85db0aa34e76854f439be7d4104db673b63fceacecf676e7854276dacedf63698c0399dba1d523bf633b6148ed4ed36e26d3b79ada173eea76c28e561da1ce724448591d71d984ed8b13b35b43a4db8ed8b0b8799d8ed998edc476b1db414aecd6d0aab623b63dbecd6d045f6c3b6387a15a704eb8283c2fde0b9f0b3fa3db428d61c6b0a838a0bc376aa76d0e6f63db64be22ab75e42826dbaedb083d0e6f829354edbcd6d059f71db615ce9d6cc3b6c2c14120a152f67ea82ebb36db14010582824142a5e0baf1617ad99410b6145b0e35859ac2fb61ddb61c6875a4116217f8ceb6c7f9d72d9ed6d8442852552559cd6da2e79f1b52659f56d8a008266c3b7608350a1a856f43d8215a8c2b6c7e2d36d2084adcb6c5b9d94da158d040bac5b54e9a88ad0fe18e5db62db083d6f36a32343f86178d0a2689af437ee894d0efb779b7f44a1fc30f49879342f1a144d3180a59b42ec22c18cb36cb064d15eea6d6d36bf2d43bbe894d09ef769b628fed8f50edf7a9b6376adf114962729b7555a0a1778d2be8943f861567040ba09b584db1cd55286609b7f35af86d66368279c2bceec6d92f8ab1b653ae86d0e636c579df0dab86d044282c14120a390f0b9b824dc376abaacfc36c20f5d959b86d84f38259cb95e21430ef3b26a59472c0d922e7b8eb4deae14cb05658214c2ca61ed3051987c2c3d16164b0b55852ac3eaa93ad1a44aeeb411ce15514d328220c2eead1cd27fb6eeb62ee2b3ad0fb3acae4145a1bf10ad6870b44d91b3add55ab85d3a75b8775040064eb6155ab6acf1d6c5dc427ce1fb51d0485b9437ce15552d6b82ab43bca165331d385db4129614cb05068583410a61c430a188e4c3f35b15e7405686ed4107a17617538ae534428641770df384f9c3bce5ad7336bb28e4155a16530a658252c295608530f6987a2c2d5696ad5b56ecc34385a6acecb56c2c14120a08e742648539dd55acfd4dd56cb0bd9faa6a6d7556cc37410b5aaad8a4a8285c102ee2ad445687a4d595992adf256a8613c55b9cad78d2af2b5ed0aa7f5051f6f2b62acedcadd2868579b395b1cd540567b2b6142eacad84f38559d295ac285725682214116d94add0c28259bc95b1f9305298554c10a616530ea98532c3e5609ab09e59f1b5cb9988adc646bda1437fefdc51cbb86edcfb6e974d4734602b7f69af1a54c9687895f44a1fc331808285daa5a562f04f38559cf8dacb2d04f3b64b5e65aad2d617a86f9c3bce14e75d32a24b3965b09e75e96bccb62b422ab7519690253265b45cf6142bf4b3465b1de758749173dfa5b692f20976f4b7b25aad2d0473b4b3437cdad2d8ea6a43d4d15e317d78c28c173aa5b6dad0ffd85dac16d62ab704f38559d279ad92dde1684f9b325be74d45668285c2acef12cc496c250c1245f12dfd1287f0c13ce17677b1685684556e0b6b0bb587fecdb5a4de50ef3ac3a4ac5e692f687a7d8b628021f716216829d5f85a6dad0efd84fec37f61ffb0e35859ac12d6176b0a0d8216c3fb61d1b05b5af0b4160a09050473a5b3429cdfc2dea16af0b63bcedc2da2e7ae994deae7c6d0a658548c124608535b66750b6160a09050473a073429cdc42d89f3a4f35505a0b0504828239d679a14e6d416e9735f79a14e74b2ab7f3411ce1de722e79f1b4124609430df387535c851dfcd84c2972b49b5a7c6d11fb87b2c139615cb04298714c2ca61ff30fa5826adad99fbcdb22dacf3411ce8bcd0df396b5d9acad2ccc5e6c7534d15e322cd9e6cb0bd2b9a950cc9e6c2574db5a422b0ea686f9cb5ae16530a55a37341246d2cd04a1ad7331b9b0b050482ad73611ce950d0a73657363a9a5e6ef2e6f4b142a45a5cd8f95822ac295608530e298594c1466174b0b558752c28160acb71d8954aba39b149d0e4e82a743c46))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17610f33a5ab31ffbacbd053aa8ff43fcefbfd5a128aa7d543adc2d05c77eff613ced3fd0b238799c4be2204979be72ff6e89eb5b571be7cff63c460a4348aa74ff616d6ac6d0bb5ae6d347fbadfd76fe82a9c39ae08df465ead094289dedfdb26face735bfb14955d7e82574107a33010aee877ec37f61ffb0e35825ac2ed6141b0e8d82dac2c8e0b673a27ad6d50abae37d437e87f9d83fa81fd04b3707f77dfaaafcc0fec6f9c2e9a3f3cdf7ec5dc58d8a0aad598687cac145a1c2d042986fc42f460bab0a6287f8c3886bd9cc37edbd5c2a7eb39cdd7ef12742c8ecd7d0ff3b2bf355fb1fff5dbe72bf64286f37d09d882d9ce89eb5b54e7eb73f43eae174d5e1c8bf346c31dcfdd70e86f9b39fb17716362859b4145a1c2d0df885e8c298a1c4340128594c2e660a2b0fd58584c10021fff0ef3b6174377acfc50e9a824d43c462679796887cac11561cab0e408214c38a609530b5987b2c57021bcb0dd9859a4512a1bed0b3a85ca437d21f1d0bec85af376fbc6c527f684ed5661a178b0eae8594d9589f37d85b39d13d6b6a096771bec8bd4d91237570be98214c3d9616ab144a88cbcf9127088e6bec57a43cce1f710551bc5f43f9a214355eeb65f437f6096b04dd85353b2fb15190a6a9e824383a1dd50b2e85553e2fbd17d0ff3ab1b3a2fb1f710551ac1f4279a214355eea89f4e02aa0f5733e898042a3209870e35870741336165d4c3e85553ccfba47d0e358261c6c121d070583953942cd6096b0acd873ed30fa1555493e84ec49dc9927d8e368d8841399a27d8551871b43bf61bfb0e35825ac3c7616fb0a838761c4c0264670afe87e8c3e26365d0456691f613361507117f9232530fadcbd1151661f628021ee50e0e871042b521769048c6c1f7ff7a5a77503e87f9d41e9a07d8dfd825ac3b0e4e00ffdee6af5a37a1dfb09fd86fec2ff61c6b0b35825ac3ad61eeb0a0d8266c10b608bb047d8541c2ef61d1b0ec3829ec2a321d1964e4a72f428021f710f7287654388215a937a782a859b7a1dfd051a8980428120a10e6dec7dc41546a5bd0de69e534fefe17130afe696f615461c6d0ff39e534fefef8c50a3a857f4131a1f1304e68c23c2f72598ce8def7af438d6099b042d874656cca15a90f72bd5b3bd7b14017b5e87b94383a1c414b5e9bd3bed7b14350e0eb9af52d7b1fe755ee79af6280215190e8c8dd442cba0a5d0f60b3ed3357b1dbb09dd86eec38d6166b04b5877ec28b614bb0ecd874656cca15a90e0e87b95b97bccbd0aaa672f62aaa73257ab66b2f63fcef4bce65ec59745aa18cbdf8b4a0273e97bd8bd0b23a92f416ce64df72ae692f616ce083d09f38799dd8daa03cec5ec57a54a7a095d0b23a22f3917bdf9d4ece622f70a7a3301387f877ec27f61bfb0ffd871ac2cd6096b0bb582d6c3f0e177b0ec382dac3cce1401055184f9d407a15a11024859543f2a096745aea4ed437ce08e734b685d8c3fc6fd3d0bb3856f4108a3cdf314589e7416423d70fe9ec5dc42fb251ed2cf69cdfcc4f216530538871c42f0a1e330a05935343e49a53d90a1ae4f50a7b09e77c9ee9d743bcdb93d8a4aab1b5607a8b5d49da8591c28021f7109f385b95747a0b910bc8821443eae1e9704a687954122a1c1d0551877ec27f61bfb0e35859ac12d6167b0a8385dec3b0e4b3f75da6e8f61546a03d0df38239c2b42094d1531a5d743caa55e110b187af42ece7609048a898042ec659ed39bf8707495eef3590ff18594c38e213fb0fb385c4c281609ab0be8859ac2f461f9b0fed85dec388e17851d668fed429cdb03d8b238259c3cce467709f3680f62dca8bdd041ea15544286ac6d0aaa8bf2474121de504668785c12ce1be70ef382ab557baebdd0a738250dcebad0dd39928239bd7bb65855a6e6af7610b630dd67bc62f7616cefa2541eea647442863a0904b3a2d7437cd83dd8a0082a8c12ba33010aee9c3fc3bf613fb0dfd87fec38d6166b04b585dac11761f870fcd87f6c3b0e0b6b666e8259dfaba93b50df38239c129a696d04aa85d8c2a2a1fe30e20829051dba1bd93b0487d9c2b7afd591e6f63b77304a86dd117a87e4ca7da3387042987caceb7186dd840085dc4e6fe0a710e389cffc2fa208530fc9828cc2fe61c812be5858843fa214e70df887b14278625ef0e028731414b216e8e66ec533457618cdd9c5daae73e9bb1db55c866d37771ba1c6b0b9d8261c112a26010b2eb3de45aa1b8dd842d854642cba08950f9d859ac27f6158713008eb43a1bb0aad606e6437741ba1de6f06ec533536b9a0dd8adabb5b381bb163104a1b7d755e021f2aefaeefc043c460b0348008214c2fa6154b0a65ac09428e1975d8ade97023cebb875d049169d762b6ac89d4ba261d763e5608530fc58592ce5299b5df55aafd455f1a37b5260e62d7782aafd5d144a87b2c279608530ea985f4c2aa6e4c4feaef757445ea77feeeaec7e4c14a6155304298594c3aa61f2b04d584f2da1a9955d954faa873cabbaa1d59ce69576e89eb5b578ae6157629960acb04298594c3d9616ab0a55b2b14512a232ef8aec5dc42cda142d0516870b53b3a1bf104f387d15b0ba1be76d2e85aac3d5609ab7fe28214c38a6165305c5907b42ae6cac5348c85ef43b3a1758ed2ec20043ffe17a35c2e8210c1486144304098539d958a16530b99875cc2916158b0bc587d54276a69190b5a9bc342eb21e210ed4a1c04f9921e0b04b39253c10a622f52a7f6e1763ffec85cec2ec7ffd8d8a17a30e21b2177004a16530bc587eac276a1fbd0b09781763ffe16dd61e282a743c461e75050677e763f260a530aa99d13c10a616530ea9854ac3e5609ab09e58a254a7da15230491965b49de9db9d8ff382b9df44aab9d8fe18585db95a1cd571ce6ce762c8e141771ce64e763e0ab424f1cef76743e0a1e676e14bf677013a0b66decef05a4d319dd9d8f33bb6733b3b89293d867b6777d3a1dd90ad2870e41072c99d6e14b22743bce45cf724ea5d14512a15230491b5275293aa1950df372677b8521de704b385d9c3ece) (ReplayFast.packedGroup 6 0x1e330a998214c2ca61d530a59856cc2a160a530ae5876ac3cceb9c30a0b8585df4c6b0230eb387b9d48c609e6d331c7b9c146eb8630b9b7e98fb85222190eb387b9df146c8230f49b898c2b1a1d4d04f3ae35437cde263e41198c0416cec8230f4987b9c13ce96555c6a9f1b429ce1be754da85684553e412f0ef37918e39cea463d4d18205d08c717e77c31c285d70c7156705238599d9046b8a30eec8769414721c39041c8a1bc443216e70551ac70d90461fc30f498b064a67adc2904b3a2d75276a1be7047382535d346478f04ae857746602177d0efd84fec37f61c6b0b35825ac3dd608bb0edd87e1c3f361fdb04dd8761df3461cd50b729a5b42ec61fe372d18255429aa15151cb1829051db9e5a3d8e1b208c3d2615a17e9e7e68f90461fc30f49bd9d42bcde9a38ddaad08b534713b10a66a528c2b4a1c3962518205c2ace17e705238285c2dce1667641187f0c3d268ea35c01aca8b1d47c8230fe187a4c3ac220490a35879ac2ad61c6b04b5875ac3dd608bb0edd826ec14f6d2a30ddaaca8f856a15e6e951f8a8db85192a3e15a8763bc547c8230f82a328c2dca1e552cdf871d429aa39630f5e820b5c8458ca3e41187f0c3d26b4d50af36528e148e15670b33be28b89473301218c8aec3f14708175c51c5b9c2fce0a177451e508c39aa1bb54f11a428c2b1a14cd60916428f2246ff2342c1a6474107a0b66ff91c50043ee20aa358e1b208c3d261c85054285a143d1e083d0bb0905dd3d6a98c34bda822ec29760abb0b5d877bc2a5e1c6b0b35875ac2ed6178d0a35851ec3bf61e7b0b0d8596ce1c2f1850e3a8b5442e9e17cf19168261427b20baf34368250c3a8a646d0f11afc0412060b036d5aa400438820853055087fcc3ae21cc90f926448f90461fc3160cb048e15cec8230fe187a4c4432c802cf11f208c3e0afa230573ac70d90461fc30f49ab2f42b1a1e4d0bc6bf08c12cdfa23e411873243a4a29e10519878cc10a616530ad987cac2b96bc230ac685e3444320ae77e11e653437cdbc23e41187a4d7a2a7e770ad08886415cee0dd04736d08f9046a50d2e576508fb95ac822f211f208c3f86167b0f838e78bf047b1c3641187f0c3d261cd50ddaab2f39047b1750523a408cdb89b023ce2282db57b859023fae1852543c2e17930ff38759ded0a1cc9056485b24124a1d250a0b8585c15ce16670e738205c3dced3c3050b8559c2dce1e670bf3bcd0c53c20b8d135b878cc2ca6b774e9e1f70a44432b1c30b238799c27ce7fb705b36f70e1002892952c2914550b0a08192c4f85063eb871d670ff38785c282e0ae75ce1b670c119a1ccd0b9b6e70f638613e6ece1c585c13ce17dd0b238799c12ce1ee77e706c70e14eaaac30ac6851343b1a084d0e2687ffc382e1d677d1287324124a1d250a0b82b9c3fce1e671b8c85e4df5861edf0b13a6b0bf58717dd0b0baf51412cd9ac38b9bb71142ebdaac3f96187a4c2e4ad174f961c739c2fceb0c304929b7142c2e88c30eb38205c3c2e1f050b33b330bd9870a390f5ab000b9987dc2905738291c2c8e14170f338285c3dce84c2e261c7355429984c3dc6187ad5fb39b8c3e461a85342bcd98c3841ea6db4709e876ce461c7355d00588c38fe18759ded09b0c3fac187324159216c90f6487494142ef043040b8759c3ffe1c170b738559d9c8614170b33acd0c3fce2a9f0b0b8591c12ce0ae70f3387b9c3c2e09e70bc985f75890a38baf9a1f5d142ee1b3438bb887f9c2c8e09670b0b8291c15ce1e670f738785c37e217930b19878cc12661c530b298254c13160a530e45bb90c13cec8456e14ae32416ce1cd50feebe1e43eaa409555eeaa9a4556e2d510ef3a64a453121fe30fde9919c52fa1f66f721c5f75890ab8c8e721c7ad42cce16470ff382b9c3dce14170bb88259c2c2e0a470f338785c37e217930b19878cc12661c530b298254c13a6098b0f258722d388609e7056685f75ba899c438400a391416ce1fdd7c3caa9a571921cd50faa8779d32520aad09f2822d4531208130fde86ef5830a1f110fe0893c3e08708170fff8705c3ace16670ab68779c2dce15670a0b8591c3dce17710ff38259c2c2e0a4705738799c37e20a330b19878cc2a66b5b504298714c2ca61d536e1485f2c3e561e4b0ae5876ac285a604f0af3bd5953b0609e72e57ae53437cd9d838556870b5c0ba29890e21afc03eb0716670b0b8285c2aced1750fe18205df3058583e9fe88123f307988350c187ad4148e16e765fe82b9c3ace6dc50a0bb70a48c3aa8031c5d6860e2dced8830ef39dd5c148e08010bb8a7875b85af12942b691e9de1066f57651cb036596b214cb042987b4c14661f0b0f458592c2d560bab0faaa4eb46912c28369d687f042b5acc84e141c20042ee21c8104a88550428e217750516adb3546ca1bf1049185e25cc3994838fff85f1c2f2e1f770fb78207dd13a1c1eec41c291d97f998838523b220bd10714c7051ca6873910716e750419b713e1071f2b0a558214c2ca60a33604e6820ffa0683030eb3b1c0c282e8f030ec7a15742bbe38bb37ab63c0f4e061bb5738182e3d3006158ef381e4e74b95da7038573b200b8e0715e90a0b87dc43dcecb036981824251ffa0926e581c7ad415ce16470f33a0273a6071e6763b687ad415ce8ffd1c5d60c0e39aaf774fe81c77643b4a14a5051c820e43cce1d670f738591d71921cd50a0bb240db852744f4ece8279c376adb9d057387f9d4aba1f66e481c5685d4060b673a27ad6d4dcee6b1f0eae8279c3d9609cb0ae582574376a08530e298594c3e56172b04d5b027415ce9cfd0ff3aa80c3fc617a30e818788de7fa08c2f501ed09416cdaa03da01a500c13ce1f710e368812414d6156b5338859ac3ad6085d0fce85dec2bf60a7b0a3a86f9c2e9af3b50a466d00e2e6e494f0e5b6500e13ce20490535a99c42cd609070b3e6e00e82ee14cd1de46600e2b6adc2cf401c559d500716e76401c7b9d1ffa08850f8282d9c3fcee55d0b23b000ec9bed3fd041ebbff56d9215174b567bff6107a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xa4d0ff3ac64c290a1bc705cb85ddc2fde141f050fae84c13ddb193f0899b7159126de935f498251c284e086777896fa4f2d26ae92ef49c765c2ede161f77896ba4f8d26da930ba38745c29ee170f4d8965a4e27fa1bd70e2fabc4b8d271ea70b6b82e7c3dfe9b12ed49ec70d90461fc30f73b184c149a1fe74a49bf24d5e260857044f88af55346151efe49ec70d90461ee76309829343c9a1fe70beb876fc3b6ea9a30b6f6524f6386c8230fe187b9d8c260a4d0ff385a443aae6b7f54d18715b9127b1c3641187b9d8c260a4d0ff3870f4134e1ed70b0787fbc2dfe1ebf72318537bde2716475789c2b9d6386c8230f73b184c149a1fe74d898791c2e8e1ea70fd382c9dc8c60a26cd89c7f9da626171704078783c3e1ee963548974c4f9046c6130f2687f9c3cce9d1305bf84eddd2c6b8e2ce89c7f9d9a26e96342897344f6386c8230f73b184c149a1fe70b3f82afdc8c61f5ec289f208d8c261e4d0ff3ae38c136ea913d8e1b208d8c260a4d0f26be38d4cc614b6f089c7ffd6386c8230fe187b9d8c260a4d09e487d1c162e0b770ffb8283c121e0b0f0efb89af553461cf6e309c559c2dce1ce74d096e84e3dcee46304776684edb8a1fe7040b8285c2fceb1c36411ba04df02694130e9b84edc296e151704db8551c122e0a375331ba58d0fc6aee3617187c154dc594138573a204c3f4e1bd774b1be38bf0271f7104848519d10261d46f409f208c3d92088543f16204f90461e9309d8a5f8c124a1f0562618591c1002c8230f738759dafc60b010f2387a9c298e1e277661ba20bafc716677c7165f8f0fc616470b338291dd2c587e38b338291c2c2e1d6736e282a8c3fce93e305b18569df1c6fae304db64f8f90461e935ef1be4f42c8e0ae77cf16f78e3ee2c8230f73b878d13c60a396af1824250dc61626eaf1ec70c3dcef9e30bcb857bdd14614eefcf1ec70c3dcef8e37d71852dc2a2e84630b9b6278f63861ee70ac78731c3d1ef2e2f0f1ebb8d3dc61cc70f478225c3b1ef8e3697167b8e147216477b716bb8f90461e930e6abd373edc7c6e37c71beb8d75c615175371f958c3e6dc6e3dfb4a520b0dc7f82363767eb8fb5c692e2dd71f09b59045dae3d8e187b9c292a13e70a0b8799d08c5f2e3844ba918c2f1dd2e3e171b958b25c709e7641187a4d21b9c2e3e411877641472286f0b0b8505d6386c8230fe187b9c3ccedc29160c84f9df3461cd541b1be18c13cdf8e38eb3ae38e3cce16170a0bb208c3f861e930f73a6d8d1ec6e0e3051ca4a8bc1c79763641187f0c3d261ee70526bd3743b1e809d4aae87ad519b98f63e411a5d8c292a0a4d6db265d8f9046c76361368557b8ec7b1c3641187b9dc8c6a50d0eef66d8e3dce1cd579b185255c8c6b9c2f9b1f758c3bb20a3905b3b208c3e0a09e741b1f208c3d260a4d645e7758f90461e937ab187c1413ce0a4d7c9e7d58e3dcee5630ac79937d0139e563e41187f0c3d261ee70526b230c3d6aca6d05b37a58e399209250e928a7841466) (ReplayFast.packedGroup 0 0x1fff58e1b208d8c26))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 32 ||| neg 46 ||| neg 48 ||| neg 49 ||| neg 61 ||| pos 72 ||| pos 92 ||| neg 96 ||| pos 103 ||| neg 113 ||| pos 114 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 32 ||| neg 46 ||| neg 48 ||| neg 49 ||| neg 61 ||| pos 72 ||| pos 92 ||| neg 96 ||| pos 103 ||| neg 113 ||| pos 114) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 23, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 63, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [53, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 58, 60] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 1 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 15 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 2 (by decide))), (sz.lift (by decide) (m.bitC 15 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 1 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 38 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 32 ||| neg 46 ||| neg 48 ||| neg 49 ||| neg 61 ||| pos 72 ||| pos 92 ||| neg 96 ||| pos 103 ||| neg 113 ||| pos 114)) (b8 : f 8 = false) (b32 : f 32 = true) (b46 : f 46 = true) (b48 : f 48 = true) (b49 : f 49 = true) (b61 : f 61 = true) (b72 : f 72 = false) (b92 : f 92 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b113 : f 113 = true) (b114 : f 114 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 65, 93, 97, 99, 123, 144, 184, 193, 206, 227, 228] := by
    by_contra hno
    have : (pos 8 ||| neg 32 ||| neg 46 ||| neg 48 ||| neg 49 ||| neg 61 ||| pos 72 ||| pos 92 ||| neg 96 ||| pos 103 ||| neg 113 ||| pos 114).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 65 ||| 2 ^ 93 ||| 2 ^ 97 ||| 2 ^ 99 ||| 2 ^ 123 ||| 2 ^ 144 ||| 2 ^ 184 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 227 ||| 2 ^ 228).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h93 : (2 ^ 93 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h184 : (2 ^ 184 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h227 : (2 ^ 227 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h228 : (2 ^ 228 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h65, h93, h97, h99, h123, h144, h184, h193, h206, h227, h228]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 93/2=46 by decide, show 93%2=1 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 184/2=92 by decide, show 184%2=0 by decide] at ek; simp [b92] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 227/2=113 by decide, show 227%2=1 by decide] at ek; simp [b113] at ek
  · rw [show 228/2=114 by decide, show 228%2=0 by decide] at ek; simp [b114] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b46 : CertH5.Sinz.extAssign p w 46 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b92 : CertH5.Sinz.extAssign p w 92 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (92 : Nat) = CertH5.slot 27 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, false, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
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
  have b113 : CertH5.Sinz.extAssign p w 113 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (113 : Nat) = CertH5.slot 48 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b114 : CertH5.Sinz.extAssign p w 114 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (114 : Nat) = CertH5.slot 49 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (49, false, false) (by decide)).mp ⟨i, (coord (q i) 49 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b32 b46 b48 b49 b61 b72 b92 b96 b103 b113 b114
