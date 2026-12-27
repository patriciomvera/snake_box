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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))) (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059))) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259))) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387)))) (.fork (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))) (.fork (.fork (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 90719172731011)))) (.fork (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (.fork (leaf 108312969388163) (leaf 1105927)) (.fork (leaf 8246941245443) (leaf 12644987756547))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403))) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))))) (.fork (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541666164743))) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541666164741)))))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40134926082057))) (.fork (leaf 79791760605864921497911300) (.fork (leaf 92919001325703) (leaf 110511187370119)))) (.fork (.fork (leaf 110512261111943) (.fork (leaf 92919001325701) (leaf 110511187370117))) (.fork (leaf 110512261111941) (.fork (leaf 110512261243017) (leaf 118480929112868742923075716))))) (.fork (.fork (.fork (leaf 118482109704489460334379140) (.fork (leaf 118482109776547054372307076) (leaf 1138699))) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 42333143932933) (.fork (leaf 42334217674757) (leaf 42334217805837))) (.fork (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676)) (.fork (leaf 81000834017453136398098442) (leaf 95118293049477)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112710479093893) (.fork (leaf 112711552835717) (leaf 112711552966797))) (.fork (leaf 119690002524450360552145028) (.fork (leaf 119691183116071077963448452) (leaf 119691183188128672001376388)))) (.fork (.fork (leaf 1171471) (.fork (leaf 25840603750407) (leaf 43432789794823))) (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526))))) (.fork (.fork (.fork (leaf 96217938911367) (.fork (leaf 120295719821861886777966726) (leaf 120295719893919480815894662))) (.fork (leaf 120295719893927177464438922) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))))) (.fork (.fork (.fork (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801122309))) (.fork (leaf 83417800140907063963435012) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371656237074))))) (.fork (.fork (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (leaf 117110136316053) (.fork (leaf 117110136348821) (leaf 117110136283269))) (.fork (.fork (leaf 122108149311589196837830788) (leaf 122109329903209914249134212)) (.fork (leaf 1237015) (leaf 17044108140551))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47830836371463)))) (.fork (.fork (leaf 47832447049751) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))))) (.fork (.fork (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 118209782210711)))) (.fork (.fork (leaf 118209782145159) (.fork (leaf 122712686017380005652349062) (leaf 122713866717090412655427718))) (.fork (.fork (leaf 1253401) (leaf 48929945346069)) (.fork (leaf 48929945346057) (leaf 84626873552489231146975240)))))) (.fork (.fork (.fork (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 119307280490633) (leaf 123317222723171364021371016)))) (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536))) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))))) (.fork (.fork (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 1946378251))) (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 1812094987)))) (.fork (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171))) (.fork (.fork (leaf 6107127819) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (leaf 10537361555))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 10671579283))) (.fork (leaf 12550660251) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410))) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429))))) (.fork (.fork (.fork (leaf 51129237069845) (.fork (leaf 51129237069837) (leaf 51131384569883))) (.fork (leaf 88521223397525) (.fork (leaf 121506840682651) (leaf 103914386186389)))) (.fork (.fork (leaf 121506572230805) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935)))))) (.fork (.fork (.fork (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343))) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255)))) (.fork (.fork (leaf 88521357615247) (.fork (leaf 122606352326811) (leaf 105014032031895))) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303))))) (.fork (.fork (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))) (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657)))) (.fork (.fork (leaf 106113677910169) (.fork (leaf 106113677893785) (leaf 125736550106432867944038544))) (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (leaf 54428711542787))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 55528357404677))))) (.fork (.fork (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (leaf 99517145063557) (.fork (leaf 99517413499013) (leaf 126945623549545180858433668)))) (.fork (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103))) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))))) (.fork (.fork (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903))))) (.fork (.fork (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127005875298439))) (.fork (leaf 127548389367904913555996806) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)))) (.fork (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 26940786663433))) (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177))) (.fork (leaf 128104984289417) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)))) (.fork (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))))) (.fork (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 59927477723149))) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))) (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 130303739125925))) (.fork (leaf 130304812884139) (.fork (leaf 130304812884133) (leaf 129361999467265690067828876)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))) (.fork (leaf 1433647) (.fork (leaf 34637770743847) (leaf 25841409253391)))) (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904807))))) (.fork (.fork (.fork (leaf 131403384971431) (.fork (leaf 131404458746027) (leaf 131403384971407))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033))) (.fork (.fork (leaf 35737416622125) (leaf 35737416622121)) (.fork (leaf 35737416605737) (leaf 106114751783081))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132504104607919) (.fork (leaf 106114751766697) (leaf 132504104607917))) (.fork (leaf 132504104607913) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))) (.fork (leaf 33538661834789) (.fork (leaf 29140480991253) (leaf 33538661720085))))) (.fork (.fork (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 103915996995749) (.fork (leaf 134702859460787) (leaf 99517816152213))) (.fork (.fork (leaf 134702322573477) (leaf 134702322573461)) (.fork (leaf 103915996881045) (leaf 134702859460773)))))) (.fork (.fork (.fork (.fork (leaf 134702859460757) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220))) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 131781917195878797998850196) (.fork (leaf 131781917195880447467618452) (leaf 1499191))) (.fork (leaf 34638307680295) (.fork (leaf 34638307680279) (leaf 30239992635415))))) (.fork (.fork (.fork (leaf 65424633258023) (.fork (leaf 34638307581975) (leaf 65424633159703))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 135802505322675))) (.fork (.fork (leaf 100617327796375) (leaf 135801968418967)) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))) (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553)))) (.fork (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593))))) (.fork (.fork (.fork (leaf 66524816023577) (.fork (leaf 1531963) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 1548349)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 95509714816837451367415836)))))) (.fork (.fork (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (.fork (leaf 134804600693310393056346270) (leaf 4362592317)) (.fork (leaf 4362592313) (leaf 4362592305))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929))) (.fork (leaf 4362575921) (.fork (leaf 8657575997) (leaf 4362543153)))) (.fork (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601))) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))))) (.fork (.fork (.fork (leaf 12953575613) (.fork (leaf 12953575601) (leaf 12953575585))) (.fork (leaf 17248559295) (.fork (leaf 12953559217) (leaf 12953559201)))) (.fork (.fork (leaf 17248559293) (.fork (leaf 12953460897) (leaf 17248559281))) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))))) (.fork (.fork (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54431396159491))) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (.fork (leaf 46734412161093) (leaf 55530505183301))) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805))))) (.fork (.fork (.fork (leaf 55530236715013) (.fork (leaf 55530505150469) (leaf 97926681079912863791333380))) (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 112713432342661)))) (.fork (.fork (leaf 117111478853765) (.fork (leaf 136617030250594996665729156) (leaf 1630279))) (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (leaf 56630687899719)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 56630687948871))) (.fork (leaf 56630151012359) (.fork (leaf 98531217821732469624815622) (leaf 98531217821735768159698950)))) (.fork (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))) (.fork (leaf 127008023044231) (.fork (leaf 137220976660575446774595718) (leaf 137221566956385805480247430))))) (.fork (.fork (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 99135754527527676485877828))) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)))) (.fork (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 119310502125765))) (.fork (leaf 110514274869385) (.fork (leaf 114912455614601) (leaf 128106595147913)))))) (.fork (.fork (.fork (.fork (leaf 114912455598217) (.fork (leaf 119310502109321) (leaf 128106595131529))) (.fork (leaf 128107132035209) (.fork (leaf 128107668906121) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352))) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722))))) (.fork (.fork (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403999518663131274) (leaf 1679437))) (.fork (leaf 51132458688525) (.fork (leaf 51132727140421) (leaf 59929625501773)))) (.fork (.fork (leaf 51132727140365) (.fork (leaf 100344827885064449117683724) (leaf 130305886871749))) (.fork (.fork (leaf 130306155323589) (leaf 130306960662733)) (.fork (leaf 130306155323533) (leaf 121509793800333))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708)))) (.fork (.fork (leaf 61028331806791) (.fork (leaf 44535523106831) (leaf 61028331806735))) (.fork (leaf 61028197556295) (.fork (leaf 61028197523471) (leaf 100949364644900102929465414))))) (.fork (.fork (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))) (.fork (leaf 100949364644900102929432590) (.fork (leaf 100949364644899552838074382) (leaf 1712209)))) (.fork (.fork (leaf 53331750412365) (.fork (leaf 53331750412361) (leaf 53331750395977))) (.fork (.fork (leaf 101553901283135817486237712) (leaf 132505178579145)) (.fork (leaf 140243660158007591654981776) (leaf 102158438020455122562727954)))))) (.fork (.fork (.fork (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506))) (.fork (leaf 1744981) (.fork (leaf 51132995625029) (leaf 64327672045651)))) (.fork (.fork (leaf 51132995624981) (.fork (leaf 64327672045637) (leaf 51132995510293))) (.fork (leaf 64327672045589) (.fork (leaf 102762974708232082422267924) (leaf 134705007206611))))) (.fork (.fork (.fork (leaf 134704470319301) (.fork (leaf 117112149942421) (leaf 134704470319253))) (.fork (leaf 134705007239381) (.fork (leaf 121510599237781) (leaf 134704470204565)))) (.fork (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))) (.fork (.fork (leaf 141453323878914215296663700) (leaf 141453323896928613806145684)) (.fork (leaf 141453323896930263274913940) (leaf 1761367))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65427317907527) (.fork (leaf 52232641372183) (leaf 65426780905495))) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)))) (.fork (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 103367511432038389123694614))) (.fork (leaf 119311441649815) (.fork (leaf 122609976631447) (leaf 118211661586583))))) (.fork (.fork (.fork (leaf 135804116164759) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)))) (.fork (.fork (leaf 142057860602720521998090390) (.fork (leaf 1777753) (leaf 53332287348821))) (.fork (leaf 53332287348809) (.fork (leaf 66526963769431) (leaf 53332287348761)))))) (.fork (.fork (.fork (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369)))) (.fork (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 119311441764505))) (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033))))) (.fork (.fork (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (leaf 136903761928345) (.fork (leaf 142662397308512430458568904) (leaf 142661511833270045606740120)))) (.fork (.fork (leaf 142662397308512430458568856) (.fork (leaf 1794139) (leaf 67626206978075))) (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (leaf 138003407790235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749))) (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301)))) (.fork (.fork (leaf 68725987057693) (.fork (leaf 105181121517887267174711324) (leaf 139103053717709))) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125))))) (.fork (.fork (.fork (leaf 143871470702081848601378972) (.fork (leaf 143871470702081848601313436) (leaf 1826911))) (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951)))) (.fork (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855))) (.fork (leaf 105785658223678075989245982) (.fork (leaf 140202699579551) (leaf 144476007398866557538582734)))))) (.fork (.fork (.fork (.fork (leaf 144474900589715786290544798) (.fork (leaf 144476007398866557538517150) (leaf 1843297))) (.fork (leaf 53332690051161) (.fork (leaf 53332690051153) (leaf 70925010313305)))) (.fork (.fork (leaf 53332555800609) (.fork (leaf 53332555735073) (leaf 70925010280529))) (.fork (leaf 53332287299617) (.fork (leaf 106390194929471083827036192) (leaf 6913040483))))) (.fork (.fork (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 7181492323))) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))) (.fork (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))) (.fork (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)) (.fork (leaf 16309346531) (leaf 15772442819)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954))) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581)))) (.fork (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 64328209031237))) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))))) (.fork (.fork (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 131407277777123) (leaf 135805726941411)))))) (.fork (.fork (.fork (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)))) (.fork (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 66527500754985))) (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601))))) (.fork (.fork (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 108807751488355205487820872))) (.fork (leaf 108807751488355205487820840) (.fork (leaf 108807456308923179341512744) (leaf 108807751488355205487591464)))) (.fork (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 132506789404841))) (.fork (.fork (leaf 136904835915977) (leaf 128108608430249)) (.fork (leaf 136905372803273) (leaf 136905372803241))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 1925227))) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755)))) (.fork (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613))))) (.fork (.fork (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 110016824881924623630630988))) (.fork (leaf 110016824881924623630630956) (.fork (leaf 110016824881924623630434348) (leaf 139104396091597)))) (.fork (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 148707174039094307952623788))) (.fork (.fork (leaf 1957999) (leaf 69826438291535)) (.fork (leaf 61029808201775) (leaf 69826438094895)))))) (.fork (.fork (.fork (.fork (leaf 110621361578709332567834670) (.fork (leaf 140203907735783) (leaf 132507192058031))) (.fork (leaf 140203907735727) (.fork (leaf 149311710744885116767158446) (leaf 141303419363565)))) (.fork (.fork (leaf 132507192107217) (.fork (leaf 141303419363561) (leaf 132507191877809))) (.fork (leaf 141303419347177) (.fork (leaf 132507057856689) (leaf 141303419347153))))) (.fork (.fork (.fork (leaf 132507057660081) (.fork (leaf 141303419314385) (leaf 132506789224625))) (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912)))) (.fork (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))) (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (leaf 67627683438675))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627683438643) (.fork (leaf 138005287182579) (leaf 138005152948451))) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))))) (.fork (.fork (.fork (leaf 66528305913909) (.fork (leaf 68727329169461) (leaf 64328208916533))) (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676543674628493180980) (leaf 139104933028053)))) (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641074869) (leaf 139104664330421))) (.fork (leaf 151125025727869210456785108) (.fork (leaf 151125025727869210456785076) (leaf 151125025714356761367576756)))))) (.fork (.fork (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095)))) (.fork (.fork (leaf 66528440148023) (.fork (leaf 69826975162455) (leaf 69826975162423))) (.fork (leaf 69826975031351) (.fork (leaf 113039213253971786519593046) (leaf 113038991888536552793096246))))) (.fork (.fork (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215))) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 140204310323383))) (.fork (.fork (leaf 140204310192311) (leaf 135805189939383)) (.fork (leaf 151729562420147570182111414) (leaf 2039929))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440393817) (.fork (leaf 66528440295513) (leaf 66528306077785))) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554793))) (.fork (leaf 136905775554777) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))))) (.fork (.fork (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8523833459)))) (.fork (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411))) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))))) (.fork (.fork (.fork (.fork (leaf 16980599027) (.fork (leaf 16980599019) (leaf 16980598971))) (.fork (leaf 17114816755) (.fork (leaf 17114816747) (leaf 17114816731)))) (.fork (.fork (leaf 17114816699) (.fork (leaf 16846315707) (leaf 16846250203))) (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))) (.fork (.fork (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797))) (.fork (leaf 68727732019293) (.fork (leaf 68727731888189) (leaf 141304224768245)))) (.fork (.fork (leaf 141304224768221) (.fork (leaf 139105067245805) (leaf 139105067245789))) (.fork (.fork (leaf 139105067180253) (leaf 139105067180221)) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 141304358985975)))) (.fork (.fork (leaf 141304358985951) (.fork (leaf 140204578889967) (leaf 140204578889951))) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383))))) (.fork (.fork (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))) (.fork (leaf 70927023611969) (.fork (leaf 70926889394241) (leaf 70926620958785)))) (.fork (.fork (leaf 141304358969537) (.fork (leaf 141304358904001) (leaf 141304224751809))) (.fork (leaf 141304224686273) (.fork (leaf 141303956250817) (leaf 4210947)))))) (.fork (.fork (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4309253))))) (.fork (.fork (.fork (leaf 4210951) (.fork (leaf 4227337) (leaf 4276489))) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959)))) (.fork (.fork (leaf 4260111) (.fork (leaf 4227349) (leaf 4243733))) (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4227353) (leaf 4260121))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4210975))) (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4325663))))) (.fork (.fork (.fork (leaf 4342047) (.fork (leaf 4227365) (leaf 4243749))) (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4276519) (.fork (leaf 4227369) (leaf 4260137))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (leaf 4210987)))))) (.fork (.fork (.fork (.fork (leaf 4243755) (.fork (leaf 4292907) (leaf 4309291))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909)))) (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))) (.fork (leaf 4309295) (.fork (leaf 4210995) (leaf 4243763))))) (.fork (.fork (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4325685)))) (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227389))) (.fork (.fork (leaf 4243773) (leaf 4292925)) (.fork (leaf 4211007) (leaf 4227393))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4358465))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015)))) (.fork (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4276553))) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4243787) (.fork (leaf 4292939) (leaf 4309323))) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (.fork (leaf 4292943) (leaf 4309327))) (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4211027)))))) (.fork (.fork (.fork (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413))) (.fork (leaf 4243797) (.fork (leaf 4211031) (leaf 4260183)))) (.fork (.fork (leaf 4276567) (.fork (leaf 4227421) (leaf 4243805))) (.fork (leaf 4292957) (.fork (leaf 4211039) (leaf 4260191))))) (.fork (.fork (.fork (leaf 4292959) (.fork (leaf 4227425) (leaf 4260193))) (.fork (leaf 4292961) (.fork (leaf 4342113) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (.fork (leaf 4358499) (leaf 4243813)) (.fork (leaf 4227433) (leaf 4276585))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309353) (.fork (leaf 4227437) (leaf 4243821))) (.fork (leaf 4292973) (.fork (leaf 4211055) (leaf 4260207)))) (.fork (.fork (leaf 4292975) (.fork (leaf 4227445) (leaf 4243829))) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449))))) (.fork (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4292991)))))) (.fork (.fork (.fork (.fork (leaf 4358527) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4407687))))) (.fork (.fork (.fork (leaf 4456839) (.fork (leaf 4473223) (leaf 4424073))) (.fork (leaf 4473225) (.fork (leaf 4505993) (leaf 4424077)))) (.fork (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4407695))) (.fork (.fork (leaf 4456847) (leaf 4424085)) (.fork (leaf 4440469) (leaf 4407703)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4456857))) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))) (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))))) (.fork (.fork (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863))) (.fork (leaf 4424097) (.fork (leaf 4489633) (leaf 4522401)))) (.fork (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253))) (.fork (leaf 4506021) (.fork (leaf 4407719) (leaf 4456871)))))) (.fork (.fork (.fork (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))) (.fork (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))))) (.fork (.fork (.fork (leaf 4555181) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267)))) (.fork (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))) (.fork (.fork (leaf 4473269) (leaf 4555189)) (.fork (leaf 4407735) (leaf 4456887))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522423) (.fork (leaf 4555191) (leaf 4440509))) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))) (.fork (leaf 4440517) (.fork (leaf 4407751) (leaf 4456903))))) (.fork (.fork (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755)))) (.fork (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4424141))) (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4538829) (leaf 4424145)))))) (.fork (.fork (.fork (.fork (leaf 4489681) (.fork (leaf 4407763) (leaf 4473299))) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4473301) (.fork (leaf 4522453) (leaf 4538837))) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4538839))))) (.fork (.fork (.fork (leaf 4424153) (.fork (leaf 4456921) (leaf 4473305))) (.fork (leaf 4522457) (.fork (leaf 4424157) (leaf 4440541)))) (.fork (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4407779))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (leaf 4555235)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407783) (.fork (leaf 4456935) (leaf 4506087))) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791)))) (.fork (.fork (leaf 4456943) (.fork (leaf 4424177) (leaf 4456945))) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4424181))))) (.fork (.fork (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953))) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189)))))) (.fork (.fork (.fork (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))))) (.fork (.fork (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880))) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179)))) (.fork (.fork (leaf 12080021515) (.fork (leaf 12214255627) (leaf 483339))) (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (leaf 548875))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859)))) (.fork (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750))) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419))))) (.fork (.fork (.fork (leaf 14362435670) (.fork (leaf 1794059) (leaf 1138779))) (.fork (leaf 1794187) (.fork (leaf 876555) (leaf 1925131)))) (.fork (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875))) (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667)))))) (.fork (.fork (.fork (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))) (.fork (leaf 16644137080) (.fork (leaf 9663832080) (leaf 9866182672)))) (.fork (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496))) (.fork (leaf 92368640737296) (.fork (leaf 94567664025616) (leaf 95667175669776))))) (.fork (.fork (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760))) (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144)))) (.fork (.fork (leaf 109960827043856) (.fork (leaf 112159850332176) (leaf 113259361976336))) (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 9664421904) (leaf 14698020880)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 131951059927056))) (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 136349106503696)))) (.fork (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 1335315))) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851))))) (.fork (.fork (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876))) (.fork (leaf 11677319187) (.fork (leaf 12080021523) (leaf 12080799796)))) (.fork (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 1597459)))))) (.fork (.fork (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556)))) (.fork (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14227767315))) (.fork (leaf 14228283476) (.fork (leaf 14362001427) (leaf 14362501206))))) (.fork (.fork (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195))) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))) (.fork (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696))) (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (leaf 1990803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10200834072))) (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 98966247473176)))) (.fork (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776))) (.fork (leaf 10201096216) (.fork (leaf 109961363914776) (leaf 112160387203096))))) (.fork (.fork (.fork (leaf 113259898847256) (.fork (leaf 116558433779736) (leaf 117657945423896))) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 10201423896)))) (.fork (.fork (leaf 15771828248) (.fork (leaf 131951596797976) (leaf 10201489432))) (.fork (.fork (leaf 16308699160) (leaf 136349643374616)) (.fork (leaf 11274616867) (leaf 11275624488)))))) (.fork (.fork (.fork (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))))) (.fork (.fork (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14227767331))) (.fork (.fork (leaf 14228414548) (leaf 14362001443)) (.fork (leaf 14362632278) (leaf 1794083))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 876579))) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283)))) (.fork (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))))) (.fork (.fork (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 94569274638376))) (.fork (leaf 98967321215016) (.fork (leaf 11274772520) (leaf 12550733864)))) (.fork (.fork (leaf 11274838056) (.fork (leaf 109962437656616) (leaf 112161460944936))) (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 117659019165736)))))) (.fork (.fork (.fork (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 11275165736))) (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248)))) (.fork (.fork (leaf 136350717116456) (.fork (leaf 95669054717996) (leaf 98967589650476))) (.fork (leaf 100067101294636) (.fork (leaf 12550766636) (leaf 11543273516))))) (.fork (.fork (.fork (leaf 13087637548) (.fork (leaf 112161729380396) (leaf 116559775957036))) (.fork (leaf 117659287601196) (.fork (leaf 11543601196) (leaf 15771992108)))) (.fork (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916))) (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 12550783022) (leaf 11677491246))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13087653934) (.fork (leaf 117659421818926) (leaf 15772008494))) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646)))) (.fork (.fork (leaf 100067638165556) (.fork (leaf 12550832180) (leaf 12080144436))) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 113261777895476))))) (.fork (.fork (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 14698315828))) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196)))) (.fork (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836))) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478)))))) (.fork (.fork (.fork (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 117659958689846))) (.fork (leaf 14698332214) (.fork (leaf 15772074038) (leaf 131953610063926)))) (.fork (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))))) (.fork (.fork (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907))) (.fork (leaf 13691740236) (.fork (leaf 13825065019) (leaf 13825957966)))) (.fork (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 14362828886))) (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 1925179) (leaf 1532011)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376))) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 16643981371)))) (.fork (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502))))) (.fork (.fork (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475))) (.fork (leaf 14362894422) (.fork (leaf 745539) (leaf 1794115)))) (.fork (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 876611))) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 16107044931)))))) (.fork (.fork (.fork (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379)))) (.fork (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 113263120072776))) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 13422518344))))) (.fork (.fork (.fork (leaf 14698479688) (.fork (leaf 13422649416) (leaf 15772221512))) (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 136352864600136) (.fork (leaf 113263388508236) (leaf 116561923440716))) (.fork (.fork (leaf 117661435084876) (leaf 14698512460)) (.fork (leaf 13691084876) (leaf 15772254284))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131955086458956) (.fork (leaf 13691150412) (leaf 16309125196))) (.fork (leaf 136353133035596) (.fork (leaf 116562057658446) (leaf 117661569302606)))) (.fork (.fork (leaf 13825171534) (.fork (leaf 14698528846) (leaf 13825302606))) (.fork (leaf 15772270670) (.fork (leaf 131955220676686) (leaf 13825368142))))) (.fork (.fork (.fork (leaf 16309141582) (.fork (leaf 136353267253326) (leaf 117661971955796))) (.fork (leaf 14227824724) (.fork (leaf 14698578004) (leaf 14227955796)))) (.fork (.fork (leaf 15772319828) (.fork (leaf 131955623329876) (leaf 14228021332))) (.fork (.fork (leaf 16309190740) (leaf 136353669906516)) (.fork (leaf 14698594390) (leaf 15772336214)))))) (.fork (.fork (.fork (.fork (leaf 131955757547606) (.fork (leaf 14362239062) (leaf 16309207126))) (.fork (leaf 136353804124246) (.fork (leaf 1925211) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520))) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))))) (.fork (.fork (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16107044971))) (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235)))) (.fork (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144))) (.fork (.fork (leaf 136355548954736) (leaf 16643981427)) (.fork (leaf 16644989048) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3ffcc38c62097218a16481cfe64c64509038f40e9c0eee07bf03e090f84642e0f7964431476b9224c97a64be438a039080e6191eec96992ea1d360f6e07c3647bb258992b51c5c0e8b077903c3b23642ff01d7a0fa3c8f50e57075b01f381fef91b2c38c6209461f839dcc8628592073f99250c93e647a43a801f212f50e2ca1f1561c63104a39dcc86285920593839fc1d7c0fdb476db8b287db58718c4128c3f073b990c50b240e7f044b03aad7f6ae2ca1d4761c63104a39dcc8628592073f82f0c0e580eb7078303dfc1fec0fd771898fb2871301ce8c38c6209473b990c50b240e7f32362389c1c5c0e57072f81c99c6261c8a1cfe6465474701e001e0e0f0f31a5e44ab104b90c5164e0e7f0733991710fec0edc71a5e38e873f99164c6979142c38c6209473b990c50b240e7f07f301fa9c6263ebec412e4314593839fcc71c076c30e318825c8628592059398e3cc6643b4a1ffe61c63104a30fc1cee643142c9024f01c5e074603bb03bfc0f04078443c303bed2f58e2ca1de70e6a073b039cf216439dcc6261ee251da8e7f03a001d081cfc61c63104b902cc81e6414076583b701da48e8a03b6038a80e880762319938d2cc7e0e3ba31d08283f1d941ce8c8108e5f075e98d2f1c7c23bd09080e6232040e2bb104a24dc0a118fc2c4128c97046e18fd10a480a0f30c8838980800e209473b839acc7ea840607138395c1c648e4770cde08b8733638fb1f8238981ccc0712c6970e66038903a181cd628ed4315239fcc7c88636072d18e3cc75e1db2c4128c9731ef3793c1c4c073ac79f08ef7104a39dcc78663c8427118f55090863b01c8d61c6073b98f3d1d3c0f7a71458f72b0e3039dcc71e63af076923a28c6203b3ac38c0e77078d238cc1e2f8e9ec77463bc071983c5c0e900f1b71c7e3a582710389b1dbd8825192e0ab3bb2f63b131c798ebcc75c0e8a31a98ecfa5bf6094b107dbb1b1d6e3a4ad90e209b0e3039dc15240e7c47410399f18841d20c6243c7ac7438d4e0e78e209464bdd84b104a26ec09c41ec2074303a08c38c6209461f839dc1cce4a1d4983039f1c59e8ab331b018c3c39e439ac1cce0e86074118825187e0c97073b98db0c6f06383427162a4b1ba38825187e0c97073b81648bb2e0f1b6e403755015af7662c412e37445490164a9b6d8825c6e25b211f5561c63104a39dcc62658521f770e77055998d9d15246313c39d635d44dd813880e6ce209450781cf1c4128c9702c95e89b104a325cc6ae8a0f039e2164af27c39dcc6a60f1a5f64dc80b104a30fc192e0e7702c91862515ae5b290e6d093302920292c21e486624663a33290ca00ca606558334819b40d0a0329034e81ab60e6730e723a081d0c632f7103039ac1cee63120e790e7703b118c387675287426108e6b073b98a3cc4128c973191a2c681656073c6ac70e7db104a80c40e6ce209464b839dc0e78d5342ac70b63c1ce48e7d6b65221683e543d201cf70e73316501d001cfc0742073501c481ccc62097147226ec14b604e204e1813803d841308073b018a9c38c6209461f8325c260c2f32650ea1cd1bad056e4073ea1ce10b2862cb1e3c217501774101945f7037ed1bf88dfd46b1835980d680d7703740376c1c3e0d9f06df81bb01c3662cf4559829d85b4a0c6e463f98b4c0aa88ab205450634d082576e2c38c6209464b8216af2fd8825187e0c972b9b8e7a856ee216846e02cc8c5288a5a04e198a440e800e6a073f01c480e840e76073318825187e0c97315c1803b15358825187e0c970435849011ac48d6746b52358c0d680d6b06bb81ba01bb606ec037918a9515ba56a11cf562a3943b56a11e376209450798a6114ec0aa75fb302b8c156418d345eb81683109d8825187e0c972acb0e7a8389039a81ccd8a3e2032a63023750740073b039f80e846214455982b74c4786284458d02ccb120d8911c4fe60d02e262178039b4200911de862a70e318825192e0a130285028581e2e85e004370ee81ad78618c2b7a01ba11ba486ea46eb23ded1e948d6306b3035ac1adc0b1e06b1037881bf60de706c303698438650c70571845591e5c8f3e4b4481430137807ae56c2a185014562d890623b01f80c0806062b5690011104686500215033fc11d68933149f6209461f84c180e746209461f8325c26118026c4128a0f311781ce8c38c6209461f8325cbd348b1a059382c78c43e1cd2c41289330525843c90cc48cc743280329819b40d4f069d1887916340b1e098421ce8b29839f6c4128c972a2f0ee7d10b41308439d1760c39c58825b0a4f53ab53b8826c4128c3f06f30383cc79d8718c4128c3f064b82acc15bb7a6aae8c0712310228eda88e216db0ef5875d15240e87464f039fc1cd650b7449981268126c0524052583a081d0c073a0733039cc0e800e7730f2a1d081cd40e760733839f8c2ce90f242c7076b1198e8ca6aeed4a1d0984387181c4c0e67073e2edfc39b41001949050d21514143400980be4613050e6b073f83a1d1d04073a30e7387350b300b331d9d61c61cf90e86039e22ef81c4c0e67039a239de1cfc15c8c3548b1a059102c6c0b200b2307ff83a0d1cd6522f44998149014960e82039d039fc1cce131d464f186bc1f6e0e46c3590bbe07431457839a43b39a23a3ebac34e8c97052757458739839f8c30c85241476a3a18c3100e6b03a003a1d141e0e66c33304e2056be001a50e81ce80e240e2607410399c0e840e77c3210ab3b285618e456bdcdfb0c49650873d41780b6d89e43b6e10ab3c0170c3f0735d0b7b06ba24cc09340936049b8292c0e84610703a0039ac1ffe0e83473b039a8c2720e820733185991cfe1f2a0743038980e68873a0733839dc1d0e873c464f02ef8a1226e8ea2ea23ba11dc8e7f071301cd11d0c0712039d0399c1cee0e87447ea3278198c8cc743322328c194c06540346019481a26613b039e34424943a498e439b22acc177e4f0f45578a900bbd44b2a4ed5045591cf6ca4c4919231fc17be39890be90e6f85df142464c742b5c1ccc0e26073f81ce81cee0e82047721cd11d0c0712073383a1d11fa8c9e06632331d0cc88ca30653019500cb8068c06938344cc238073c42cd02efa8aec1001a270073645df93c3d9654c98e455982abc1cf6ca4c42d5029f00ad09232432002f7c17ba50c14447a20fc8f241d001ffe0e8347358399816d40e7b473b039a81d040e26073b823b91cfe0734474301c480e740e67047ea1989198c8cc7466535b580ca00ca30653032ac943a0d3e06a78349c1a740d5b05a10f2051cf4d357306e01cf17a9c594e1cfb05aa05a19740d24648c2380fd0e66074301d081cd45745461f81d03067d7f9492058231c1848ad70389039d8bfd2073a07358a3b51d044a1d170c18028dd1c39d8c11a0e7b5d5d81c48080088ee6e1e16874948e5b501cbc1821c757ace2926c0935a51a648650065b819881a1e0d170693035580d5c0aaf2d7204894c142dae5441f82d6a84cc100111dc8813422a020a811c48aee42d1166d8a6c408fd43122247ae19c3ffc1c7c0e9e077783dbc0f805c8b1f070712bfd30712c1130e3242715c2c873b18209476c353d1aa4865006530198ae40d817cc0c00e6b303883a08c0f00f1b6ea803ee93746eaf6c0e48add303981e39c0183c6ab9c8f53a0e75802612f40e820477a39dcc0d26065424217fe039242b5c0e740e260733dc80873396dc515ae073a2ffc1ba38559d77784dd8296c14a404e202700399c1cd60e7707131263915660e8230249287579165cdc039e22b74b9da873a073f97548737c2168c05607365e4595b58773abe3545d581cf11a6e869c469d2175015ba06500651832981a9e0d4e0356172050e745f9c073f980a918fe0c5e46058311dbfce1862a42c1cdac02ce014439e223bd16c612404359235a98e648d6606b581740173e0dee06fd01bc815c40e7d459715b9c58943b3979483b4e0e789240435931cc91acc070417cd3ba04599127b856d5a1d8735039d81cee5ff842840283c0e6c8e7f2ea9a38987d92dfe502f017fec936c0e8ab56905e004370399ed5a57a690ae45fe2473f97fbda42c1f2a2e15168743c741cf1bfca0e260733847d024817d9e791656d6bec70c4743095544835b36c691add5b3abfb45fdb439503acc0fb0de98290b0f229f64dce6854917eb90ba805e0080ca2ee81bf68dfd46ffa358c0d680d6e06c10362c0d6c0e26039b2f22cadac5d502fb197ec11cfe5fc12fe00734afdf5faa873ea2cb8bcfc23b9a36205aa2c332353d0b440b430328023f518bc86ae0519031fc1847737a757a0fcab9cd5c91471317d641cff7ea61fff7dba30a05f67446e01cd9791656d62fce17e751d5e8b2e270f259f8986d70e873ec23b9a3620b6602d102d0c11fa8c5e45190308ca4008ca6066701a881abe0c86420023ffc1cf6dd0d05ee947e4159605640623a4f308b4e0d4f43542354d1026865006518195019ac0d37081d234f419ba09660a9102df515cc094e04bea2e3d137c2f5aa3622dfc056e361991a3c8bab065351a9839b2f22cadac07344af4091343aba8cbe4328034dc1aac15220f4c0913d221c25e81cce08ef431537d1d167e18502ef517d351bfa86b403760ab284c522ac9482e8b83455d82e9855557d151cff6c6a11de862a6f8322cf030a05dea2f910a80caf045f334806226290e188d6305c1a1b30174c5f0c15555f1246b181c30241a8e0b43832a7291acc06b406cd037ccbe180aaa6f92223714ee42d8c211a16720c548b6306fda37f51ac606b406e3837d81c140e1b08060e62517f48c5f064785d342d441b301c141fe8126237c30bd3a62a210048a7705c1a208d12b4096e09895eff5dcb37c081cff5e0a1bfa86b4070da01caf5617b151bf68dfc46fea37f91ac60d66035a035ac1aee0d82036601b400dd006f80705037b81b160e1b0379026291316c9c96f4e2200911de8a77054d8208d12b4bcbd021517b6417f68562480622408221423bd0c54ded2459e8b29d7f7e0c8e17f5062a45b1839fc594ebfbf28c782b8817f4858c0647816713c4289de58cd5ebd46b181b300da0098b699b0256914ef6d5e1004deb7453b82e0d1046deb4797b0ac245c1b7acd1cff77aa1004898a44c5a4574174c05d2041bd6f986eda37711bba8d6306b301ad01bf60da206e90366c1316d33604ad22e0d14ee5e9915550aaa5499db57873fde9785d31156a5a3dc80af4683898bd2407365f64dd53839b217801cf88e672d8dde0284bd179490ba80e26bd115cfdb9b95e50480caff0c1bf68dfc46fea37fd1ac60d66035a035b80dac0e1f06f70386c0d6c0e670401218a91cf8de02442d04900154c0a9f039a375a0adc80e7d439c2b69418dc8c7f2f2f839b917b405100fb3ad1442e78842623af08ee44df0b7885bccbfb313c8a329808e488e3450f0331c1a042cac149f18502f2701cf1bae439ee15245b1a2f03375a0adc80e260401223bd1cf88a762f1721138113c04500757a3a5d0b280aa742a202e0d0c548dfb46fe237f51ac60d66035a037981c140dee070d8fcd2b75c18a9bc048e7d439c221680b2818ca6eba02a9d43d418d005eb839b9483605440806031b95bccbfb305c1aef509ace8c7f06530238d1bf88e6f4647034080d5808be06b3031791b3e0dbf06f70388c143c166b0adf8e72871301cd11cce3b981cf90a762ef421780aaa018502d8d02aa924fc920b053d816601d0e8734473ea39ed0b545dea2ef5839c90c285d736ec28a4cc39c4a1a6ecb41b412ec33de60e6cd22f6ef01713030a0120b039a375a073ec20090c5485d4080ca2ee87f860dfb46fe237f51bfe8d6306b301ad01adc06e8070f8367c1b7e0e1b035b176640e68dd5f2b72039f50e70859416d28155118dc8a8a063f8208d08245db844de8906d1cde8bda26af9f67a906176c12bd08c9f56f9070e50ca00d4f4ed7040044772fecc08e488e35ff9a22f80ca00c9f0331033f81026b4fa0423022fc1ce488fd451b830f03de88a034519a13484bb42cc88dd46e8ee7542b6ec27576391ac60dce03860152120180ba627bc9156836802629174c054846e7a35981bf80e1a0806116b82d55d81aec10e7b85995d6c856d5b5b846301850bafac07a1a9f407e0623a181880088650065f034a81a64520611c50bda481d5d700c490ada2e44d17486a7a19401a3e0d2654a756ab62bf163e82b7ab832aa825d5f4a91234dd1a7886500655832f81955464ebaba15e87ff70c9f4329232a90ca00ca606558353c0d580d3cab0b1f2ab8555c2ab9cd3c8b2b6b5d47869921a690ca00ca6069b835581aa451a94a911e98847722d98168405a205a19737011fa873c4517974341cfadd2d46ab2355d0d58d1ff43280328c194c068e16f0233a8a352a62505ef02e6c4d7410011ffe0c5e6e87218400c240c220320039c9a3528ca60667033ac1a240d1a068f02abc15b8a625056b2b0f5135c884704ad901c1499e0d07439a2f2910ca015e87f950fffba130fff28d883179184652004653034781abe0adc45ef8c8687ff82ed9a3c205ca0623a2b9c2c14327d0ca48caa5e4581940194c0cab06a50353c0d580d3c0a910b7c81894862456d32bdc873f81ce8a45e8c3f074316a751567738e1c4c0e82b9c70a0fa42d5cdd45078399c943a5c800e6d4b4158cb0e67b9b74a48586f5cbe44dd82968138604e02e64b2875b9120e7b5e741724ca2e81522062521891b92a5c942a610e7da50ea39ed0e688e6e4737b722479d015e80a910da985bc49e26b91edc8002ea018a90e6c8e7b6e448f3a0b92651740625218910e78dc942e4a8ff0c20328e7d473e237ed1bfa859406b181ad01c140e1f070d8fc2c0e68d6e40af40da980e70be2656d2826f448368c6e4737a2f680be417f2a674eaf60b555e621a9eb8591aa507120735839dc1c4c0e67039d5c8aadb88f17873fdc7f864fa1949195486500653032ac1a640d4fb873069a56c3097ab6b95c74073f039d8b8ea0e6a073301cd90e78da9325242bd784bd5c348549170d81cec0e7e073317154b8785c64039a239f172f03ab5073501cd9516856d63abb0e7a456e86140b87407364735039f51cf8cc546aa08eb65a3622b450653147468dc570f0b8948b320ade846e87a9c0556623e8a2d88a642b7430a0ee820e6c8e6a039a2f5381cf498500905839f569e04c546aa0832980ca428b47c690ab30735585285974d6c8356034f02a45674e12f40e7e07335b4e86838345c1a8c58500543102150b5815a21ce60712b6e3085a07ff9707917f80c5a062d839780e600ebe07fb83fe909c56dc61ffe5be0426116fa0b8188e3b071e81d381efc0f8243e1017805ada87b846ffb28c81adc350d1d950fff073b16ff01ff60e5b039703aec0f080fea07f981fe8b7fc91f44800bfc587ff96e583ed41780b7ec887307178394c0e596e420e245bf043a303ac81d6e075cb7195bec43c301fd81fed6e2248885b7145e181e0adbac2c680b240b27059116e652ffa17c142f0181787ff96ec0b76c5bd843a703e090f8404e2b7975bd243a301d401d640eb72c290ea7873b12874b7968ff603c301fd8b0a43f0e1ce604004477239d8b784880e047e03958b0a4391eb776dbbc45e181e081fcc58521f7f0e7eb6e30fff03c203fa81fe658520fc10e2f071e839081ca6072c2c290724855981ce8b7308592059382c88b73284e22dcd96e8cb742bbf944370e469dfda21b83a9418a9b7388bca07d9a82bc3b6439fedcd550f076e56c6d018d5709fdc41c48b72aa3b6b6b23f3a09c45b860739891101c4d6e3a1c8cdb591c970e860733db71adc416dc50ea4db591d550fb76dac87e885e1839680eb8078207bf01f381fcc5b7846b12358c1c141e82456e96dc87d9c47d03b54509e0ed905e007d9a1648b6b21f9a0e756d720a0c050407a5357e43d7420090a0c050407a521eb93d0c53364368236891ac60d6606df036ecb1c2896b023409fe873fdb4e828402a4ad524f3a05b1f6992100486cc06ed8158115848bda041b895a868fb2db0348439d8b6528b1a03a016d18b2e45a88461f9dd382f016cf5b1308c3f058f02c882f588efd6ca40efba917a30fc192e0b27058f02c884062db344437130689832f514b6565b2d2b4f83eedb2903ef21fc4d78d1fb70add223ed1a4ad5501d08a58e522f461f839a80e805b204559d852ad6796c3cb632873c473d247d13ae516c21cf4db0f2d87214200a0c05040f09a3b390ec88addb55d05e0b537073c439a2f53830a00e7b6564938a49b023ce82d71aeaf51a64869a432803298196e066206878345c1a4c0d5606a902abcb5c812252d7701ce11154532c430402bb9b38aeff211dcdae60737b3a980b4408fd45ad02d0c93655aaaba1d5dc0200416aad5b423b91cf88adf0905829d81cfa8aaa5d6b216a814f60ca61cb882db90d280d3242c122c190ca00c2304611193873d36a0115ba05e0043711cacb29c18501dd0039f51cf88e7b5d6b2eb659c5205aa0653034c90d280d520328032dc1a2e0d562d5a161991686f3560a0c0504039c326411ce4daababf31e862afcab6552ec21b421524074203a016a8cb5108c97b5355a93a1855a9c296396a78a16e57f20fc50e6a2c290e7a8559da8083a101cf11cd45a94685096a4d0a101da2a1841cd2193e8652465521940194c0cab06990353c0d580d3c16c7d9d3ac4c142dc1ffa51df4ee983b7576ded9749671596f296396931148e522f461f880c40e845a551e8d01cf11cd42d8f2d34a1cf1b49ada672d2d15e841cfa8e7b473934cbad2441cf1b4bc885a0ed5369895204f3a0a143697e1cf6cb861e740f495e9056935b4b407386cd28e7d859595e107a8a17d12863974196b6a37fd1adc06b60ed501cf11cd459e42d0f0e7cacb9966a00e840e6ab48f06140c49522f461f81cf11cdcda37442d076a90d6c8d6e06ff8b5b453d88e7b65c30f4687a4b5e16100488ef6d08a15c8b43ead6d46fda37f11bfa8dff46b1835980d680d6e06c101b401b7e0d8b035b168790a0c0504039c366d0739568541cf6bce829970eaf55b1e0d324625218910ca166da0a0c0504039c36700739439f1b3c85a0a4283014100e70d9e61ce559d22cf7839c9aa6859fd039c239ed79d02d8f0312218501cfa8b2b9427050c16a72b5b05b1e9df8069ba1a711a74865006518329819fe0d2f035659b59b44b67980e70d9e8073eaeb59a6b3669616563d452d131e862cea585482ea0b5b56a208b2b073eaeb59194c0d522cec01891b34a0614b3ad0506028201ce1b0a839ca1656f67aa34a312a1a9e86a846a92194019460ca60331034b81aac0d2b068101a688dc6d4aa17240b9302e50311d181643be3d0c561f4b452234c0da08d6303620421ca9ea8c3d17070c0eadcb46e3149f586344698b199116c08b30411a242d12d60a3622e6a261909d8788617b4522f6cd0073c9d6b232981aa4062468f18c4a83a1039a8b31685d416b6a37ed1bfa8dff46b181ad01adc06d0036b036a80d6c1daa2cbd01ce10a0c0e7b699759809dc581ce10a0c5984442d076a97a68b83a1cf6d32e1e740b63ca6580c4a4312239f1a3c657841cfb09521c3921440130c84c844d79e21a8508fd2858d080c4a16e575aa3bf0c93064f040310e188e1b46b181ad00da00d6706fe876a85ada29de28641431c1314898b44ad825182d12172d0ba09655d1634d4821cd4073c4737a39b90e708e874739214180a18f2e6165c594ba4353f0b4920298c088faa9020bc0086e0bcd8d440ad7897d1a737594042845745ac7ba39ac1ffe59312c93228481c780e9b03bb03db81efa0f8347c31649ca16e1f121ffe0873038a038bc1c7a0e42072981cb90e605217461fd6c09476b48bd187e0a0f0283014100b240b222c5b16401b2185918459d01f32c8356444b20c8e5203ac03bfc1ef80feeaeef0720074f81de00f6c07d2aeef0896071381d180e9c0eb2075f5777aadfa395c1d6c078207bf03f9ac6bc5ea82f5819711fda83b281db75dde8e5290195fe1d7948200223b91ffe58ea42040204808f808fa074583ae91d785852285b87609222163390ad858d1461f8392c1df40f7707e558df8411a12a949ed4c840ef858db2c6b076885bf8395c0eb807ce07fbd6ed875515de81f1e0f8e28d3d69f9476a39aca16e3f4ab14a57454507814181cd40fff073982d08b16c585245fe01cc01d7c0f0e07c301f481fdc0ff707fd23c991f6c8fdb476db629c3d643ffc14be0e4203a803bc81edc0f9703e703e7d1f460f8a43b321e311e9687c84271021bac29c2a48b0d0589e4507962511dd60f6bb09d0fff2c4c161391de40f9f685b8fa787ff824f00f08d0b70f110fff061f814180a081e74442d02d08b0fa584e449e038bc0e8c077603bc03bfc0f04078443c303b0d1dbc8efb4773361b83ba43ffc14be0e4203a803bc81edc0f9703e703e7d1f46076643e421e311ebc8f4b427115e85ad028b2b23928295e9b7c2dec16f9613a189486244605bcab85b19587d5ada8dfb46fea37fd1ac606b406b7036080df00d8b035b02cd8210f0d72af4285e0abf507120733577785c90172856942a480e2458126c0f1607d141e0bb2073981001b0408bfd0300031681d7805b802dd07f1d1684247d06a7a1aa11aa686aa43280328c0ca80cab064f832ec19a6067a03430330c94901f70054d21531168e05360409a22b808482ba644bfa1488137ca99248894762b02d606e1ddc0780078751d787ff83fe81d740f8207f551dcabbc95de0a16e0f87a3bb0fff2bef960311ddc0f82685b8f87840123ffcafe684a004a103a2c1dde0780078103c1c1e148f0e078783c491dbec7081b6282efc09c4519745a103bf116660762659c3b249476b5de4a16e577803b015db9aa964c544f19232981a648690034a019400cc40d17047723f490b540a7caefd0400447723ffc187e578e444b0225c0898089a044d811f011f40714074583a6c1d3e0758075b03ae91d780ebd0747a2d0809c40eab6bd703ab9af2c8b2b1b46ad44010b42d6d2bc205f443fe0b28904c52f6781d2489460b4481d2912b60e96428601d311456050695b50aff0f1d147503c802d8f2bcb35e6d0a0c0504074b21d31af42885a6d7b56816b0fa14b814a60a570f10ad6da8e823129af243fff4b658b6e83a2214226c7c294c14ae7886184c058005bea29ac549c1d0abc3d5e102fa2098a44c5af678a18eee3e1cfc0e73aeef2d8f7a410b2b2babb5079707143210da0976196810b42056f816096f222c1a0ad83f3ea16e1fe2a16e3ff6192f5ceeae94af32471301cd1965450d2a1af0842041f0568873383ffcae8c575d477783c081e0e0f0a478783bf91e24c708076fa1d89177e04e20597d19787ff83a0d1cff5d5a0b20352047eead4416b6d28740e740e820743a3278ae9c0f272ba50f1f85df83a18a32ed749688451258769a2ccc16843f4e126e0e6b2917a8ed9944a1b411b468d63035a035880e0c3fbf20550c3f2b600a3b51cd60e672b94a13881c4c07364507839dc0e740e7f2b5084c200e68d6e42b6c0e7bab93a1422b9355c8c0e688e26074156c5846e024dcad980e7f05a1038980e740e822b8c35b903746ff920e6cd6fa073da15b02b24d19b0f0187a681a648d33473b83a180e78865006518198819dc0d560357019e8add0073845a1039f18108c0744806221681c3690917f7f05e00e79080246b101c001046896e174f06e846eb2358c1adc0d6206fd8369a99b41420ad421db218dc900c08748bfaab66d0c5858b212585b14302d6ff4ffb52bd08c9f4329232a90ca00ca606558353c0d580d3c0a912da882b602d09ff0c331d19948ca60655948015c2cd1a946ad9e9686ff9019a02808ee856d95b1ea9b554d52de42d6d2d1b09371b62cb388735839dc1cce073a073fd69f8735839dc260c8e7fad5f56b742970a2ec51849762246f16a0098621ba10dd48d6306b5835881b0d356a1cce0e26ad59053ca43f073aad43045c08ed080246fda37fd1ac60d6e036801ad81314ca26131708dc0741156590a480a0f028301410ac8c8a92056d81648aa6c9e031b6282168943a2d8f1476a1cd9ace80b42074315a110a5c0a57073ea1ce11cf88b2ba6df0e72439c239f108b8567c16b69587d165757ce11de862a46fda37f5ab068d63035a0306cf4842bfcaa963ad64f1d032980d2006942b2a81fa016c60f4f47393587d5ada8dfb46fea37fd1ac606b406b7036080df00d8b035b0421c8af28b3642b90117015be565111cf0a7c2b29342d4549d00155cb41001100488be02340208d08240813442102a4d0b088a6b4f2555ec457f950f851daca1d039b23a1811de862a45b1957f81e9c87b06b0fab5b51bf68dfd46ffa358c0d680d6e06c10371c0df00d8b070d81ad8210e435c480602cd908b808e76ac1a23381836090b463722888f214200911de8b630f4305a292d1a06d046d12368d0da48d6306b301ad01ad60d620362036d80e180dbb06e501be87f7e108721ae22cd908b808e74467011a0121688234511012a9ff2c17800e708b42073e22cca509c20091314898b6506a25ac0954400a8af24a0d436821b491ac60d6b06c350bf87ff950f8abb80ffb03f821f690f248f5747b3a234c165c17d129ce85e4c7f8a548f76e755d147f1a3edd1e4e8f6a446981780165c04e20be885e4d6c6d28740e6c873c42f0039f5165c17d129ce82629a6ce908746c5a1ad01ace2a03a6c90fff03ed221b83c942c68163c0b2207ff9565cab5c8ffb47f1a3edd1e4e8f6a47ad23f712fa204e202f005f608fcc80c5943a559f6ad303c7d2fa2539d0bcdd3a182f00f514ab42979b0be8d3a187a92f678a00c3ffc0fe08fda43c923d5d2fa2539d0bec5336aa1ea031aa9c84a28aae28adb073eb552cab1090f243312331d0ca00ca606a7834eaac34780c3d342d8f03122fffc6254200911de8dfb46fea37fd1ac606b406b7036081b740d8b035b0239d119c04680485a208d09547ae21cfa8b42170c1552caaa455650f4d0eb59194c0690034a034feaad443c90cc48cc64663a194019460ca6069f0353c1a4e0690056f900141ffe0624603f02ed90b9411ab0b055541087955438599056f46a2028665e0128bb86ab2356d0ca00cab06990332821e478ca1686317a568a1522a3810cc746652329819560d3a170b348011ab6fffe15fe544507435528856dd4e5846988eb83312331d199486500653032ac1a9e0d3a06ad8b63c1894d1c70c4954d8456d9539510b4550944998292c21e486624663a3329a27006500653032ac1a9e0d3a06ad8b63c1894862456d89471c943a0b421476a1cd91cf88b2b1a8805f469b3c3ffca1660b420f0187a685b1e4a1c07ff83a0d0e6c8e7c45958d4402fa22d6d1ecf045590e70968916a70e728401223bd3d0c168d0473a22cc116c168a43682358c1ac406c40411a242d12d60a3649a554e108790f3793c06b63e0cc48cc74328032981a140652069d0788c5b1edb92a91c89bb052d02948a98a885a07ff81cf110dc07364741abcc95bcc8ca6066381a680d5810f20dd1aacbaa4781cd9374752ee1ffe54990bcd94e740e788e834f3f8e7c840123ffc1684549a48792331d19948ca60655834e85c2cd20046ad9471ca932179b29ce81cf11d068e7c4739240642fb051ca5fb30234c1b048aab46b1814f01b7c08235fb40b83aa4c22cb9e58c3ffca73a073c4741a1cd91cf890190270138ad59ac3ffe50dc1cf1165c5475443705f442f36539d1fe283ffc1d068e7b4dd1951e02b24cac90699219400cc40d2605a1039f17ba8fc2e1266521a69cd9d7087ff9516924808d6246b3a358c0d680d8206e38362c1c361087039b23a0d20180e7b4dd182d081cf8d40c039c3517121e48cc756a43b9ca8f3946e0ac954e741ffe0e83480c82d081cf8d32a4ae214b5408b8520d28e52fea11b0686c242880288c1acc06b4070301c1a9b5c2c680b240b2229d3a2168a79e543a039e221b839b43edd10dc3c9e12f454041476a3a18263a873c443384901238c0d6243592359d1ad486b646b1835980d680d6b06b7036081b8e0e0a06df8362c1c3606dc06ff8421c2018540c039c35049132443d7290a239c921e48cc746530194a908439b95bcc8ca606638340821e5502608b818dc42943fa8839c311ec969e902a051553ac84df026f40c548fff098ea1cf11d068e860737a39b910d60867092024718a4248d6243592359d0d6c8a9e06b1835980d680d6e036601b581b8e07020705035f01b660dee06c58386c1bfe1087080614f44a7b085280513031b90be418d717ed062a452f228e818dcc45642f6012b1008411700a20fd5213760a5a05290295851da84e204e1813800e788e860435849011ac486b246b3a35a91ac60d66035a035ac1aee0d8e06df8362c0db80887039b24c751cdcade646530331c21e453ac422e1db582720ef71668888d3061e850087ff85f442f36539129ce83a0da73484e2079394e2078d437f5237142e6a72460de263a8736439e23a18237405e00c1bafc2d116ef6e212f40e8602da14e1d14b450b907ff83a0d0e78901927295374285c94d6c1cf88fff0bec06e8c1d06900c039e24064a6548e7b422e0fea10a20241b29780554c737c294c1ffe0e83473e34db839e41171f7fd487a96ad4774a6d03eea1706862a4b618c6e856d50a396b694d8c131496890f49533553bd0c0e060582df518bcadfe05ef01461b6c41c312768437e194c0d3a5b1f0400449b0149021e486624663a33290ca00ca6065581a081a140d2a06a7819481a740d5b16c7818911894bd20570002df518440b9a062f22a4d1816082a0a750c0e0605834c90ca0b7fa7f8aedce1ac4979346b182348119e0d820871847686a7af48c6a94182048a0eaf615240e820c2894b54a59215c41e9b8906c37474c7e1ee6856c1eed0e73073f14bc41d0e8e7b473d239a80e840e76039c21cd91cde87400389039981cdc8c97028301430128e15c5449b0148021e4866246632331d1994865006518329819560cda06af034e81ab60b460a910317980de097d56d8a2f7c190c84ae0310310a8bcd8200923743f0b68e5261991b04840a0545023481ac652e2429402e0d17c67c062f360aab45c1a2f8ca394986443612358c0d6818834f8322d3808b4da5a0a5c108748dd056f47e1686c449d9261991ac60a8a0469110a4555d4b18a4a14a72192f48be1004862a420502a2811a4524a285c94ac90a5805280513149d1211851ca46372360916bc0d6305c1a3888913d433c211851ca4ae21486914bcc39a06c12360d1ac60d6605c1a369c0dc406f60380036681b5c04c816ba949c50ba42c5ea48452981a83949d6945c18a90a500a26293a24230a3948c6e44678360916bc0d6306bd83649dc2423bd23745278447f0233ca4fe853c045b823a91b0c8d6b0375108e84012208d1ac48d6746b181ad03ff45bf6100497d829358823a1cd521a8477a1448276c242e0c548b8342560151009a085eca4a508ef4315214f0a4a28d630362036781b4e070003860242d097404c80806021fc170685440a0502aad20308dd246b3036b87d4e95bb02fa18128374108e9476b48b9151408d2074103a18a48450b90bcd82aada4828b83428e01120c3cd42e480cd48fd1ac7489a11de86c406d901bd80df80dfb038001c3012168b8348060144817c609722912afcc8c25d42dc743c3a181d040fff29132358c1bf60e83480c97ef86c151ca831521c3020180c6e42f60413c5fb422dc57e440657f861e21452bd0b98bcd942e420324c32a16e1cca79164a4896b9437f223dd1c584338471a8e0c33701a74152251c30b2b21190d37469e2194019560caa0af42cc58477215d80910406f05a5215b05b7434ea8d9c35590d58865006530353c1a7546ca181c0ae728f9a32980d283502a35308ee46638357c75ac88fd45190321917ba056405bea1609795a1a720ad82e144ac9240d5b70c303c0c0c0c260611a64a87ff947203ed47ae68ec5475ca1668fff28d30e5ba8ea873c871703a2e859c1c4a8e94353d3c70354a1ccd42ce7ffeb85a0c488d4f4328034981aac1e33160f0b2b09db50b4a85b87dc861381849ffed47092480ae0e1cdd51ba1cfb0b3287071e9a170a278c90c488d3248753fff85970a44d4de434c90d3486500653034dc1aa415220c490d56435621940194c0d4f069d146a52a44b5da1a743c7d5c2d056c1c9550b71cc73fc40c49080255200a9149ef211f405572155913148a77525f0cb24659a1940194cdb6a187e516628b99464a8b2457a1f1a54619a30e0e6ba315062a43830386c17f4a9a717f7298807130399d527545a0401439aca16e849a049b014901496512d439e239980e240e730477239a81cfc074003a1039d8a27023f69490aa961cd6516368af145b4a2608e67a24b05722884144ac1cce0e2663450532053349d5856b945881cd61308a16f08dc289414565152545761cd71ec67a9c8e6b073b82d0a784c39aca16e85240525944b53b58073c438901d081cec0e7d4733023b9a2920e73059d90f2833123319198e865006518329819b40d0a0346019481a740e6a2524144715a4e8bc605e3ca4c83312331d0ca00ca6066d034280ca40d3aa23945a442c7016407e9c399c1c4d44a60f94858e1f170e77a10951080733839aca16e8933049b81490149607344597838981cef446a94901f2a565550bd0739839a80e240e66073f039d80e788e7c487921640198e8ca60329144240e6c8bbf9e1f4a485a830b2a0735942dd1266049a049b024dc0a480a4b073383898a1f20734473b8d0d839b425e80e68d0d74549039d80e240e66286aa1989198e86500653033680ca40d3a28708fa201cd4074003a114340a1a4073868648e6e8401214c80a68077807cf01f48a1a050d203d3342c43cc439dca17a1cf211dc8e7e073988fd83291292166452921880c371d1b948d63035a01b100d8542d20a2119421385431a137eca262460262a141641c10904c266a59c4a3282d5029f0585435880d890d728b06c57a46ffb15f01bf693b421970c9e073bd09f85350adf8bee08ef9b62929225c7c30680a20045c057e237991bce8deb46b1835981adc0db603720384c1b7acdee96b6ca48464faf39832943a0a84ed28c87d9d359515240bbe073fd09894f908e28743139d01ccc0712073f039cc1cd5424215bb420e9fec506b03a0141dca112073a07135086874521d2110dd39ea0e68859a2787873682cd11ce0a0fe12409dcf0d62435b244301ac60d6e2399238481bfe410a0e744f0a4713141c41cce5065a0d909bb04e18bcc90e840e769253449a0e6908dc0e45140810e740742283222d09ea741d001c4c0e67073b14165141c120e039b32639548011f49ee724630eb2075bc1cfaaa1915092eb65197c8cbf43302194019460ca603310332c19ac0d3706ab01ab8196c0d1e281d048380e6cae18073d2a900772c11f4073733f6e4d5c100111dc8fff05a102b719fd08b4302d102b2815960c5e447ea28c86db08c2a1e55222381116061605bea2b981026896604a7090b96f1221fa1cfa874203a00399c0e74500a4271140581c4c47e39b050ad71ea7238981cf8bfef0cf3816606c0cb5290b99839c94f590ca6731607366801039d86a7a4fff456b90291ea7426ec13860e769ba30e7627fc239390b302a2d071b226fa460d1f8c634439f210b44f11456b93c6511b8073a07130399c9fd447e3073e339ecdd1cee909fce39f69e9023ba1cf6856c02d513f1913760a3f27ed839d80e6ca8b467af22b2a7e84a2ec3746cf791dcb039b913780e6f5944a75e41bf6912777af08ee46512194919460ca603330331c0b4408fd44611664847726e8d0e800e7603a113eed2bd0cf5e46512194915953d36100488ee490701cd954803b96073733dcc9ef2115644c5b3e489f3a8478046113e8d0ca00cbe27bba2389107a08aa0411a12a839c419882e32cf04028b039bd12ce39ca9f2e4f460737a48c965128c7f731308ee4904a356d19560cca59630400441f13e089ee28a420523048252e1c0d5646ada204d0ca00cab0413832f819953b6a080088024461022389eee8e6f4328012d0193ea4d60da0976272d104004659032f89d1a10ca140e0a0b9321040067afa1989198e86500653032c8197c0cf3067f819e008648414091932d1818fe07385cc4a9e6965888ee8477257a1141c0c9f4651219490ca00ca30653032f81a4e0cc702d1023f5118408e242ba0b068651832980ccc0cc70356016883e7eb0f6080088ee45a1816889e6808fd4919233190a300bdf06518b40519ae0cea030b030a8135c8420096504004461028bc124c866646672333d0cd08ca30653019501956068806ab819b00cec0d1b035802abc18bcbca545ef82108150609ae46432185825941ce80e68859a14972399c1c4c1ba3452d4ee6873b01d0a7874138a54c53bd99e0a073a05a1139e01cce0e26073e30e7c39a42d0a780c23b911fa8a2f5a0b073a03a0072286d8a15e809070399c1c4c0e7c439b216620484f5380e744e836771a2968241c8e26073ea399c0e800e7a458d9291c2bd0073442cd0a4505394205d9cfd074024dba237016464a47145a2a2ec1c4c0e679db108ee45254eaf83a00e5e0948e0e7a4200223b9772c0e6e473ea1cd11cf685aa1cb893a3075ac8b6e4653034c91a668d36433c033d80d2806500651832ac196e0cdf06878345c1a8c0ce6068182abc9d5c8a4704de13a489d00081344138168a001410019d48cea60569a15a117b80bde04214e96847722239658c1001131c4e9b441f13a4910268a4304130105026542b4d0ad0ce8005ee02a0c17f4add8150692d1839c41001107c088f4409a2308104e238a0800864a05210292824128d574651819986a5e48ca1cf48e7c42cc4a0f82002210a5b84a44c3b3c10470bf53bab24fd074842714e7782cd447f83a423a290b352a4615fe0596039d1366912f44e2a44dd82968138604e01dd49394115ae4e5d442d039cc1ccc07120735039d80e840740073f4dd182ab26e8d0a88130d46fda37f11ac60d66070901c1018a48c3305f3473687130399c88de0e730735039d80e8407120733039b90e800e7e039a3248d2bd08c9f4329239ed0ca00ca606990331c0d582a8e6139839e91cd40e7603a1039bd1cdc8740039a3248d10b43fec4987a598c73dc39aa713c34f970b234fe1cec4d680713039980e840e7e270e8399c7a6e1cd227c63a2a11b80a0e0733839cc0e800e7a438906e8c9c1e885a1ff62a4b99428bbb463f11d7042b9042948656cd440883055ac63068e124709a1c292774344e073da358c1acc06b406d3836c81b6c0dbe037b038880d780dbb0388037289b904dca452102918241296b906ab2355d0d588d5a43280328c194c0654065f033cc19d40678069d0338c9ba289920263137480e70b4ea04e3839c933cc433f05bea39bd17bc095f13550c1a9ba149291cdd051026d30168016ce414166d508e3a07fa264a0e1420090c548a3f04de8906d1cdeb2c445298295c9b5e073866d3030681046cdb3462f85af881348bf64b7aa266cf5c418a982828c6e4ba6c0fe84e590cfc1ce4cd5e05a3413d86198cb1c117c4da414bd08bb04ab3bbc8401223bd10468a8a058ba24a81706890b5fb401228bcf439a89b2e84e29b270e8f079301e300f21361e9ad04d8d073b0399a6c441d516c18238a0e600ebe07e13022016843f6e1cfd36161e2c0f239b070740073981c4a6be4399e4ba4348d0d2486500651834cddb8d35e11cce0e2605a1492ea6b5226ec138604e21dd483c4d0e900f1b4719928c515ba085a0986a4005deed35a073d475be0f5c2b75526c2b7414ecef4a96f04c81458d134bc1ccc0e679abb18ab0c550b478683073a0743039fe6aac200908ec88eb445b82348411d35181c4c4d480793038c81e2c0f23078d23c79164c0ec665e0a2169a21c2efc9530773a1c4c4d3d3b9d070c470da358c0d680e1206fe8471e195c1d080e78858e269a92ee01ce607400389344385298295c3c4211c71a330d1d47e9c100111dc89bb052d0294814ac09c30271013809a108408040902258112e089a038a03a6c0eb0075a075e03af41d468eab4747a3a490b1c0b26267283ab90e88be88232803a590a180a0a04a3827495a68ac5e19e707422672039f80e78858e0593039fc1ce60e67266681c48241ccce503a0133a499148e7625b1238bc1df68efd6195afa201c24c65006b183b991b6c0dbe05050139264841dd81edc0ecb63dc8f2e839d4bb882ea017701cce073c42c702c981cfe0e7e26669334c99a8ccd5266932ee11c7d330e1c7b330e1c67330e10e7330e0e804cc3471783908925238da0c548c6a072f81e180f840fa307fb03c9d1e74cbb8925308ee48e3a37ed1bf88dfe46b1835981ad60d7306c101b301b740e1206df81b70994888fb071e039580e4c8e3247152393d0e348e3766428fa347d36071c59c385b0471d41ce8990a4c8a4739932681e3c87c8077d83f5c8f723cce22fab98a23aa81390241cb3ee1695932401cec47b95e650efd4771a3b990ee0b43f0b60877483b303b5c1d860ec6476548ee842d12ee01e3c91ba1d8d4be7261e22168241c0e86073301ce898c28b3a072901ca81d660eff07be03e5c1fce0fee03ec23f591e448bbf25a39319c96700ed645999736832932e18194c3af4035612c047ef45a700e8424441f64931140e2407366629a237098aa350307273cbea5f5075683564b018739839f10e7887401b68239a80e68cb38432932e18194c3beb035612c0473ec10010a600a62071f83dac1f360b7205bb12ba47c541cf1080088ee65faa2258112e044c044d011f011f40714074d81d600eb40ebc075e823c81d568e8f45df813883e5435eb03a2211c1197c8cbf43302194019460ca606ab034ac0d34120905b732fd81d5c8b2a0852855ac865693ba18d12ca3c1c248e134385238591ac60d66035a035ac1b6c06f60386038881b76071006e501b480ea8b6a859360e34416948e964639031d81416ae520b541d520e840712073f87ca894643b7e039d01cd9177e0e860733cbe98599ca9187130f2f839a41d001ce64bd4459d039480eb00eff07cb83fb80fb0cbdb25ad8fcaa52432d1c193e865243280329879c83f2a1cd43ec925e1a38f01d360f6e07be83e181ee4cbc925ad8f77a5242327d0ca4865006530f3907bbc399c97801cf296f2c56e11dccbaf44dd8296813864bb825d9a23dd5ebc216810c60e86073e2389a5bec39d80e840712073f4b63a5ca92e5110b40863071303a181cec0742073301c4894908c9f432921940194c0d32066381ab04888120915658eb581cf88734559b32caa5bcd2e2c1ccc4b91472f2bd78389039da5ae4b8095592052615143cde873b01d081ccc071225242327d0ca486500653034c8198e06ac12222fe8856d0f77839a22ccc2d60917d238f11ba238f0e8625ad22efc1ce60742073301c480e812da2107e056a458522e5cf2441940194c0d320663ab61839b32d950b201cf248884b610e790e6a2494af32873b039a896b8ca484f954a47873da2b69552d2d2909c4073c42c8039cc1ccc07420389039f80e801f2a969d0a0a598d4a470735039d89492edf6956c8b1a073fcb42856d0fca82860282c115436d7149f4b3b0e790bdc190d06d046d1a358c0d680dfb246d1f2a039d0399e59bce0cc200438989652071203a0091101cec0e66073501d080e6ccb2b65604a488739abd695b38734a567aee301cfc4b0645bd82ff817fe062c062d839781d7805ba062b83f891f9e88ee47ff816a814f82b964693a1a5119460ca6066301a201a3406a405a102abc0b44110d42b4223f5111c17c295c40740073981c4816852c022412eb5a11dc8e7d473b039ed14f805aa1cb892a311a64865006878345c1a4c0d560557844350ad085a205a1823f518bc891e03200b0a87c723ffc7a4a0a9342ed234f97a4634fe080088ee42260226c08f8075a075732b603aa427492e4213ea14f805aa0583234991a4e86500651834c81aaec9be48880742255fa1c481ccc4ac70e690d1f5e7306908218010b81cec040047350204d0e800e73948f07344200223b9956e88970226011f00eb52a8e0e24ebde48883ec903a112a6911b80b23073301d000e240e732523810019548873c4218010b81cec0e6a10273b5f0e790470465f219810ca00ca606ab01a682412326e0ea90e66254bca549a2eca80a5472399c1cfe0e26039d0d17439a423bd120c090794fb0e7f039d4a819d5eaaa390c940d5746ad2328c0ca8068c06938351c1a27298694fb29ce7a8611566537098b874524f8d7a860d8246c3a45591ac60d6e06fd8385d943c1cd17a86115644c5a38981004bd451943a38491c2e8d6306b7035880d880d870843811d9941c23ae11dc8fff053e016a816840aaf0919244350ad0891e044702c29172e17c2947a885a252281c481cec0e73039e21d02525c29f0886d291c1cd407365700840083292ab1dd5ac16401636352247b901d481c8c07d81a898faea51aa16401ee4075203ec03ec80f7007228f65071207398e1c039e42c99dbac2a489424ca2d07414a2987ff85a6c0f2885e01ff90e77073583a1a512412a80968208e1cfe0fff25102b3ec741c3a1d0e744a1a47ff81cd909c43a0e51da8add073381cd91c4c36063ae747b0261f11ba7b3d0e874b4d92831476ceeac905410a88afc5a244c5420090c548c9e24eb21280128404a2077783c081e0e0f0f076fa1388130e86d046d12368d0da48d6306b301ad01ad60dbe0386038180e0c0e1605fda2fe993ba8bd7063723228191e0c5244ff82c680b2c059802cd03ba91dfc8efc43b12281c6a7a1d6492dd062a477ba2f6d18f40c5342cc02d0877e439de4e5418a9154e86e846e9a1ba91ac606b406b581c300e0c0e16524b0e82938b080242ab22ab95266b5de1d0c08ef64d592701121526ca241c073a24dd239fc936e886e0e69074807910ee6c763526cd4974907523e8886e1d15059a0e6908ef4242038ad1c66859a0271021b949742370931a8a0b0503839fc1cce0e26090701cd9933e360624c98e7c87a521eb9933291f446b12358d8b64a2ec23f28da3435a036581b9447c6931cc5b008fa01ce1772e39ca168439ea92f8872a075983c8909c449854591875be4c24ee647eb475909300859624b70fde94c4047d092dc49221fbd0e67249f01ce892820e260907125c80e6ca92e54c411f482cb11f8d3ac80e7d4200223b91ffe2a191d6caa81c54248b42065f232fd0cc086500651832980cc40ccb0693034dc1aac0d3d06810347815b885aa05a18168818bc88fd44610b2c0587a8a4f4e0882b2c15940813521022c1918540ae7057302df5129e1fe144c9a42e858d02c8c163f24be14840a460904a5c381aac8d5b4328032ac197c0cca1f1a124a916340b23039d038981cfa8736473e2138a0444483a2d7c25e88f72073a24922b3ed476c3a1d1cff247677523bdd07e523ef50ad907ae1cce47f92460aa3b5922e0e8291dd08024477a18a90b800b82060181808180c0e62076e2313d141c429e059182c7c91e20e124709a3edd1fb88fe347ad2358c1acc0bbe06b101b100dec0de72479a22ec117408234485a2a2811ac2c5a15f8853c5d9d09cb02861230e194523081cd61dba0ebd01cf10e688b23058f839dc1cf8bbab0713039f584e6432b473d238491c268d6306b301b101b6c0dbe06fd81af01b1e0d9a06dd923286344930c58838294814ac0738460d4868873db231c16cf03fe14b40a560270017e0979c251e25dc2ef8ee741cd1141c429e2435a2908148c1209580e075bc6a7a16b90b87035591aae86ac46ad2356d0ca00ca306530195019560cba065f019c8598a8cfa033c034e819c60cca02392238d0ba809c60451022f88b6c0e822447122580e78c89151db08024250012881dceae371df9487924149221073ec18a91806060206038ba251ed486284294038492f6e14028b5e8a52052b039f11ce487385dde21870128c2b3b44adb789856e8a1dd1cf48e770743039f53a960b8342e4090e5129405c204cd221e9620d0a941c4c0e8290bb08ef45c1ae62877789eb80279222ec121689ca48eba235dfb443ffc1d068e861efb01cf1177c48212414839ac0e708e7c460d047948136bbab18d1238491c268a5606b1835981bc40dfb06cd036ec1bce2866641c22bfc15c6483c073d26e8e0524200914ec21ea0ca70afca414039ed9060869a46530198008e488a28da108024ac9016801cf49db8053b087a8411cbdd07c941ce11cf88e7d4ea58eeac37468a763141246323f102ef80e708e7707359206483d639ee1cfa9d4b0985841851c248e1343852358c1acc06b406b10375c1bc406f6038001c301bb80706240189e2c566a102a1cdf1ba35deea2ac82ee4902d05c1a17200a88106349822439858d11fc832ba0734614f11fc4868b1fae13971fae3ade353d23f68f7dc3eb416580b303f4e0e688a0e214f01cf10b2c47e34eb791f8873ec166073e423b91ffe2463151a0a86416843ad95509232f90cc0865006530198819960cd60677019f01aac0d1e04e302b718f8888c602d102d0c587a88fd462f224880c2ca83a080088ee42d1023f5596008c20e088e64c102684a41a75b789846e115a81cd60e8747430a3b5193d1eae16351e361cee0e820733838987a6cc58387414781456b91e9d1525179e8f1447a4039d47938477a18a916780b3e03fa03d4d0fb0aaec42c802c681fac845c060d116ad15f691c74bb10de6a3c603a088f16c74145f98399c68861cf216342aec0e790e43075103dbc1f3407a647c5aabb1163405908ea7073a074111d350ba80bbe02ee039dc17068dfb46fe237f51ac60d66035a036081c240d9f06df8362c1cfe0e6723ad83898210e0738439e315e58e488a4a050311c9c1ce48e7d430e0234c189e9ebf44ee8474858d02cbc0e788e7d4f950ae32393c1170183427aa0b1c0f92633021f2914ae0a5a7d61473b073b91d191cfe073847338389953051ce58e828f5362d5917f03ec41cf18e488590073383898652639f21634059a21a2073c852d0f9d0843c2e0d594e0dfb489385fa8315235891ace8d63035a038281c36f2be0a5c24db210f10195318457982c707ca9d78c1171f364f97059908ca60663834080d2c0698034d01ab01ffe4705638403a0d193c07d407f901cc81eb687c403fe03b081ffc46b32381a3f750b1c045c1f3607f287ff83c29193c3c4a8d628e6b8e032e022372352aa37f81cea376423bd0c548fff059e02cf81f3407f407f5a3fbc1fe48f5363598471d1fac8dfb460d011701ac60de615f70e67039c239dc1d0c0e26074103ffc8dbc3a0e3e5408ee559f8aa3816dc864257df46b32367a296814ac0e87473e2471d08b80c1a06fdb15e51ac606cc06dd0e6284f551b2914a60a570f108471c743c3a1d238e8dfb46fea37f91bfec57946b181ad01ad60d6e06c1036e81b8e0de607090362c0db806f2035b039f166f6852867d505900f952b608743b18100e70c6ab62d5917f1725c23b90c54c6874515014a014a40a530527b19a00a1c0a1e047ea317916b6469846038b92d270c05901fb90802634691a490944138623470efc87ff83a0d8cc2c66042c8450b8401223bd0820082202270227a33ec200911dec603233e210401044044e044f01d701d7e459c08e908ee43153196c8c9c848e047eb19a08ccc8c031725a314d0b1c0590070ba3f8d1fb88d6e0467811701b0e11d20c548fff8c730fff073583a0d0b4446601a21ae4b8401214c80a68040c166f8f92852b03a181c4c0e820735839dc5c96c59c02c8076b11cf88c1a022e3ec78477a18a98c888c0307310314d1c24b46c46b1828896adc20098c7884a0025101c601e0e040e22dcc5e5831523ffc8c648bca05e581fe95c968bf642c811654383420091ffe4611052f2288c14444622440f81cb9102c081a1725a16380b2007285a1e8e4e8401223bd121686c446c5a1b191ac606b406b7038481bfa0e1e0629aa40513b409df040f45e586e3a37291ac606b4038601c282f46409b22d321f291f248b1b0f953b778b41c512852b829680938093a0733839fc0e7517ee0b203f5a0c54c5f746018398a2dbc3a081c4c08ef43152242d68d845b90f1081b1918a48d6e070f031b918640e6b073b8b839476a39ae2d9418a98ba086c446c521b191ac60d6606b7036081b8e0e1203600387814bc8c524629a5e8c18dc84f0030d0236c23a423bd12168a228b9908ce13fd08ef43152242d116609e346dd236ed1ac60d6606bf81c301b060e130bd1811d118a48c53446da1830b6ec288c0c18346c18a728e813e0090e5131ca8861cee45ad1d0f0add54810a4205233ba2864f039fe2d5411717cec38980e7445a20e7908c7124d0dfb0386290183eb22c6c7d742ef80b340e8222cea3afe2c94399e2c0c36091b0e8d6306b7037ec0e180e17520306b403f621c2a04dc200911de862a460183d6918a68e12470ba358c1adc0d6203620361c248010878add3d37452d446fa2bf8a98039c4f519ea7437fd8af28d6e035b124085de0b838401223bd1bf68dfd46ffa358c0d680d6e06c10362c0d6c08eb423b222cc116c45ba1ffe09cb050501430128e451442ea09e0d13048ca6066d2336d19bc96b946710339c0d2c06ac03280328c19560a42064f834dc0cf40d4b0687114a41ff6072e075d83c281f0607d007f581fe81ff8c52c03ed2166817780b8346fda37f51bfe8d63035a035b81b040d8b035b0421c248011ba023b30d701fb488a207b3a275d145c0c1218bd0fff22852fc02293514758a149f2a2291a16408a42b3aa5c043ab059d5450105e9017a00c145ba28a348f1245df077a839e22ef80fa80ff2039901f121bfc39fc0e7514421ef485905c970fff0741a3a081cee0e6b8a0b1f2a16dd2afe480ea263909a430c6594b44e9456b83a1889fe3a1e2d820a2e89070c9e0733913b515242aec42c802c6868868a5a0529013803b588e7c47130ef717d10061c0469bea1a25d81cf115ba0e2688f10e8607338389889889f2a1df381001898a8a5b159aa1cf11d0e96c102cd0f4d95978c4cb04be27b8812bc24394409a304c1156310a45a185b29194c051803560c5e866d25ae52dd08650028c03048bbfd12f039e439ed89528a92225d912f114b6449942cd0e87a24d0e878521048252d720d564356235693dc409824328032980ca824394339033cc0cf00ce30cf32a3e04e3d12840e78aaa5458d016401d0e8e7c464f31a2852d81cf11d0ebb79458d01640620e39f2193cee6e8902899202860251c890084e0159aaef711d0e96c11e9b2a8c40ae40e7d62370eb59194c0cdc13c1ac4293dc40b864873098e1b6b0c5e97990ee6c743c3b750b303b4a0a5c205d20190add073381cd188c28a5b04e1813801d043df6458d0f7d988d511ba3a8aedda77b8931d473e2a8c61d04f5395e64ab35428605b0488c6439f1d0f44274999aa4b8741039ed7a9cbdf6458d10e91187e0b1e059104c75889e39f60c548d6246b3a358c0d680e0a070d97f6a225240312b888e1b48489240a20d90d6586ae08d32213839b98866924046b121ac91ace8d6a46b1835980d680d6b06c10371c1b7e0d8b070d81b70210f0f5e2b7a11ba21cd25fbd0a340a8a04b782aad2f8a8d6305c1a2f8cc32423b90a18094713c1a2609194c16b94b742331c0d5806060c098c5e8a9122ebc17560c430621034dd0d388d3a469da34f10ca00ca306530195019560cda0679833fc1a840cd70675033e81abc0cc7067101ab019e40caa21fd21430128e43844cf48a4f8200239b9098c43d544a58204d107a43f00ade846e8c33449011ac486b246b3a35a91ac60d66035a035ac1b040dc70705036fc1b160e1b036e0421c87ae0e725f1e839bd2f908be305fb22f3cece418a911a70e7a12f8895b21da249010aa00d6246b3a358c0d680d8207050362c210e43c204e3839c913ac88d304510474847723ffc095c0e6f45a3823f516b4051605a3031790bd40c864e6902f705fb418a92b7a11ba21d4a12b81cde97ef4545023481556983417070e7261cd213482fde883d12cd0e87464f0f4d97a6e0b1b1cfb0c9e518715c2023a231b9144cfa120c5495bd0ae2046e8276416944846036091b0686c246b1835980d680da706db036f81b9404c80ae1031b9144c05ec7d4f050c23b12e0e0920046e82b7aa19a0ba80bbe21bca3a1d7c6a20a50e690e860401223bd0c54c36442270227808a0075c074523b092032be3506fda1d591ac60d8206f30383c11d48aa32fe70e82080ca37fd1adc06b621ad83a1d7c6a39f23d2823be0e68924023750e72473dad28d19b48cdd4328019501a6e0d5603570354c86920b7d4607831190c24468a812a8c2702d607ae862341d0a1a1c7ca95d4d06e48650a3b61aac921182f5061c028d10cdd1c248d6306fd87b9509702e0e8656ad5c470d2386d1acc06b406df836dc1bfa04e405c1a12e04ffc4185314eec4e2dc018aa85428a5b05290138013864318456b90c7d164ced9e0e788add073d239b91cf68b4605a3c0c0840130a99152442b5218310be10a640a6603ea21e610f40c2654b6082c68163e0f5f4553b06a83e5423b90ba80bbe07a3a3ced4f16b49702860251c4f0696b94653028bc198ef8da0c54c2ed216da2f2c0ff88f3747a1a5b04854a8b1a058fae8483152300c0c040c0705bf03ff91e748f46462725b04854a8e1247b522c7c1ac60fe346cf036f9a06d0b60260c42a51e7742d62152af32858d02c8c163e0e26073e2399c100488ef43152c41d142c0f3e479723ded2d8207ae430e031491c248e1646b1835ac1ac40d9e06df037ec0dd4340d44ffa4e510a88084e19f10aa784012250809440f12477121dc9177c16c12152a3ba916340b1f0b43027fd3b96314a85461cf23dbc28dc85290b260f953b67839d03a081d0d0a76164cb92a1cfe2cfb214c2f528852c1cf21d0e8e6b84eb0b260f953b5e82860251c3dc42dd0614682609841c90e611dcb4ea5a5d8145811fa8452213c825f119b48cdb466e233750ca00ca306530195019dc067a068103308d76413d813e409d24d6c88df87130399e13942b75def42009845e85320533014d00818081e213001f196228426307c7a15b184f41430128f091e16460f8f42b641eda118a2b74846e079842860251c848e8b1a059182c7c154e8f9243e521ba11ba48dd346b1835980d680d7e06f381c182e728bfa460bb864962e87b7851b81ee616e827cf913048b861efd2337d19c486500653032f80ca428e662151fe8438321ad00d740dd30437ae0987c5b074473dd07d4843ec1d2454902b7484508b1a77ef4225073e21661529422a808e48cbf4651819e868fe39ba84048a9221030b1743dbc3df6146e108341e64c1f942860251c3dcc09eb16e82260916fa8b8683f90b420dd187c4461380b6e570d8ee64910c2c8c1cf49ba320f68e7b986283ead1f54856c1f13b07ae0f6cc4297bf48ca619c508ee47b123cc97c64d28e132441cd20e9239ed83de85985eeb41e920f58e7c85a302d1e0e342c8c3ac8eaf6374688ee4477af9d017b41fe84987839f1482e0e0b445502ac81acc047246ee032f90ca0066202d0016880ac488fd44419dafa0e80e7b856d41ce9f6401cf1164ceac67bec8b1a059302c8c163e130f60e2873c82d941b8873da39f57a9c8b46834d0d5643562356d0ca00ca60655832f80ca4c04e164effb6823a40c005b722c681cd640a4439e2399c261e8e260743a39dc1cdcc1a7834d061c037524e2062942ef839e4200916c605a005a3905f00e708c1a204da144023841fda18d1238491c26870a49dd0358c1acc06b406db01c000e180dbb06f381c401b2c0dca1a4f8caac82828823463f8cb1c151416be08d4a2979091c093b45c1a7ae1773c418e826c865082d3040044772355d0d588d5b4651832981956066603290332811fa8460046fa5991114e088b102708ee4477a7f6820c2b1a249dd038491c268d6306b301c000e180710209ea355d1ab48d5b46518195019560cea067183328098c08fd42470242d0a24414160a302e0d0b9005440831a256cee042f700be40e6f49998223826b418a9811e8c6e42fa411e83152317918fe408f4637217d02e9ec94a11dc88ef4315219881aac08fd462f2123818fe1fda0830ac689811e93ba07092384d0be8090b46b1835980a24070c0388031b92e9e31fa080088ee469921a690ca00ca6064f8198819960cd6033a0345c0d4c0d5603570198019b808fd462f228c83822081344538252c11be977e04be21180123c167912cd40f91cdd05ec2047a8525110c895668f70b460477a18a90b400b47206001ce11834409b5dd584708214a1fda18d1238491c26870a49dd0358c1acc06b406b7835fc1b6c06e2037b01bf00e00070c0711036681b760de7070301c401b9440cc0637231fc2352848e0485a7ae1144432ab12af08024511831f9655605f40411ac69c17068a8a0737a523d109c418e0a180947205a2194019b40672067f8906512f88a4f42f404cccee5423b9193e0662066b033b81a6e0d56047ea3179146416bc4b5c8b92469aa1c110f7109668389039a81cfa8b1f1a78078c96d8a0d324bd9be34860d0c538477a18a90d88070c071132b585a30317917ba0c2b05170c86993528ea8315242943fb40bf64830a17b04006384a33ce36064b99b48187ffc07c83a0039f86d7c0742073301c4a03cc311d170c18920be00a8615a5065045f3406c098303a1d1cf48e7b42b60a9cc2b24b6b27b1d0b9a150d08ee45ad016b08d342168260c08ee471303a1d1cf49ba3156487a68801e0e7d42ca039ed2b248d324699a1a690ca00ca306530198819dc0d560357019e81a960cb3201ea2d1c11fa8b5a202201891188e8b86030302df518bc8b9205190c8696d304689190606120e088271c2f6c10ca100488ef431521ce18020861005a30317918fe0612073927a18170684b602a2045590da08da246d1a36991ac60d66035a035b81ac40d6f036201bd80e00070c0388037280e0c0dd6091ba2e9d18dc8aab42fa0288c1836053c097a0208d282e242e168cda4e3c64bad64699232980ca0069006ab02b7c168e2ba8461191a2869b8df1e000c7cfc4714347c15be40ea18460c26062f230285becf8291a6e8d3a469e21940194c0cab065f3ff1866d0353dbb4c331c1954f8d2197cb7650cc12c5d7c670400442d8217c0e240e6603a10db1873d4ff3c52f41d081cf68e7a55398f3a03d3415925bc4057a01a648d33434d2194019460ca6066b0355819760cd303300ff24239418a913d489e3460d890444e541751662c54885c28bb9f5f0c062485de8b8388c30b6e85f902fa80bec0bba3ee3100c43862386d1ac606b40368037f54ef43ffc1db48b271ff9076045938744865f233091986a21a43280195019560d37066e81aa82a44f82e1ffe3f661fd02359d0d680e1b1fb3a4030741c200911de862a4920046e8276c04764846036091b068d6306b3036d81b7c06f606c7836ec1bce3f6742950fdd47ef60c6e43220321c7ef08b1244690233c11a608234485a272813c689e6441b82bbda91c18a918ee063c15fd062a43220321c58bc20090c54853c05c1a208d11a43f6804e50279918360578063721910589c30f56864fd89476c15102f90124008dd108d9faa0fc1c7e1692404433821ac1ac4a4c348e30358c54802e0e03810da51375420097e5e11ba0bec011d92b7a108c080c836091b0686c24555a358c1acc06b4029e036d80dec06fc06dd8372810468a5e4469023bd0c548b631f99031b918362cbf08728b17860d82d2c57f418a90c900646162f062a49202219c10dc0552054f035890d648d6746b521ad91ac60d66035a035ac1adc0d8206dd0371c1b3e0e0206c58386c0db80dff023a2637111a609ca04f32306c18dc8b83451d0323c0c8c4e32237417d80ade84064911c21b83ff2351002f005f602b7a1e8250cd0ada1f9d0933052981270127410874f1081b111b148d8b43632358c1acc06b406b7036081b740de607118359c1b6e0e1e1f6c823a910b412400ed50fb240e240e7303a0039980e840e76073503a1d0e6c873c42c92aec84690234c5c1689ca149f8279918360e82031522e0d18dc8fff0741a489d161c05a015f50e7b456d073c8401211d108ec88d21f5f2358c1ae60dba168688728401235881b6c0823441b0d12d1b768dbd46b3035b81c260deb0627a162057e4294c210eb46c03622362d1ac606b406dd036ddf46c20091b340dae04d121341106e12b208e8845a1640a358c1ae60e1204012234c0c381694423a2313d116e0af304392213c109c0b164501ab85c6f7c117018340c4f44f3218704e54360968c68d6306fd91c78401223bd08b408b70485a28d814bc8dc746e52358c0d680d620be2a1b081046884e247306c446c5a1b191ac606b406b7038281bfa934e1004852c0297040312b88870c470da78691ac606b40469036081b740d6706db8d12c411c100114840a460904a5ae42e1c0d564356235690ca00ca6032a033481a140d3a16640c4045450098242602b3cd16d63e42441782538564c2a5a08008813425421090171c2a5a11dc8a2b080d212b8149e8a1a0fea97bd964888fd859126cb858fb5318a913e22828607b98128e2dd045bea25f10a2c04f61a5d82e18573023f63d72c27a130484c042e30b791e6bc7b3c58ba062446252303c0c0c0b7d45cd830883d5c317a137a3e1405bea2e6cf694100116de0c0a02e3031793340897f43090200c4b34f35c2604b6781894862446130308c16fa8c0a062f235590d588d5b43280329819560cbe0329353282e20a8856a0225f216543eba15ae3d1a1ea9a2acc6d8a1e9a1bc40f7ad15243b75073bbd4f839e239ac1cd40e77073da56491a64869a4328032980cc40d1f0693019807b1abb9f039b213880bc03d8e039a221b816840802473e22b7c166435100ade8f6e1116e045a1edea358c0da011900c1b8208d5c168e7d4bc9a16a8117c08ce0583a1850739423b911de86c40485a123881dc20097b2a098b44c5246407b528d6306b103678651216890411a12f110780ba615570d8206f3037d808ec9087449d012701b16ae0b435a0378c9cb411707b2a29de46b12359d1ac606b406c10362dec7c1b410da48d6306b581b101b0c108708ed1d646ec10e87464f02ef87b009d6402392f5fd1cf888a202710acd50b303d540e6d3d4d0e6936b84eb20d4c408e488e3473e239f5114408be02cc0479418341fda0830a4ee81c248e134385238591ac60d66035a035ac1b6c070c0711036ec1b9406d2150181cd97aa80e6f5959acab414ae3bbc44f3225181394897c430e0256d59dc2d1d7f2439dc7a9c8a921dba8f4d039a4bb7039e439e91cd63d4945df0e878743a32780b340b427a6d0dfd48dc16a083682368d0da48d63035a035ac1bf6070c038303858208e1d9e17ed1d456a270e7c48f2b1fb9e84a2acc1cd43d1a039e2edf855d807365e8eab63c1cf6bd250f620f4815be42df61a148d0b4328032980d34f2b23d88054c453f3b839e85039ac59f6f46679d039ee7a168e7b4743aeaf579c2bb8c069921a691cfa86500653029f01a1e3adb23c93cbe1d0f0bbf1d0f04005e6281cf179de893c049f03bd979782ac91bc40637d79e085d416b6a2efc0f109ddf054d215310ef88a6a053e056491df6bcb56a213b8579890e7a55648f3795b1e05d407358f2f1e62434dd1a7486500653034c8198e06ac551d11001d5a8eaedd584ab246d8a2adf05b7279990ca00d0a55b30c4a5a7d86248200223b91ffe0c5e46118311d181c0bb6454182e481614856a52102210c123c0518111f3b7e0e79073c47350abb41d0e873645a10d7ac73e425b88ab42d8c20189da10e190a2b16c2a293d5490b63e79629e4f477ea2cac77dc1f5916563eba18dc8bd70bf50ca31a4f0ada76e30c2318bd08c21433a2d5c197c917e160d0bdf15ad09bb02710138013861308120801c481cfc0e76073503a1d1cce0e73039a21d001ccc0742073f81ce80e6cbc7c064b839f1791615e85c230c9f4329232a90ca00ca606558353c0d580d3c0a91031290c488c0e0605ad9186070b7d82b9016501cd40e760743a325c78920e73039a21d001ccc074207372acd50e6cbc570af40b799194c0cc7068101a680d583c0d073d229d824fc86e846e92358c1acc0dd703860377015643c1702d005608655232ac1a7815221e25a2acc24fcadf2037422df51ac605c83e4f0e7a4dd1b6c5842d039cc1004873443a0039980e840e6e559aa1cd95bcc8ca60663834080d3406ac1e06839e914ec18d01e0b8f0b443d43c2048eba35891ace8832451f08024374237491ac60d6606eb81af01bb80ab202b022b0d0b4c0832088508024553a87a80a880823441907ca01bb605a0158f08ee431522f5c18dc8c7f062f22878149e8a2f02d208fd970cadddd0ca00c9f069b854886ef08c0a062f2b1410a309dd62018870c470da358c0d680d6751850b8716fb0e8a45938ec28715a2c9c3994200977d08816040d038ad776c8b1f1dd581ca124fcbbeb1df50e3382712aee84bd0ef10437cef789e74327d194e970e43280195019b40cf3120ca33c8cf5cef45526ceee4401439bd1cdc8740073925b0439c4931117f485f2731318ca4f08862985fd4200914ac04e21dda0eea4261e8572053b087a824fcbbc40437a205dde1435cd775c35da10048823420d020cc777831070e711d4b0830a3069c3041559155c8a8a243b0e2b45918e4e86b121ad923ca0d6306b704409dd3c358c1ad60dfb261306e84bb11272837425d88985cee901da48b1f1fa70b23058d8ed394798a8754dec2cc893f4283da804256c96bc5489365c54896d8ca9390b34a6220b30c68a14eca91e3d0cb6563fd08e0a43832358c0d680dfb06d1a1c384a305a2412b65cb6165eca0612a405101006a358c1ac406c440371e741ded0893126504004409a2df55b1eaa3e177ed7ae0e8028ed4271039cc1cec0e6a1576073688802b5f8597b504846e0edbd476c262d4f98262a0cc40d56551d3b671db523bbc1e0e0f0f76bd073a074303a09d7c426ec09c40e7e073b039a80e800e7315c58736839d020090c54baf8449e01280128404a2077703bc80f000f0207830ece10ae439955d73a282c140e0a0e0284017501dce8eea476fa3c49130e8c9e036821b491ac60d6b06df01c300df40e161ce48b651730227fe1df8bb2446498325c14840a4a0293048256a7a301c1d3e23c491aac8efe4773a17500ca00b2a065f0887571bcec450ba83ad41d6803b7d1e248987464f01b410da48d6306b581c301c2c3b13077f2d52c77d418a9165441f275e23af607892ec0c3e222a364fb8219400cc0866206ab032980d342a8e1df50a0b0503828381dce9686076fa30685b288bbf070b248d04c3c39f81cfeeb360a102dc5405b0ff2464f02efda4141001759e3ad6454d21531194c0a7f02a0019481a74a9d60800b9955cbc0292822003ab5054d2153114de0813442382bac23842e48155ee16a16dc8b4302d12d06866381a695a0428385450ab8b4293205182843ab386852d3b8685c1001757c8530053103dac1f36054a46852342d0ca00ca60331035580d342a8e1f1d0e6775630b6e42d63994869ba34e90ca00ca6069901ab193741949201aad9a192e20515b1f0e7375530400454d2153114de0a6e0409a2a085becea2119260c9e1b5f01d003e22205107350da3875021f70551b2198119848cc34328032980ca80cab033101a981aac069a034301aa816dcaa8e02a623f490c48ad5a05cd0320830c4e9841cd407401d402daf82b4a205116c78e879d3f2282dd3c43a1d5ba6e9e20c940c96052301499c2f456941d0e8508073501d006d641f1106252e65d0c489f7042b90198119848ca6032a01a680d0c0b6e454d231c819040b8b4f230c3f1cb3039dc70e0862a45b182efc0e800e260eb9a39f11cd439974525028f814160a07039c239c973543a16451b8146874583a32425b0e8d018dc870c470d2358c1acc06d0037c038481b7e098744c52b65118a489dc025502cdd1404846c6d1f060c05ebba2d83152b29c74380c6e43060e890627418a9186e2ca71d0e031b90c183a221ce4a38497440384e0df08df246b1835980d8807105b6d070c470d2358c1acc0e0a038213b79d02a1c311c348e1b46b1835980d6806d00709036fc1ace0dfd08fca4fd85b28b9cb0b448987840122d8c73848d6306b981b401b7406f807090e7245b288c52459bae7b5096c098744c5212a87396b68f43702213c1ad60e0372d504004401223b917068dfc46ff27a191acc0d6b06df8373c1bdc06f20571039ed739609874427010e1151e041204198278d13f805a202c622d4c72e20b6e55b3023f51a64881343281c1184ee0260c4ffc18a916c6061a030e031b9166e060c18a70d6206e7037ec0e0013f605c1a2009096c1f605cd8238591ad60d760369047e5130e84260255043884012a405189ca9f142c302158547414a0734839804362236297342362e0e188e1a470da358c1acc06b40368036fc1bfa0b83425b05c2109d8261e1cf88e6a1cbc399085ad123284772198820665c663ade047248800115015d6ae9e141c1cda5b90200a0c548dfb46fea358c0d680e0a070d840805fdc1831208c23bd0c548a230511031b912168c7f02471232865f219810ca00ca606ab01a6824127f2e0cc48cca4328032ac1a640d5b09048b6e94f8830d96ca41b412430368e0ae40e261c378e1c112f407400735039dc7174395445250281c1ce4b61b425b039ed6a9637db1cfb39205ca8039f56a7ada3a15fe0b2a085287f68277431a259478d13820c28e124709a1c291c2c973346b1835980d680d6b06d3836c81b6c06f60386038881b760de70388037280da4352702640e4901cf4b6c51c4c2482560380d56439c2194018340510065f08875c604e3440e70b01c0f88b88187372e4096a7a301c1c2a239f50e70aaee4595042943fb413ba0830aca3c1c248e134385238591ac60d66035a035ac1b6c06f60386038881b76071006e501b49c68c18a93e22368e1c24a39f555dc8b2a085287f682774328f0830a38491c26870a470b2358c1acc06b406b5836d80dec070c0711036ec0e200dca03690e3440e70b09c02860b74116dc8a2a032102d4c71a80c6e4637831791aac8d5b4328032ac19947c0e18660c92481696bf8401223bd0c548c1a14ef2b69418dc8c331c5e0e301117608ba0411a242d109e042605af0b1784f5227994f98360013950a570294347a82930291c3e2207401b47039f5165410a50fed0ca3c689c106147092384d1c2c8d6306b3035ac1af60da706d901bd80e180e2206dd8379c0e2006d21c4c0263c70928e6e44de0ca90737c5ccd6a4e04c81c40839e97114869a584e032980e708660060d0144012a4b3ea0c54ae1b02d0046a518fe0c6e460b817b0144c31fa10048bda05fb25d3c70e40738584e02db90b400b530edc0208d109e042608300b178288025482684af5c39b41750177e073647350283870d00740571709bd120da39bd3e6e7f0a0c5486f6038605e306374384d270227aa18bc970e06ab2194151b429f089341940194c066206ab01a6954741cd9177e0e6a05b181d006a7a0e7d459507f6820c29da3634504005bdaa291c147c0a431c18228481c780e9b03bb03db81efa0f7f07b921ee91d968f2e456d82838559236c51c18a10c0085c204e6fd83dde1004b80f449e0128012840e2e074583bb81de40780078301de90ec48ee2477ba282c140e0a0e1bc582b6c1dce8edf55648db1418340bbf1bf60261d6fb406d24b43035ac1c2cb6526f7637bc039e223b97010847c047d36a8839a2281c141c37f9471381d180e9c0750075903adc1d268ea755648db146fd83aaa0e240e7e073b8dfad1c5e0e3d072101cb01c6c872455648db141c96b7250801073645df839d81ce60e7a473501d001cdc8e7255648db146c0084b61bed839f56f82df6a3fb42e0e3c649e3a156fa34c91a66869a43280328c194c0d0f068f834580ab00adf1be3221e80a6c36e302a5217285bec10011026ab9342a002e4c8f2410016a96159243cd23bf5b9247ca9a40439980e78b0c3122201c481ce6db42080088ee5bd42225c0898047c047d01d680e888ea64751a238915b6db7e1cfc04005bcaa16f016f405e205e302f1c0c5c0e5607d923b5d1e6c8fbe456d8dd0d0860042e1b6908138389039e91ce6378d6f150b4705a3023f56da8317a6f161dcc6da10adb6da10e6a6f0d09be12f90cda5bb28cdc839a210016efc8530053103e2915b61f1a0a950e6e473da15b05592073c5889b70d95fa2742865f033681a940d4f02392238d6ed2952245d78b174595a0a4f450f0305970cc2609189485c6027424718328032980cc40d56034d2acb8200256491a648d33434d2194019460ca6065e019881a0e0d1706ab032ec1a9606600f64011c96a6219a0440187f643fbe0b46062f2da4d184406400543056a8f8883f2d0800b7344328032f83e0688e346632328c0d1837350409a7f49535c14d957e4100119780662068b8dca810268536043d0a99d55fa7f8e11dc8a7e056922b3d124640ee2b248d324699a1a6955be86500651832981aac0ce61b8aa2dbc0bd005c408f22dc3c4cd42df517260b9205a3031790b58908214fc087a102708ee4f888da382b248d324699a1a690ca00ca30653032f00cc406a606ab01ab819760d1603300342c08e488e35b7422dbc23c89fd2453f021e811461fdf1b71a23f50acc0b46048f8118018bc8c2f190d0b7d453e815290a6cb1063dec2df614d605e815750c0f03032dfe865f219810ca00ca603aa235580d34c9ae0b58321a35d0238a17a40a1e132d0640048f056a87df2a9cc7e5c1cd11cec0400473501d000e84073c473d210c0085c0813464fa19490ca00ca606990331c0d58ab2e0a103a1e0eb40ebc03b023a996d4e3a8e1a64869a4328032980cc4066050ed0d4f46a921aa90ca00ca60655819880d340cc308e7b697875e3615864b9e748200223b919b48cdc466ea1940194c0654033101a68198424441b4ba11c9112e473e2b4a2dba1af406c825870c1b17b706244623a7f1c170c305a3fa8200a69e0d56e11dc88f703ad079cc7534da190e18ad9a1c3708ef43152d95910dc1daa4433021a81ac486b246b3a358c1acc06b406bb836380d9806d006e38377c1c3e0dbf06c58261d210e365f4294028dc146c0c6e4485a2d3808b4091b5b310221d5b4a256a16c62e0e44418ade852f2d96412b4901044cf02899001423bd144410295ba5098a4368236891b4686d246b1835980d680d6b06b101b101bc40dfb06c78379c1b9406f0038303618210e1694459902cac15c636294401223bd0c548b630294028dc146c0c6e4485a2d3808b42c66448da11a010468440020e02bf518f40ade5ad70a5e45c1a23bd0c54b6200be2a7b95119c0c3b3dc1062a45118288818dc8c3b49a536181ac08d799b0b45b6d16340e7e6c01040044772225c0898075a03a223a990ea88470465f219810ca00ca606ab01a699364166033ce11e5149722b74644ac84e0e240e760735039980e800742039a2d7b10e188e1b4b6da9eb01ac606b4059501cf11c240dfd073ead535af54d605aee42ccda8441ce16a7a34f00505b55b858d0314d1c2c8d6b03690262933ce073c459301639945cd750131486d043692358c1ad60dfb070b354c8cf38d7451ac6d6aa100488ef4315235880d880db606df037ec0e000b83461b8b6511c268e1646b3035ac0d780d8f038801b48130e841a0411a213c084c0ba74fb02280917c405280529828d809c889db06372cb941216895205a712c38401218a90d9806d006ef838281c240e1f04c3a313908340c37030d02e0d18dc8dfc46fea37f91bfe8d66035a035ac1adc0db306df81c101b160daa036e01ad8104684261ab1a25485b4a098f1ac102d8c15bc0be617f5051a3b730802431523068182e0c6e430d028dc3dca8d6306b981b401c24098a44c3a314933ce041a0599810e11004884f02130280d1b7e86e046b3035ac1bf80e030ba790368477a139012b489fe42f602898146c178018fd04004f8887db411c684725a98a11880cc488134328020b81a64054a45810b6e860d04fd8627416a814f80b6e469921a690ca00ca6068f834981a1611e4456f8ae591726153214840a460525014982412970e06ab2356d0ca00cab065f0332811c6b4f408e508c20b32223891116082710272dc7149f0a07046308e3880d8200917ec9cfd651108ba1237059005918ece839e216400b1c05921a8623278201887f247eea386d2b8886b406b39daa9a318d15514aed19a1bfe91ba46b701ad8ed54d4241fa6b2811fbb0e875a2eb15b88dd05f442fb048c668c6d1561666c56e184c7a4a134c263a2a441993570b21891098085c65a5104004a910b5a0130484c0420b1bc08200223b950ce279311fb0cbe433021940194c06625693177e12cd04005a22a5ae42e1c34d54328032f819e60cff1a612293d114e12094409a355d09600ca304be2770119f409ce51d10400433e0355824122dd04527a1a011a048ca30653019e80cc034c2445382374102684b004be2273827d4100111be88c30409a252c12f889ef13a50400433123319198e8650065183298197c0cda0679833e80ca406781a51a67ac4872a41945cb02e4c1296081344618237d139c13f2130484c05470a1299a06418a919b4865006ab0317918fe05a00bab8c6e8477228ac095c16c11a22a130114340a1b066d219400cc40cdf033a019f01aac08fd42630317908c009aa432009fa859531a28ab590618ee60faa84a381430485a8c1313af08bb13d5062a45118caa518dc85f42d7f1e211a36042b50e188e1e46b1835b81b8e06c63c370e1243852358c0d6806c406e51e1b85298421d3c424eea1b048d8746b1835b81bf60e1720c31daa46b12359d0d6c8d63035a035b81c14753a262608eb44690432c830c20090834083213470dae46b30384c830c20091066041a023a2278d11a6272a2d72170e51c305900593016381c4cd0de0c3808d30a01156b0830a5ac11c2c8d6b06bb0872873f343585dfb28499458ccfd0ba805dc05c1a37ed1bf88dfd46ff237fd1ac60d66035a035ac1adc0d8206c701b300dac0dba06e38377c1bcc07020705038481c3e0d9f06d9837181bdc0e2306c5836a81c3606dc037901ad81cf8b4080e69061c5bbb0caa44b1032ac1a782df611de862a4843846e966d604c819d5a285c0a5033ea02720cfd948368a260289031b91216b3b71cfb073659f70cfad1dfa8ee354c62cd1014561dd21414338759a20f5299e3b3e184012306808b818dc023a22b8c084c0afc441b082382720cf651e5e8f3f47c9a3d2d668816c11ebd33d107a923cf11e56b34413c5a1e9114565ae61cdeb3b14521028ac145e33c903cd2cd103cb4251c5922b1d611de862a4288028980a2404e406372242d676e0f9307a123d4967628a2b07b1a2339630c30cc16bc08cf0627a11d115e6162a0800970e0b5c826090980894b543d0a5e45150cdec66e8241b19bfa1cd9673a33984797a5e741e96850c05052a658200224f80ee08ee6450516bc8477a18a916c633890485a116808e8b343446982d380b4c0a3c45ed8323c15bc17f2146c33854503028283d24ce041e7a8f3c59a08f2a839c2b19c73743c7d1dfa0f9319bc0f42860d01170597e313e1ea48a0a19ba0b1503cd4200962f4082342560109809a0847445ed01168b7ec23bd0c54b361052f228e80a380c6e4485a2d3808b4cd0e100488ef4315214a0312208234419820d808e8b34e057182bf115f48c4b063d85d3418dc890b42f91ee88477a18a9658808cf04698263c12168977051389dd86374234d630c20093134246e0a1816b94efd333c473e255ac73ec39f52774073448438abc865b81be50830a38491c26870a470ba4c4d1ac60d66035a035b81b4e0db606eb81bd81c0e0e22035e0363c1b340dae06dd8370c1bb80de70388037280de00d87026402ac8662ab2981cf908ef431522d8c1cf8b1a2456f2cb8c65e08528197d82fd92e9e16bf063722f9916960a27061b017403b70090b42210233c158c8b164579047483152c07518fa0abd055e0116818dc8b83423a22be9161c489e11de862a452f2cb9418dc8c8f051d82fd912168abd055f2dd985a58305d30f42f6865be04d058bd04ac8315228982d7e31ba37ca106147092384d0e148d6306b301ad01af60da706d9038880e200dca0378039f116c631a2596202b79131eca9211de8a3b051b995b8477a18a965748528051d0147018dc890b460b817b097a423bd0c548a5e42890289812169b1318dd062a460d0cab414bcb2a94511978b8477a14a0cafc5e9811762bfa11de862a452f2288814467b5e2036062a45fb22f5c17068c6e461b028e819249efb4b7a82d784494306831b8845c15e2814a0bcf4281814140e7255e2873886b1247081ac610621fa70bbf1941b2868be9098a8ef7882389198c5287e9a3b4d2384c9c2650232721da5327846fea37fd0d680d6e06c581ad8210e1daa2d4113ba08438c9d12772358a3b54131355df11c2039a276a8b584482416dc8b4321d912090f3a8b6e842d01c480800b251073981d001cfc0742073b039a80e78b15b039a22c98085c04300409a327d0ca486500653034c8198e06ac5fd10a262bd30add073981d001cfc0742073b039a80e740e7a48e10c7e80e6cb1fb039a2c84d0be832254b99817b018a68c524b6aa30680c200dfb4ab581ce11ac60e7d450581b402e2a898a4804825ac12b60e6f4739228ac118c320d44fd2482527fc33ea1004b21046b1837ec2daa8e13470b235981ad60de7070301b48131691900411a2f6d1074053c2151107909e00c4685fb4384862ae8c1718a7173302f6031492daa861006fda55ac1ac60e7d436805c55163e098a44b5878c912b60e7250b80d32846e2a2684bd0c56c0c5487344507057a1193e8ca243292194019460ca60339034c819f40d4e0663833880d582fe8458f823781cfab15a0ab5849c82774106147092384d0e148d6306b301ad01ade0d7f06db01b880dec06fc038001c301c440dbb06f3838180e200dca18dc228fc483689bd04bd839bd636885f402f6031b917068c7f02e40151020c684b80617027e87394c68d09a4098e18d98406c5fb418a9179e05f40bbc039b955fc0738460d0c69d1176053c08540bdb8f80a7c190a50051a32b514891cdf298818ac239cc0e240e6603a0039f80e840e760735039fc0e743107039c2a6c454a41199060d0a6951cf48c5347092358c0d883180446e024dc141c3183442d0a4b9811cc4500e78b178525d0802439a25ac1210e045c188418998401220c8f754c5a911de848207b92c5b11ac60dfb1429a38391ad60d9706e591f183650371c8f8ca8b454a427c305fda2fe92e948e1346b30381862a488ef43152b87511fc282a501308dc2d610e0a58828706873fb15683810bdb9891a1cd923e8073a0401223bd0c54a9b1152909f0c17f68bfa4ba5238491c26870a46b1835980d6806c406c9037880dec0e07038601b981bce0dca0ba78406c620e073858840208d109e16be04258109818dc8be6463e02e7c14f410a842be222e815c6890b458ba1260125440ca0e7429b113e182fe92e948e1646b581b48230e1cda208e8b83470b22e881ad606d213150b26056d8b80955920526151407c7455be0b7d45359fcf833c033d8b71477344014272c1cfec3f21ac606b406fd81c28830c100154501d9f04c1295502604bdd423840e67184d0c30512f40a0a073981c481ccc0740073f01d081cec0e6a039e239b94836050c04a38c381126e10f2498425ac1198e885a06532cc8981fa2c983b588734485285ac110b42cc846530338819ce0d02035604824149eb0cd42700acd52666b29617f6ab3645e78266955fc887b163a898e843dac7585930af5d15b40adb1f750742073981c481ccc073643a0039f81cec0e6a039e238981cdc84e214d88a9484f860bfa473d25d2915b60e1646b581b4820360e6f473da26f0230e885a0ed504c200e688a0b05930c0702b24aa7306992b73034d4bf9d11b8093705058c1680e840712184781cd91c4c04e251e3097a073981d00483630880733039f981fc2c7c11de862a473f038981cdc8e7d48528c1cc53622e1d45fd2418511fc0e125404a358c18be05f2038609ee56344200914b40a52052b01380566a96c107392187018a48e12470b2358c1ad60d9e06fd87b951aec06ea09c0221383dd2886f42a2014f0553c2168525c89bb02710acd55e648e730389039980e6c8740073f01d081cec0e6a02860c0fd2bd0970e49ca22c7c14560dfb473ea39c91ac6061c236b08ee580fa21686046afe754972acd55e648e76073501430128e15e84b872327d0ca48ca74515828bc0ca00ca6032a033cc198e0cf2047ea271c08a4274a0e788e26043185aac39a4c0485c961cf222d818aa14840a460904a5c381aac8d5b4328032ac197c0cca3d912fe74735010015ff6ab355799239d80a1809470f730b1743dbc28dc04be2260916fa895e05c30a885134c16ca4b870229c409ca6c44f860bfa4ba5238491ac6070c080d839bd11de862a4713039b950a696c1047f039c950128c5f4f730ad7578f0e26039a24900b55c100111dc8fff171d8b95115242f6c047ea1989198c8cc743322194019460ca6032a032f819b40672067f834c8197a0cea03290338c11c6acc55729822f85e5e2ca9440181048082c082b0465abb3812f8a419457f8256c0b842f9d17d583aec0fa00f57460d0314d1c248e1346b1835981bc40de705718168057dc18a95f422f9e45e502f2c1eac85fa460d01c19572e314e15ae0add0f190e7a97ba2f978477a18a916780b3e07a9a306959d4bdd45f1e8a17052b0293d13342a5209998f3283152bde4536227c305c1a2fe917f68be20ba522e7c1c248e1346b1835981bc4070c06f385d3c18dca708063e02b8c57dc29480e708e72460d2d0b84e1aa2d8401214c814cc07a64553a30680dd4938818a704004477218a9091c0a2f1798a229c3dbc2dd0450d81430139e097c44af0204d193e8ca243292329d3e2286500651832980ca80ad7065f034a819d40d2706710348811c6a867026302b7c123c0b4a426b215b017b817c257420bcc817f48e0a43832358c0d680dfb03850314d18a48c02179a0b9d91edea17e1f3414020f6509c31cdd2f2f1794a8ed8477a18a914260a1607a5230689c24100111dc862a577b21940197c0cda067d833fc1a540d321654a238d50ce0a4f420901058117c0490050b8bb3812f88b6e44ad831d815ae0b4a450fa15b013242efc17842319973e4ba891cee174a47092358c1bf6070c05c1a5d3c173e0be2138426fd831523e6818ce0fde43d92b9e07a9c100111dc8c9f03310332c19be0674068b834dc0d4c0d5603570b9650824041604158b9cd117c0490048f023085d862ece176da2f705d4c8add1cf509ae426b2ba3c12be04c64527a5ae416fa868044c12170819460ce61335062a46018301c1eb4ae894629ab8dd0a200e1344aba35986cd4baac149e96b903402340d1304977e0651832ac16fa8ce6069b0170813340b6e426302b5c09ac8bdc17420ba8d1e748f5a42882e89850b8ba245d1e8bdc17528ba11751c2b5c2cf239ee1cfe0802573b229481cee0e26073381ce11cfa8e724b6d847082f46861c0411a385956768a8a06b58213893e426b909ac895f0263230bc143c90920c548c0307ad28e812704314e0c548bca07efa3d990bf4861c03832ae5c62942dfc1fbe8f6647ab2187018349c5617f490a503e527c38471a32fd0cc08cc24651832980ca80ce6067e034ac1a04069a066e8293d12f889824bbf02df50b842e5b5565a31d85c0ca418143f2dc7063b0a1f82002116110268cbb445fab9d9725073c82002229c1026895e0421825f13b8089475c731f2a57af1f2a5717050c0b5e2b9092d72095f13c5a2e185bec5b04128e050c04e38293d13a69ad80d0104ae0515ae34826302e484d5c306818a6938213cf040057142194019740cbe066d033fc08e4897c4527a273c082c116211dc86620677019f011fa84600ae0a27193dbc2da44273097c94d884f01429c2db9168c48fe5c28856c1cf70d6e1b850d3a06a92e128f4d0780c2a44312a4d968bab05d7a44386b3a75c4f3f44c8943342009212823be1004853205330aaa847722d98168e13335a050adb55ff085e40710c0e06050b4a869b835596c8c3ffc1a9e8d524328032980cc40d56068f01a6815b8ad82193e865243280329819fe0d2a06a781ab01894862446050303961c434e82a449e0e1a6e865048e30baf123b2caa87ff81a381a647b4e100489ff4280210a84bb4116848dc10010ca40d3a0409a253c5bec325d6e2c261d09d827fa149e970e067fa34090ca00ca6033101980f64410684abc28780a1c2d2a5b469ecf05d5018911894adb106110181818bc8d56435621940194c0cbe03291ec88477a14a0146c0c7e45a7890b83312331d199486500653032ac1a9e0d3a06ad81891189486065b250bd759e90a2b5ae32c5d0f678b63c16fa8c0f189506aa56cda32ac661ca19d3cfc358c0d6806d006b3876a84c54b5b54f343278177e313a181e0c5e46110b7d85d702ea85bec14100a0c0f6a48fc8f5a86a92b5fd194c093624890a2b16a72b51c1aa490f20653124484772353d1aa486500653019881a0410f2213b083c12b50c260c4908ef431521920093028f2149e970e068124bb947342eec5c1c2eb96a7417f117f68b9e17070cda466ea19400ca80d5606a9831290c488612061383179181491f6598218aa0d88242e197c8cc34328032ac1aac06aa0625218910c240c27062f23028fae431290c488c0f030301848184e992a194c34ea0cc48cc74328032981a9e0d3a5a710400473981c481ccc0740073f01d081cec0e6a5a3d0c4a43122303c184e2df6080088ee444b822681d248e9644a3826092d64274a0bc405e4167c0f3685cd8b7d820023f3c1c940fcb03f203e380ef8075407bb043c90cc48cc7433221940194c0654066d034280ca40d3a1514026090980acee05beab12122cc10684f5425cc501c256c4dd48d6306fd84fd8fb04b3f4477423b90cc40ccb049308fd86632328c1abc0c8624650b5605ab91a6864f0e878239222884f541ea92ea82afe526e098285119ff193c18b3b459dc0b7d562404a8928204008200276b91296916659ca0b4a563a818e8131cabfa11dc85a404890317909948518131d045c064f0306816660afc46f32379d1bd48deb46b1835981ad60d6e06db0360c1c2606ce06de811d1189e895704f3a27f44e5434e854509e0e0a18293e197c0cda02602af604c14326c0c9831ba14bc89e644fd89ca8477214304f068947065302609198e0cce035605ae5596005a211fb08ee448f8248961ec23b9123e048811fb2c264f410cba065f194f831522f5cc54c23b91ffe0947028605b0458ea84781648a176054508d37469da19400ca80cf306a10b1ed19e40bd3431c16e2847729e0d4f16ac5046530336919b696e84673819401946063804cd233b80cf4090e3da108ef4362036d81b7c090b4272200e866d019c819fe097c557f22698527c23b958de2a2813c1a9e2d194cb14a11dc8d37469d21940194c0cff0663909d8737a5b047394421c473c18a917069f714c428dfd86cf836fc3dd227fa3da2a8a21a6e8d3a469e21940194c0cab065f0331c19547b224f16850c2d730cc7084e16b9847729e0d4f560ca6062f2331c1a0405184c590400466e81a180980898242e7020bc54bc23b908e49ec80eae9fc3847722d980b440b430bab08fd960b08ee820022ec84d962c1056090b098130484c042e30253818948d4f46a9a19400ca80c9f0343250284772336919b68cdc466ea194019460ca6032a035581a560d0206a9831290c488c0a062f2320c149e891316950b8e05c5a47495fa0130157f62c0844b18af6d16fa9ed10d05040055f70204d193e8caa4328032ac0d040d4f069e014e80c48a45816fb0d0a4343219400ca80d3706a9891145bec337548fa86541273a354d3b5c12482d74af9c13048cdd523ea195017360d530c49040044a5820bc152e85ce05bea34dd0ca00d4a06a78312918e4305a0800880302121ec0951f0400873301001578c8530053103e581f360fa202a5234291a1686500653019881aac069a15470e7b87352ba98401223bd16660c1a022e0470818a68e124709a385d1ac60d6606b701b101bc40dbb06f38361c210e047444670234c08d0090b45718208d144417a615f9074255db2b9b11dd1fd20a95040045d90312948fa04c046a9a10900ca806860a990ca3065f88e3833103498571a23f608a4ae520d681c2a14f805aa0b05298908e50400464f834981026846202a005848461285485252b7185070ac3456622b7105b72477856feab254328033685654a0523e070400555a0204d3e0691cf4328032fd19848d3706518195054500d06066eaac5852102918241296b906ab21ab10ca00ca60685034e959542cbc73ec327d0ca486500653034c80d582ac616dd2b5815170aad0568a2a2805bea29b854d4ad410cc48cc74328032981a140d3a15142b4795a28a8a0568e8d0a4685a1940194c0d56034d2b3f95170aa0c54d434dd1a7486500653034c80d580b6e447722d5816ae464a236c7d8218a68afb4709a35986f3c3a0959a41380737c39f11cf4aa610e690c9f46552194019560cda0685034f054502a3a0260215310b9c2df6080088ee4331034dc1aac2a28090482db9562e08fd42d20244c18bc8642562304004477211e009241e46463b0293d2d720d02553509828200234c90d34865006530327c1a6e0cdc06858a8a01534aaf704c1220bc409c9111575c251cd54c59a468b41001197c068a0239220ac55d4100119b80d0b0260210902a641c190d68070a0597906185952a5283a00aa9473dcab2454502adf1572a198955c4aad25596aad646ab214d80ca00d0a15350d32434d21940194c0c9f068587bd815348a6b16fb04005565a35590d5886500653033680d040d0a03290ab14409c23b9241277ee1a749e0346531779887b08ee8200223b91534854c4541010900980897e452502e3816dc8b7d469d2780c194c053a435610f6820021989198e86500653033681a140652069d0204d54500a9a42a622a080848a98e0800aa8212220aa4c553a2a8e43312aa68663c10011aac86ac4328032981a140652069d0204d5450937e55182a8e46ab2aa28356414e054d4482423942dba0cc48cc74328032981a140d3a151402a693d88053816fb0400469921a690ca00ca6064f834dc1a162a28054d215313d880a7e05bea14e0409c23b9193e86524328032981a640cc70b360b6e84218ad28417832981a162a6a3fb21fdf256d16b9130504ea09510b7d45c7097e8599aa5282cd0a95124808d6246b3a1ad91ac606b406b7038481c360dff52032913521f0adf0b0527c314d882fe9545248360b34a8ca0b2c1bff54890c970a912293d2dc234de16641240155d18780dd1059614d8841852d0893120d6c900e53d908e3423922118082c204e19b40d0a04c122e3854d432f81a147dbe1a64aa250d351240525d061c062927514bc141758f20ca6c44f860bfa480c25d64ba5417600bac2df624805ac20ca00ca6064f8198150942528130485c2132d095e10270e8742cb016680e84a80a11dc8c9f432921940194c0cbe0663a9f58200211c911c68454242108c613ef0e0a43832358c0d680dfb06d1aa03869f21a810ca0065448bd11f453bd08ee4b87048251aac8d5b4328032ac197c0cca11c8a3bed1d868efd42392238d118408a611fb062a43060189818dc8be2174f0d6246b3a358c0d680e0a070d920d945d845ad1ac6070c0906a1c190d680da308ab29f304c5c20091c148e0b43832358c1acc06b406b1036681b46124608ab2262d43860b8344ad22e9810782aaa10048e0a43832358c0d680d6206fd8374c155c8556453b82e0d1516208e53763a1e2f364c325302a98807130a671112c0e2703a301d381d6e0ebe5361292c0c55170e0904a35591ab686500655832f8199429a647230bd720910e6724810bfb470521c1922260d63035a07d9c0e18070a5203124008fa039cc53180712073301d080e80170e0904a35591ab686500655832f819948e461e060f0b0b5c99568d6c84ea86b121ad91ac60d6e0705038481bfe4fe211de862a5497228481426050a050b038f01c7c0e9b074f01dd81efe0f860631818d01ef492094b87035591aae86ac46ada194019460ca60655832f819f406780665075741d96a9204401237ed1bf88dff46b1835981adc06d006dd01ba01c1e0e1206df81c200d6c0aae42ab2314d18a48ba303080307d139609c6149983c5d527807ae549f8208d10ae085613fd0802441e022d84f1c1001100489eb04fb230f909600a8a0409a1048411c200922ac898b42550215c411c18a952408dfb46fea358c0d680e0a07090386c17f48bfb4629a314918f441225232870a470b21ad01ad607060375114d86292411c522a96f617f528fa0aad29081005080246fda37f522aa45061004a8fe46b181b100e1810871480a38591c2e912346b5835b80dd40d87222b062a4629aa3e462941ba01c240556462922e8c5c1c1830854c251c2d82241944c701708d54c15c851d6a3b633ce28c246b1837ed47643ffc741c49c9433439d9474c679d44b439cd47142e4c172c27da080084724471a229cf73c1d0146ac10010980898242580252c409c19c919cc865006518327c0cc40cbf3d91040044772a2cd112c0897022601c501d360758075e01d812412859806ab21940197c08e203a22a22cb58420090da006e804c522ab90aac885724250d62435b2358c1adc0dff22d70e0a4c4e287d8af407368401223bd512e844e022802418120e08ff0761216600c548b6313e182fe917f6974a47092384d1ac60d6606fd81c301bce0df7090685d3c15f68c7c16a50742511511e513e182fe92e948e12470b2358c1ad60dce06fd81ba940944794920448251aae86ac46ada328c194c0cab069381a4019940adf071301c4943ac38290e0c8d63035a037ec1ba6a19a0e689ec80e7128164247039fc50d08dfb46b1838281c240bfa4ad2a16600e745d2a12d6262a50ca56961184238e2428200a0b30285f05fd2a14d208e9c4b1ac5070653e1a1ad00e140c524a01041840c2007ae47bda119016ae2c1e11de862a45fd22fed208e8e124709a1c291c2c8d6306b301ad01ad606c406db036f80dc40dce06f101bd80df80e070386035f81b340dbb06f3838181b2c0dca03750a049501411f40920047c42e9e1018080d8242d50528c5f17b70802431522d8c18dc8b6205f3231f0173e0ba202e8076e010468957021307ae0162e04e40571828093e7c23b911fa8486073fa80e82ab24610244605d00a9127ce0743a16600e74a02614ec866211de862a48f289f0c17f48bfb4ba5238491c26870a470b2358c1acc06b406b581b101b6c06e206f101bd81bf60e070386035f81b340dbb06f3837280dd4090b480c0406c2e9e0c6e45f3231f418f80b9f05d1017402ea40aa742ab214f033ce124004ab89f5814bc9f60049527d38477a28d8093009ca058b813c815c6171f15f7062a431a27ca8401212a88fdc3a1d0b3027c305fd22f882e949f281c25106d09e02444cfb3c12b82d82097c44e30171013ec8b9316fb061a0629238491c26870a46b1835980d680dfb070301c18241a0bdb17f705982db70d56435621940194c0cda069d09e0d09808982471ba257c993425284c14100111dc8d4f43552194019560c9f03310330c11fa84724471a228c908430985bec31791aac865006a50353c182c312a1304894a020022609098084a404af825793bbc194819b80d3a04c1225293a141001130484c042520252812c404b012330b7d82f909b68477223d8091c047813b522878149e8d0246530354818e4312a4ebc0a4f43402340919460ca606a5833701aa4098246252251d3aac285c0a1827544328033681a940d4f04c1231291294305a193e0ccb066f819d01a6e0d560f230317916dc8c7f02d009d051aa68654066e8260912940e7612390b7d8312231290c200c23032001848184406041373a256c1cec0400440122df512940b8b05c50260919b68ca30657033981a560b4a42ae02b6c0ad8099744c72269c12bc09264409a22f808240418445109c484e2a84a0025103b9d1dd4a21c09e90fca138109c21381c20090a640a66029a03e2d1f2487ca457ea16504df8379a100488ef444f83a5d4dfc3a6a0fcc9bf60c548c0707ad23da944369baa1c969bee2cfe2c5a4df08d6313750f4f840122d8c1ac406f6037e037ec10468b8347d5a2a2c1f8c8fc745b10165058bc1b301b74095713d5040044772130119b68cdd465181950195c0cbb0673034ac1a960cc205a523059156c055c055b82dc81294099744c7226b9123c088a04718204d115e106208008fff12f6a91d84bec26a8449e824fc0e2c08070cab2336919b68cdc466ea194019460ca6032a03558196c0ce606a1834081aa6062446252302c18bc8c830527a143816840bd3043e89978200223b94c5a8812044b0225c11ee0714074583a6c1d3e0758075b03af4100c080b0479011e84c5e265513402194019fc0d3706ab01ab816faa4ef026022e6c12c405cc04af818911aa48ca6068109865190c85ac0ea90cbe066d033fc1a140d4f02390260909808a4f4312231290e88894604a38256c142e0a1e030802e6c0c080e9645bea1a711a748b4205750328c194c0ea6434201ab018bc8c230309032081d5c874c45b72234c15ae2656126f0ea3931588ef851e899190ca00cda06a7813010c488c4a45cd8320c18160b7d462f234e9194c1ab21ffe0cdf067f034dc16faa4ef026022e6c12c4095f031222638146686a8462b0328c196c0ce606a182d0817a6087d09990867238d0d32522b869a873b261c899888fd9267a2cb814a40a530295028d931243ffd30ec936c121688b304f5211d12a3836ee17ae31fa111c2b724c2ca4ef038924ea862f228cc143c293e080088ee523e82df5130484c0469ba1a711a74894703280328c194c0cbe06a78335c19d406ac03122312918160576062f211c8190606400309092f1087408760405013584b342dec16f80e5e075e016e848fa244304c12251d25e495400e84040044772970510240897044d0226c100c257846a7a1aa11aa686500651819501a6e0d5603570334c0cf40d060349033740d0c09824260295e415dc8b8e05a182d0816fa84a8462f229cd0b9c0b9b02e6013a90a988a3d05b30c868200223b94aec880f021d021dc0804080a0479895e11a9e86a846a92354d0ca00ca306530195019ac0cee068b8347c1a6e0d5603570334c0cf40cfc068301a481a040d1e034d033740d0c09824260295e416860b42062f295fd16de05ce05cd825880b9804a844e38961d16cc064205ab01530149e922505398273c57743ffc16dc8c86456b028f415b884ea45758a9785bea1298143e0a4f428c028b84b343038eabc3129181c94864a7c256e4328033681a9e04c0431222e6d2804327c0cc40d3706ab0100111dc85a205a1823f518bc8a3212a921aa11aa48d534651832980ca80cfc068103374149e898242602287d094c094b122c8b7d83122308928043c2c32ac8cda466da337119ba86500651832980ca80d56067e034081aa6062446252302c0c109422080088ee42980298c1f44040405b9094851a9e86a846a92354d0ca00ca30653019500cc40d56066981a481a040cdd04c1212a10c100aee42440273c168693c60c488c4a4605818204a2204a804c12336919b68cdc43280328c194c0d56067e034092844334919a6866a43280328c194c0d560340033f418bc8c830527a168850fc2e38129c0a9742120813847723129181c0c0b03040168816fa8d37469d21940194c0cfb067f8331c0d58686e11fa9a1818bd0cdd5273a195018160d53189504c0523922e6cf16c336919ba8650032a035581aa60c5e46110624853f054c856d02a1c54bc4cc066dc1b11224e0d8b436321ad01adc0dfd070f24c4870f120d8477a1b1020527d8211a60b2e0fb02280d1ac60dbf46c1035980d640d8a0920179f880c920d86b121ad91ac60d6e0705037fc20322fee080088ee523e82609098084a4124d2194019fe0d4f0fe38189118948b7d460581a711a748d3c46518329819560666066381ab019540c5e4409a320c1904084602110293d124c091311fb040047ff8327c1a1e0d17069b8351810268b7d42120108812bc0bfd05ff8315c3f8e85f003542328c19760d060349091fd16840aaf0539a40ac7e7c2bb90b44115a19b48cdd4328019501a6e0d530fe38b7d8607025281894a0321305245c08010400465f033683d6ca4470471a11c913048b7d4423010581a78881346558caa866d233750ca00654064f8198819847576130484c042520258c409c2e6854bc1940194c0d37066e0354816faa4450981203a0d350c0e06252353d0d54865006558327c0cc4908e1a9e1eb645cd8624859d88ee921b21940197c0d4f0fe382df51a748d3c4653032ad21c43ffcd81c331c19547576193e0662069b8757516fa8cc34fe3a32ac35541150b9fc90650ca00c9f0331034dc3aba8b7d466128078bbf490884774330ceaec198821380d5603570321862f43b7c0e90491a1cdc89be0e6d0fff36d709a7132f0dd746ed2358c1ad60e0a03871688851b8c6e8caa07b083ca420091386051012022128012860f02078383c3c456213424640232f073f82009472a23c745330299c1d440fa6020608a714744088311f12358c0e18100c0ff42382d0e0c8d66035a035f81bb80df7035d0374c46a80aaa51f1821bd117a8c0a41528f6e16c60ddb06fb038280ac09fe8432705a88362036d80e18100c0ff42382d0e0c8e0e46b301ad01ad60ddc06fb8374c1b960560455522a9d14bc88e641eb0e86040128e88476e239d0ff4240310e188e1b43872358c0d680d6b06ed8359c1bb45d82100488ef42270227c13cca3ab46b1838281c1e1fe8464f019383074375c0e18100c0ff42382d1acc0ddc06fb82ac91aa436e9455e36ee0c548c03060389e68401238291c168d6306b3035881b5c1f5f10470802440d8207808148e3e1cf89d5d0e69237f0ff4232780a5c0e86080621c311c368d63035a01ba01bfa1183055522a9d10ce85ba11de862a47052382d0e0c8e0e46b1835980d680d6b0362036d81b7c0dd706fd81c301afc0dbb06ee037dc0d840dd306f98372c46ba8c030603818c013cca35f444181230563c2d8c0b5083da1004900c11a7a460c15548426055902b0d11068d320c548b630561a158111068cde41480a5e508020f68401218a916c60a530843822f4467e884f042b82ac8155c8560519ba336840122aa9154e884e119b283d90c548b63063d85a885b18279913948b834501a7e30187a16720c548b6302f302f3818d60c620f412382d1acc0dae06ee037dc13448560444185a882b903a081004a2be44410220c1cfe22f645330299c1f4c081e1188a1ba140e4374e15548aa7459908c051ac6070c080607fa11c16870646b301ad01b760ddc035d22fe84a909ea86b9836e81bb6086f42b0225480af40af613d50d1f069302b7c583c3a18100488ef431528b5d1c148e0b43832358c1acc06b406b101b101b6c0dd70386038881b760ddc03880374c20181ff106372399c1046890b50f5228ec41d2892a43e108024477a7fa117ee852e080621c311c36870e46b181ad01ad60dba03740376c1bfa0dda055901581457e844e044f827990af4866241d2866211de862a515a22cf01d660f9a07f787f95193c20bd4429229c114ea3afd155c1b591b5c8d6306b301c301c1681ba45428d6306ed8382815869fe8480621c3915648d6b1bb50dd70386040301564627a44f28a5a10048a6707d3080c1313c97611bb7080251458268d12ac082346b12359d1ac606b406ed81bb10ccc20090c5486d646d7236bd1ac60d66035a035880e180e0b06de0208d3fd088bb04ab04031180627aa1004881e1139089b141c8100c485e21ea83152300c0c040c060603818c913547fa12486627a44ac1fe84295014b844b28d6306d3888bc13cca25f112b89a286d721b611acc0d6e06e90377911b436e84470279a449c13221c16870646b301ad01b760ddc06e9888d84f34200916c60bf744d9888bc13cc88ba111a2888c44708d6306c90375c0df8219d10cca2d7c1bb8893246b3010981ba42aaa0dd00ddb10f522bd8563c23bd4452090b50f525d60362436e91b788d63035a0375c1bba866611de88ba057b0242d158e98ac0d89059405450235843d48b164b3f86e88451047286dd25edc501432f919848650032a034dc19ba664e1cfe21e742970294c3fd09e7e07052382d0e0c8d6306b301ad00d880db606eb81c301c440dbb06ee01c401ba60e7c4401223bd0c548a7610cca2208110608234485a87a9125407384ff8831b941ec8af602bd07ca513cc8be232b10802493f2213c553c865c0f508a7610e107fa13cfc0e0a4705a1c191c1c8d6306b301ad01ad606c406d3837ec0e180d9a06d70368c1b960a5e50e1887280c549fe6501f82d2c637423bd110408830485a1470099004ac09a111f4246308024477a2d8c0a540c9a080621c311c348e1b4387238791ac60d66035a035ac1adc06e806ed838281b260dfa06b3837f41bb406c605fba86610b28219944410220c1046890b50ce82aa9084c084b403b080245b18215810a6807615642b0e22962a9e1004a16e073e229d84308900c4386238691ac60d660374038281b9e127e4553a2fdd109e05d00c6505488401218a93fd09e7e07052382d0e0c8d6306b301ad00e18071006e987fc424fc8aa746372213c407e8882104708c6032813ff85b1883a44270852a0327040310e188e1a470da1c391c3c8d6306b301ad01ad60d6e06be81b581b740ddb037c037d81c140e0f06df8359c1b6e0dfd06d5837680d8c059c45fba2ac8428e85a844418268920361322100488ef42b02158914ee088305c1a18381046890b445e82e7c174409e6446b1f5d8401223bd16c61fe84f3f038291c16870647072358c1acc06b406b5835bc0d880db606eb837880dec0dfb0386035f81b1e0dae06dd837701bee071006e9837cc1b960ae202ce2297941fc8a9b0551029dc17068823508008418420e090b424c05d48125c058c42e9042c8441891b8315222f5110609a3501f82788b6e483b4117a83d61004a0fb0bb18aaa8401283d941da20f5441988bd855905608477a18a916c620ed0485a16a1146c0c7b2f3d062a444182d3c407e31ba11de862a453b08390409e7fa2100488ef4295040310e188e1a470da1c391c3c8d6306b301ad01ad60d6e06dd0376c1c140dbf06b3836dc1bfa0dda036302fdd156405604561a16980af40af604410242d13cc882344e522e0d08d4097305cf8a038477a18a9415820af105822cf0167c0b3f07eb23d4d14ec045c0599206d9054a0a683f6262c8166461da1fb88f5a4599206982970421d22507fa240d48b321cf908024477a18a93fd09e7e07052382d0e0c8e0e49200358c1acc06b406b581b101b4e0dfb03860363c1b5c071006e98372c14bca07b02640268909a0888204418208d12168b834233028ec151608e7463722aa913c40abf18fd08ef4315214701474090b4637222cc11060b4f12370d63035a01c300e0c100c3fd10560457d2626c6eec817502f418a918060c06060383f7114ec045c057e227991bd68d6e1b7b100c40b10e1b435a0359c24801118226d1fe84f3f01c19248006b4088c114a88068d3a869ba7c3c69d438291c168e0e46b1835981ad606c4038601c401b961ff1052f231b91476203f4441890b8c4b880dd1acc06d406d71ef886530354862542188409c18a90dc80e0b052f2323c5fb4439866ec164839e420090a640a6715871f110fb8232fd19848cc346518195019560d4b034301aa815348c4a463902e2c60b4195066ec2d7c499439fc8064421c3b54170644c5a36891b469fef46b301ad01b5c0dca0268226c852f4233828041b400dac0e0a04c5a13413f941daa42642359d0d6836aa217631ba0c548d6246b3a358c0d680e0a070d8404c5fb436a8264438290e0c8d63035a035880d8806c20ed5123885a593358be8898b8368236891ac60d6606d3836b80990134217b40add17f70add053b02f68baec1788178e2aea1ffe0bb73fb708ee42d502d683dee474a171e2df6165455ae11dc84724471a228c123c23f6087091d4104704004f8887ce0471c2db93c641e6643281dec8fe28b6e836801b582ff2261e17fa0bfe188f05a205a19e46824404588fc02324c192e0a420523014981cd60e67073b83a081d0c074003a103a1d2412970e06ab21ab11ab686500653032ac197c0cda0685034e8199404724f640757416fa88a2039c239f10a200c1a0fca82e0d1bf68d6306dd027a9128c095204c1073685f1817703f180bf645fd22f6815ae0e7a45358a9a87052382d0e0c8d6306b301ad01b6c0dbb038502799189c8c371395074003a107df13e547c463e541f70465f219810ca00ca60331035580d340b6e48e50e7b8fb38b838fb6815313e782a6a1a148d0b4328032980cc4069a3d370dfb46fea358c0d680e0a070d840302fe436f8501c25581104268e1406272a080088ee45bea34dd0d388d3a469e2194019460ca60655832f80d040d0a03420331c195404724471a75743e068adb056d07b18152e88470409a2a1d114608c211fb0f9e03e90b7d8200211c911c6882e0423881385b9816e816ec0b7705b7839983e5e1f1d3e57120946ab219401a147c7a3e4c8ada1cf70e0a46b1837ec5c1c7c310ca006620f8f2342d0d0c8ca6032a1f138f620e7b856d87c443dec8d0a4685a1a190ca00ca6032a019880d340cc23d370c9f432921940194c0cc73e070cbe03410342808e48a9a45759ec68477a1b1030ca7c06197c0d323d37080246b10369c1b64082344c796f586d3836c8131e13720990268a114623f608008adb3c4f08ee42602337119ba8ca6032a0340819840a4f44878472820d099f8f5d8802824b0c92846188138f6f1ee286db036f809c827fe137c09472efd090b45138c6e866d233750ca00654064f8198819847b2212168c6e461982d7864942b705b747ac42004194069bc271c4e94353d0d54865006558327c0cc40cc302392667c471c1001105c14ea15b40a7d0a99050805078ec6829d0a978401214011404851a0427097683030c5e856d9dcc8511022e84f541001197c0cd2066d011c90980897f420b1e9c8200235590d588d5b43280329819560cbe0669033680ca40cca02392238d0980897f420b0667c137c12a2239e2dba1a9e9e6a1aa506244625230881816317a11d693fd205305aa0541858286c10362c1c3608e74806031b9119c0a370485a2888f10c37ed1bfe8d6306b71666831522f2817962fde20324c961ac48d67435b2358c0d680d6e07050386c1bfe4062168c43b20e240e6602002780c3cc885300531015291a148d0b4328032980d340b6e45a382d18f23439a83c9e0b6e45a102d1c168c1e464328034281a940d4f0f1182df517540a9a42a6214d817341e3143112141860b410011a64869a432803298193e0d0b3c550fff032005f08477219881aac43d22f70358a146e297a14fe15321a6e8d3a4328032981a6406ac3c690d0a4685a1940194c0d56034d02db9168c40de23562dba08008a8205cd0204d0c488c9f43280d4f8f1182df51754054c454d22a080a6c204e14d60bae15350dfb46fea358c0d680dc706c58421c52f41c311c3c8d6306b7036080d8c108708e90f5b42840ec78401218a90be4101b4637237ed1bfe8c7c063d0358c1adc0de6035b076e0411c23b91a6e8d3a4328032981a640cc7035602db9168e0b4621e90d32434d21940194c0d3706a902df517540c270c490802420d05f484c3c1001197c0d0a06990238d0a94959205b72211c239e8a8746632328c342434291a1686864328032980ca80d56034d0354c16dc862445a311858ee822c980b243b760fb88b271d9d1dba0e790836340d056c1f571c4b1b7d04004d54a4075131c887b043d0338935988ca60258127d87ff833681a7c097c4260212985d9c2c9839a46220401420091066083615fd08ee4477a1680168e091b047ea1238485c35593b501ab20e78858e1cfb08024435188683280329819b40d3a0ecf8b7d838521ad0ecec358c1bbe2b7a0bb067da208a18aa0de02b7a3b2607344987a2c9c3a888e8742a8032783af2760e24808d6246b3a1ad91ac606b406b7038281c360dff08060406c3aac0bfa498ea1540ea24760420da2fea0c5485f2080da31b91bf68c7a06b1977a8507073483862386d1ac606b40705037f4815475c073d4359d2e844032168439f214840a460293048252e1c0d5646ada194019560cbe06651d5d869921a690ca00ca6064f819880cc004004477211c911c688a6022a199b830404a88920235891ace86b648368358c0d680d6e07090386c1bfe47a61bf68dfd46b181ad01c240e1b2f4711062481080242b9073491c148e0b46b1835981ac40d7b03620369c1b640de206fd81c301c440de706fb8490023e8101b080604c2037460e7b4e7e8475d08240833073f039cc1cec04004477218a93a0e8526051f839a80e68871203a0039981cf48742039b226f81cdc85ec05c1a31b914741d0b424307431382c34ca39ba564a11de890b48c4a5fd0571c1cd11cd4071203a0039981cf48742039b22838168e73d61004862a44270212c2eea89b7451d05fd44c7c100111dc9ce143280327c0cc40ccb0409a23f5107a048e0445822fc2cc88892051501458170689ba425c0e72865d032f81a641cdb459384f00743c564911c6847243250325c08b091a94743a22fcd60c6470100493080e57a14a820188be705f781c311c348e1b46b1835980d6806e806f3037d81af80db306b38378c1bfa0aa74bba847d023ae88330477a634017068ae305d304625137488fe112519e3461f8679c342c1ba00dd186e850a4c0a3f0291039a81cfc04004739839ed0e68871203a0039d81ccc0e7a43a101cd90e7089be0737217b038948b470e47a722510066c46377a8650032d021f112966efe163e39f616de04a605a3071e50ca0065a065f0336819e6087c44538237d13a489d745c3069584bfc1001100488ee43152327c0cc40ccb068f834981aac06ae0409a23f523940adf062f2104818fe11d7463722138109e070c470d2386d1ac60d66035a01ba01b660e0206fe82a9d170685f40bbaa2e9d20c6051a0308039f51ce48c86446102c2d159c4f321ac6384a385c84a604a582d1c0800880242d002d1838720813441e86f9023ae8b7d44198172036a02e0e0c548652465523298195606ac069e0317916fa8c7f02e418a9847722d1c37b89c194453829c8083086564657232bd0ca00ca3032a0198819dc0cbf067b823f511be89d2423009c78200223b9381e8650064f81988102688fd4445822fcb8cc10010c548d320ac922c7c1cfa85a005a306fe410268652465301ab018bc8c7f063721c311c368d63035a038481bfa41861004883d08eba20cc36a0062a45a3016c837de1be72353062a4445822fc124c866646518355c18bc8c7f063724ee4386423b90d388d3a4651832980ccc0cc703561b0a820023ffc377a8650066d033cc1a7c0d4a0ddf81680168c060a0b672274d11441b5005c1a172016fa8bb3069da34f112fe86540655833c8195409c742580813845382d18b67410011004862a464f834dc36900b7d4409a172008240b8348eba37ed1bf88dfd44278358c1acc06b40374036cc1c360aa74637217d014745dd61cf6856c1cf51b9d1cf5195d07632282c3c5420091ce60e7b439a239a80e240740073b039f81ccc0742039b21ce135201ac1441e8475d10661b3e0db382d1c11dc9b0e0200218a9197c0cda0339025f1203a095b0423012c01cdc88e34739217b0163e16db02d0039f518dc9b500830a17c817068e1242a20418d1ac61c0219b40d3e0bbf02ecc4c1410011ffe04a605a386d210ca00cda069f0168036a00b8342e402df51766069c469d2130119460ca6021101998198e06ac32db0dfb46ff2358c1ad60de6037902be92ad62b8e11dc86580331034dc11fa8b7d4445822fc0a8409631095040047ff86c21094c09470737217b036228486022906ca0170685c805bea34dd0ca00cbe066d034f811be8bb3042304c08477a18a91bf68dfc46fea37f91ac60d66035a035ac1bcc0df607118362c1c3606f208c4a242d18dc8ae3428e02d780be4492211dc887c432d219400cc40ccb06ab023f5111665b61ffe1aff0bbf0260935cc0b7d45d9a34dd0ca034fa19b48cdb466e233750ca00ca306530195019be0cee06ab032d819cc067a068103308131c12090d552286808a40a4f446fa274913dc271e0800897c44c12211808440424025802e1835ae8a1a02290237d13ae8cbf4651867a847723ffc3598865003310345c1a8c1719447ea28c816b45fc20cb406720679821f10a1809964cf322639138e8ce24653067882002204d193e8652465521940194c0cab032d033680ce40d32067101ab01a78098e090485649163e0e7d4d5226a9c3550087c42860996848908ee84772251c122421f20c54901d0737217b0352c84a605bea172017068b4606fea31790d680c7f3109062a44be2256c168c0c5e463f99f58200220091006041204a58229c23ae884e04278698d19b48cdb466e233750ca00ca30653019500cc40d07068b834dc1aac0cae034d0330824121592446fa2c7c1cfa9a6d05bea17202ad62e0e11dc8b6f053902a180830843c047ea2d68123c055a0ad10fff0bbf025f113049a514328032f819e60d3e046fa2ecd170c09d644f78271d12cc8cef46518cd78477218a90cc40cd6069b835580d5c096645bea482414e40b860d110106110f4043c0737223f50bd80b5a028b011802d9488df450d832fd0cc08c5e46518329818fe067a034d031b913ac8b6e470d2386d09f00b1f06b301ad0190c8e7d4701037f417b84192195c8caf465181950197e0cf70d0b88df847ea3179143e0a32149f09ef13ad080243152306818a68e1246b1836c81bf6070c080d8681823ae884e042585dd520be680e1004841a04199a02851d0c6e85b18306818a68e1346b3036ec1bce0df704f5242a015fc8a2216a504a613050c6e470d2386d31a08d66035a017d0153c0e0206fe906482530679912f884f6138f11e523e904a604e9a2e184c1456941cfc08024477218a91ce60e7b439a239a80e240740073b039981cf487420743a15b0164e15924284034c91a66869a43280328c194c0c9f03310337c1a6e0d56065d8334c19cc0660066e0263808e488e34cc501cd9333289be0737217b0333e19a042090228c23ae88fd44270212c08c008c205a3039c91cfa8c5e428d031fc18dc8e1a4c68235980be80db313750b4708b1040044772229c08a40813445f88fd8200223b9332684160409a65bccc945ec84c14100111dc8813422c22118121e090e026619528315210d023e886b246b3a1ad91acc06b406b7035f01b660e0206d50386c1bfe101b05fd22a7832ca85ec0be4231b912d40a3a0917994d871522c9c731c22fc08a423f611dc91ca05a382d1811fa8c5e4519022fc4934263c32c417d2136d051c044905f484dbc14680a38656e14140a0e1d8f090b44e5022e84f3427291876324a0800893e31bf0a0f05070edd8260225f10b8812a208b011ca1066208e100488ef46b121ac91ace8d6a435b2358c1acc06b406b5835b81afa0dc706f3037d81c1e0d7c06d9837e81c460d8b0379037fc2eea0ae30c92a20cc325688ba0c952242d27860494323f0c1e2e730b63045d0297916a404f00af908ef45b18462511fc05b0044902e0d192485d21375062a45b18219c24808d6243592359d1ad486b646b1835980d680d6b06b70371c1bcc0df603810383c1c240d7c06d9837b81b160daa070d81bc81bfe108708060406c17f48a9e0c7682b8c23d218f00637228e831e6974d16a5057c457d2117060f418a918f80c7a0af9062a4c74831b91474635e11de862a463e031e80bd80b83457f2263c08b4186530db0400449e825f076f423bd08b80a5e423a22888875c297917068bdb4267186d82b022b0d0b4c110a0e188e1b46b181ad00dd00dfd314118bd080602fed1c148e0b43832358c1acc06b406b10375c1bb80dd33167070c470da1c391ac606b406b581ba01bb60d6706ed02ac8bb4418a917960fb3456e84901313a2fde1ac6376e0be40be3063722e0d2d0e386e1c14870646b181ad01bf60dd305c1a1510553c5d70561c38291ac6358a0d681bd2106404744213082382f9028e817ec8a5e4707235ac6e5c20090c54884e042585dd509b485f204c7a2898637421381096136a10cc208e17ae5d0e1c3631ba0c5486c403860421c24728c6e4361228e80d680dca14bd054630330d6306fd921a831522f28179607ec47dfa49f915ba0dd34a658bf78477a26d909b885d20449224bc119e2c5e2fd6200a0a38242e0c548b6306c101c081c1418280475248e511d68bf645eda2bc81b14849c062f835981bdc0dfa05b10b138bcd927e83742358c1bf6070c0806121a8401223bd0c548b6305c1a2f8c174e89ba461d010a008900c6e45b10242d0bd80b1345a702fd90af0132f1c17080248dd04640becc2f8c30508d6306b781b100e00070c02162421c174e8448082797f78315236081c141239447522fd91b1486c64579017b01acc0d6e06f70387830222c5a12e40be32f630f1a47b90601910cc6042146440ee174e8c3a18dd0802472301d481f16077a07d983edc1e348bbb04351003872301d481f16077a07d983edc1e3487d645dd97b987ff83fad1e4485e00fb10bf6426c04d0861d02fd90bd831ba16bc489e15f88afa463d8c1e82f8056a8401256f42374130c4bef2358c1b040de606fb048e521368d8b449d01ad01ace0de309cb0823840123588848411d911d6845a21d7082346b12359d1ac606b406c10362c91cc25a85c1c1b410da4920746b1835ac12740d62036203618bc541ad91adc0dff17070db606df013904ff43ffc7e743ffc1d8c8ece42f00eda851e8286c13f4861218bd11ba17070d630da10d631b7d0400420a0209c4eb4194033145df8bd6c10b113748d72435a06da85d78b7d83c422c9c761c1fe1164e1daa1f4e8b270ecd0802441d820f04f5418a918a68c524306106589f1979484e509e687a5a251c797c1ba10dd48d6306b5835880d880d860843978a86b12359d1ac606b406c10362c210e23ae2ef818aa0be431ba100488ef4475a11d9119e08d20485a22c8411c384921444c4e169c242e1aac317a13048b9612f90c8a06470b1287090c538356120982f6031b918fe468a1004884b042709ba840125da114ee0a7602a702e0d10468ae2061b0109858b42009154e8ac34545020c8411c2a28bb04358c6fdc42ec8064208d1564088215870ac745fda37711acc382e2176384a1ac61ba20bd831fa124c8a3218bd0f2344a387aa8477a249c1256297a0c548c17202908ef448b0246852f418a918a68c524823a305c19140dfd463721ad070dc39bd137839ba083084724b348cae83152323819142c5e11de8afc49e2057c846e01ce81cfe5aae1c248e1646b1835ac1ac40dfb2e350bfd05ff018000f4487b443d621e71145605020286027d913a6867c43280cf38477a22f111fc0917024510e4836912318477219881996166411fb06d0070905be5131691564629217488084327d0ca486500653033fc0d585ace096c0c3713ff0bda05fb238290e0c8d63035a035881bf60da324630d77036601b58110c5af60e040e0a05ed8bf68907870684012137110a426da10048dfb46ffa358c1adc0d82035b023ad08ec846823590cda466da194019460cee033d0271c4e9c194067fc314d18a48c17030d0c6e863f0c6e83862386d1ac606b40709037f4a0143149215a870c45c1a358c0ba406d022ad0cf306a5018284ebc43a86994275d19e6867a43280328c1aac06802d670bdb05f10bf68257028acb5e42fd917c42e0e0958267e0a18094704be2336919b886500653035581a041209149f067a46518cdb87ff83a0d193c073a0713059f427ea16a14843a3a081b1686c6435a035b81bfa4ee21d045a761bf6916946b1915b88be925885df873687ff85a5c0f248bbe1e350fff05df82f083ed423bd11d6847642340233808b411b412170d8646b581b4822ac84b61707100c17f706b41bfb0eea430e0efe8a65870a8477a18a914260a16270f0d630ded10341bf7062a460183b7127ea314e11dc8b4605a384ccc23940c5e447ea2f7c190c966442b5226b9160659a216b440ee140c0a2b149f0ca3197f09f302e70c2f836801ad88fcc2d6849341ce82b8a89c3052d0296c14a40a560b18a1118111c0e660737259550c9446a62c9215a44ae6847082728130b0911a56490bf00d3243280355892ac100111dc95bd08be84fb027280e874ac92283c1a648d33434d2194019460ca6064f819881a6e0ce6066e0204d11fa887a0287135f87330587511b815bd08be84c95211813ec09ca017e02b4a15924699239b91d0e86500507819881aac11ca269d062a4af2a1928192e0a4a0904a3a1d1aac86ac439a247080ca00ca6065f019482bd010b40200223bd0c54939409dd04c2c20c2922342392238d1c248e1342fc02fac11440d6306b301c301c4406bc06c781c402bd40c6e46198324916bc090b42d0046a5123688bf0443a1048409c305c0b4031fa0800885b042f8813847725734272815924699234d90ca00cab039a256911cdc86620665819d01aac0d03050704185168e0e12447ea358c16b40dbe2585062a46fda37f51ac606b407090386c20f856921ccc56d20a5c108c201908d32b7304ae051584fa861e028dca4b41ba1214449ee0bd80a2613450c3c051b8140114bc851009c915a146b12359d0d6c8d63035a035b81b040d8b070d837fc2472100c08e005691192e3a1e1d0e8734450795548ac82324c193c052e080621c311c36908c06b181ad00dd00dfd0743a1cd1141e546e16dc8b5a2977062a4ab003a1d214a156b0830a4ee8261613ec07092384d0e14930c439a2358c1acc06b406b7835fc0dc406f6037e01c000e180e22070301c401b94146a4447051b518be0c1705c1a1510186c10832919062a46fda37f520f28d63035a038481c360c524629a30cc821c30fc192e0a0f0aa9a37ed1bfa8d63035a036081b161239039a22c9caa5454850dd086ea4a500358c1ad606c406c3052412a32152d45ad028bc16dc8d32434d234d90ca00ca606558332c0ce80d07068b81a981aac06ae06a90340c124c93650527a118018bc8c7306252311d17561862299494bb44af0216c1a64869a4328032981a6e0cdc026022ebc9ab44c312a36073449d904ed8a8bc35986c1c2c9c29f08446044714ca8a69853d82a240734459394f88477a18a9276412394a5d242301b0486c246b181ad01af606f60711037281126844a454502348125c092f058ba29791706922705cf8502c6374200929dc42420e0c86b40361048e40e688b270a7704234a05420f429948b5a051782db917068d32434d217200ca00ca60665819d01a0e0d17069b81a981aac06ae06a90249926ca0b7d42300186018bc8c0a188f044402230223829940734491ca52e90d8486b40e0d0400447722c9c29768d32434d21940194c0c9f065e019880cc00813447ea217c9144470c5b7423bd276412394846036091b0686c246b1835980d680d6f037101bd80df8070007030372829428a8a0469010b1170685d20a0b850a0485c424040141ba10dd48d6306b581b101b0c14920399048e4260a3b76244e0b174501a2a284bb42c9c1c4c12390e690e66071301d08a44c200911de8b6328ef08024477a18a916c60e7b439d04fb00e68946a4447051b518be0c1705c1a1510186c0aab429e0208d282e090b45b10289c169c0b17463f210a80be8418e0c548c6e463f91a98401218a9289c8cc646652328c19560cea06a7035781ab612090932a2d4c0b580c5e4637831b918660b8342a20489d17c40b17451b828ec174e842a11b5080248482200911dc88ef431522d8c15140b83461b0505c12168486047ea2d68145e1428452b8245828668c5f060b831f916c405f4058ba10a85d3c18a918dc8be205d3a2fd912b6097305eda39c91324046027ef080243152507c18dc8be205d3a2fd90854104017b7062a45b18317c144e0b62052f22c5d08d828f211de862a446b02c5d1254092f024c02d7808588a5e463722e8818fa2fda10048e0a43832358c0d680d6206e98420c411c4fd862941fc916443f4e0cf827ea1946355e100484764475a22c808d0208e208e2fea2796249a186e2e0e10048e12470ba358c1adc0d6203620361c210e49ce2380119909ef842b51c248d63036204f8c210e495a100488ef4227022784754200911de870c470f2358c1adc0e1203630314918a68b8345d182aad15ee0476447522278843c39f5163e1cd208c8249a0ccc8ccf4651819500ce00676026304d4824608bc8477a2d8c125416c21c14870646b181ad00e18070a215b06c446b19062870f10ad85f30bf68362246d11ac608d2211108024843a1270127406c446c52362d1ac60d66035a036081bcc0df6035c035f01bdc0d6706f181128272c0823446902a28085888ea4555a2bc824662c5a116e118e11d509bb02700270c09c40a5a052d829581c4c4e2e09742e9e1cfe0736439d138086b58e1687a52306808b80c5344f32384d1acc36ee252e8aff095a04c4511b81313083084c84263a927b084604c950bf0071203a001d081cde8e6e473da3a1d1ccc0e73073f039e9192e0a0f02da135585ef83219135c856a46110257854341001088c0813425201329133489a702f4025f517562df611dc934f444704d310ca00662207705b209a62194099a423bd0c548cff02d004ccc149e850c039c2117008ec8d8246c1a358c1acc06c4035e0363c0e2013350637231fc2352848e26530c1b18fd0662265b0a2f028c11a982870a4f86518ce686b301c4063f432f01996067406ab12898485a246d211e221e12942df621741223484da40d06b14200911de8add098d930d8743a2c8873e442e80dd086ea46b1835ac1ac406c406c310c0870ba42d886a44c20260e073445918e7c856e842342ab41ba91ad60e1620c309370e691303039a22c9c743c252896b4470024e410614911a49f81c248e1342fc0358c1acc06c4035e0363c1cfc12f31cf70b4e18fd0734473981c48141c0e6625db0ca60cc10e6a03a001d081cec0e6f4737239e90b64125546ab2355d0d588d5b43280328c194c0cab067f819980ca40cca05b392d584a3097c84ad897c8200223b911de85a005a3823f5091c088e05178242d149e89264286022fc0e708813445d01048110e246e145e0a4f449322878117c0460062f239c917be061c0501a256c4d742f18178e2b4e100488ef42270227808a00903095183a29164e0ec24830a38491ac606f605c1a30d80a882c5a0c548b63023b236091ac606f6037e02e0d0a880b13458b2322c5b14200911de928b422703abd16360b1f058f01d591d148ec248cc8476893322c7873ec23b9168c0b47062f223f50a300bdf04d722499203e095e11950add24150652102706ea0aad0802437421ba91ac60d6b06b101b101b0c1182235b06e843752358c1ad6070c070b10ad86878345c1aac0aaf062f22f7c569c497473ec2d1818bc8bdf028c026b9203e0c8645cd8c2f858d82c7c0e688e87473e24700233212471005062a4830a38491c268d6306b301c300e2005a005a30317918fe10ae18dd0c33192511a1235b11f409200ec686810a4f8559238291ac6375e2148200a11dc849005ad8238d18bc90ea197d108708c1109b89171223838601c1880c435ac369417485c1c48704774455923fa262e18742e9e1ba68dd6435a035b80e0c0da622bd08a323a50c3a05f10c9282002298c2b841650243e2aba1f8c91c31f77080242ca1213853b882385a1816888d341ba11ba68d63035a01c300e0c4836155c9184029e082383280cbe82310813835a0dd38271073685fda40b45fd4165014ec2aba0c940c9618bd08ef436821b491ac60d6b036203618210e090b446788eb84012254c1706896e1047080248ab2262d12d604aa10470802421b010d0411c23bd0c548b6305098142809000482049d8a5e83152314d2218104417ed059823850fff0685834fc0a98854a45c385da868521a190ca006540331033088e7c251c4e9c20091046886f46b12358c6b9c11c108e48a07119708ee42392238d0910049011fb08ee45ad016b08c9417705c1c20092032886b200505ac235306b64807035891ace8d63035a038481c3642b61bfa917d435a0362c843c358c1c24314a100486c446c5a358c0d680d8206b3811d9116e208e16ae0b56047722d1c168c08fd462f233291956356e168c317a233208eb48c1211980d88905706b183848856c36091b0e8d6306b701c301c2e42b61aac08fd42d20c5e88ab225b85c1c2b740a780aab48c4a2c3c571c18a916c6428209c4457a18e40c8218bd055645458b838477a23ad08ec846620a106501a4d08024477a37ed1bfa8dff46b181ad01adc0d8206c581ad811d68476422d022dc1216846610470c7d0a2906d00705115e8401237ed1bfe8d6306b7036080da006b6023b2262d1074208e17f4915645d10b838401236080da008eb4215013884c54358c0d680d8203740362c0aac9087042b08eb82ab22fe90ba02e0e10048e0a43832358c0d680d62036201b081ba644ae10048dfb46fea37fd1ac606b406b7036080dd00d8b035b112b840121c311c368e1e46b181ad01adc0d8203740359c0d8c0aae4411a421c88cc1b111ac6382a0b54110d48140b6e8401238491c2c8e1746b1835ac1adc0d6203750361c813420ec23b420090d840dd30475a21582ab438290e0c8d63035a037ec0e14411e0b542b3e1ac486b646b1835b81c240dff208f0d62435b2358c1adc0e1206ff90618477234291a1686500653019881aac069a087902db90b440b43047ea2d6c62f423b90934093611fb0d1706ab02b3d0b58317a119e242e0ca0355a0c548c8a0647058a832a0d53824c0b62851e0a5e8401223bd116c08b3212908024477a1c311c368e1e46b181ad01adc0d8206b381b188604200911de8e12470ba358c1adc0d6203620361c8604200911de8dfb46fea37fd1ac606b406b7036081b1606b60475a11d9104688cf210906e846b1870c846902a2811d690230aad0d6e0469102186fda37f51ac606b407090386c83e4305c63f418a918a68c52460b84104637418a9182e0c7c15fd10820c5508670435882386b181b10843c2be915f88c7b16a50a4f451788fd8401223bd11d68476446781168116e090b4411a362d0d68359e1046853c0555a15105c1c1c3120ae8d63046783608475c23bd0938093a121708b21217053c15570e0a43832358c0d68070c03850314d18a48c1720cb062a46fda37f51ac606b40705038481c360bf64629a3149182e41220c548e0a43832358c0d680dfb038601c28822c30cc63742e0d186c2e9e1c240c52461b0b83860b817b018a68e1246b18369c1b64098f136f08ef4386238791ac60d6e06c101b1881ec1168485c23bd1c14870646b181ad00d8806c2207b0c8a18dd0c5245cf8b838629a410818f431ba18a48c3217070512058ba192052f4242d08b411da168e23f61a4c0d5602c122d5862f42e9c5c1c19406994358c6c14223847ec18a914bc8932463e83238637418a917ae405215b42b4a20362fea119c242e1a6486501a2f0823423b220ec557436191ad61baa1b0e23ae17ae31ba145604ae135d050c04a3899a85f18b8384de901285dd0b83831522fed17f485ec05c1a2f88637428ac095c13521004895320070d6e1bff0ca6198f062a464d01938637420091316898a44a9812d012d40b834411a37fd1adc1ada

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21718 25813 == pos 8 ||| neg 32 ||| neg 46 ||| neg 48 ||| neg 49 ||| neg 61 ||| pos 72 ||| pos 92 ||| neg 96 ||| pos 103 ||| neg 113 ||| pos 114 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 32 ||| neg 46 ||| neg 48 ||| neg 49 ||| neg 61 ||| pos 72 ||| pos 92 ||| neg 96 ||| pos 103 ||| neg 113 ||| pos 114) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21718 25813 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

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
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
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
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b46 : CertH5.Sinz.extAssign p w 46 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b92 : CertH5.Sinz.extAssign p w 92 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (92 : Nat) = CertH5.slot 27 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, false, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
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
  have b113 : CertH5.Sinz.extAssign p w 113 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (113 : Nat) = CertH5.slot 48 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b114 : CertH5.Sinz.extAssign p w 114 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (114 : Nat) = CertH5.slot 49 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (49, false, false) (by decide)).mp ⟨i, (coord (q i) 49 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b32 b46 b48 b49 b61 b72 b92 b96 b103 b113 b114
