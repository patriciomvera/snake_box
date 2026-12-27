import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (leaf 9866092675) (.fork (leaf 13087318147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))) (.fork (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595))))) (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 81922811273347))) (.fork (leaf 90718904295555) (.fork (leaf 81923079708803) (leaf 90719172731011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)))) (.fork (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))))) (.fork (.fork (.fork (leaf 21441483431939) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)))) (.fork (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 83022725570691))) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))))) (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623)))) (.fork (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743))) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621))))) (.fork (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981)))) (.fork (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521))) (.fork (leaf 40134926082057) (.fork (leaf 79790579942186610048679940) (leaf 79791760533807327459983364)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404)) (.fork (leaf 79791760605869320014209030) (.fork (leaf 79791760605869320014209028) (leaf 84122371432583)))) (.fork (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 92919001325703))) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581))))) (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941)))) (.fork (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481))) (.fork (leaf 110512261243017) (.fork (leaf 118482109776551452418818180) (leaf 1138699)))))) (.fork (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149))))) (.fork (.fork (.fork (leaf 42332338626565) (leaf 24740957921293)) (.fork (leaf 42333143965709) (.fork (leaf 24740957888517) (leaf 42333143932933)))) (.fork (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252))) (.fork (leaf 81000833945388945089052676) (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136196747268))))))) (.fork (.fork (.fork (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669)))) (.fork (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 1171471))) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 43433863536647) (leaf 81604190059559036492267526)))) (.fork (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723237347941498886) (leaf 87420906365063))) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759)))))) (.fork (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 113810124955783) (.fork (leaf 113811198697607) (leaf 1187857)))) (.fork (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))) (.fork (leaf 88520417976457) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680))))) (.fork (.fork (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 29138736029701)))) (.fork (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))) (.fork (leaf 99516339658901) (.fork (leaf 99516071190661) (leaf 122109330011296305306026116))))) (.fork (.fork (.fork (leaf 122109330011298504329281668) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 30238247673863)))) (.fork (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))))) (.fork (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 118209782210711) (leaf 122712686017380005652349062)))) (.fork (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 48929945346069))) (.fork (leaf 48929945346057) (.fork (leaf 48932092846103) (leaf 48929945329673))))) (.fork (.fork (.fork (leaf 48932092846101) (leaf 48932092846089)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 123317222723171364021371016))) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571))) (.fork (leaf 6107144219) (.fork (leaf 2080595987) (leaf 3959676955))))) (.fork (.fork (.fork (leaf 3959644179) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 10537361547) (leaf 12550643867)))) (.fork (.fork (leaf 14698127515) (.fork (leaf 12550660251) (leaf 14698143899))) (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123)))))) (.fork (.fork (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883))))) (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122606352326811) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))) (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657))))) (.fork (.fork (.fork (leaf 53330676293649) (leaf 106113677910169)) (.fork (leaf 106113677910161) (.fork (leaf 106113677893785) (leaf 106113677893777)))) (.fork (.fork (leaf 106113677861009) (.fork (leaf 1335331) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))))) (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))))) (.fork (.fork (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))) (.fork (leaf 125905424130181) (.fork (leaf 125905692565637) (leaf 126943852662114104741478532))))))) (.fork (.fork (.fork (.fork (.fork (leaf 126945623585576177102004386) (leaf 126945623585573977877397636)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 56628003266567))))) (.fork (.fork (.fork (leaf 56628540137479) (leaf 88859811120685952419553314)) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))))) (.fork (.fork (.fork (.fork (leaf 127550160291368085293949090) (leaf 127550160255335989672951942)) (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489)))) (.fork (.fork (leaf 57727112241189) (.fork (leaf 31338833174537) (leaf 57727112224777))) (.fork (leaf 57728185999369) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))))) (.fork (.fork (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 101716168335525) (.fork (leaf 128104447402149) (leaf 128152926073696271925018760)))) (.fork (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864))) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 95119232770189) (leaf 103915460010125))))) (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964)))) (.fork (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 61026049810471))) (.fork (leaf 34637770743823) (.fork (leaf 61027123585067) (leaf 61027123585063)))))) (.fork (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 105015105904807) (.fork (leaf 96218744414351) (leaf 105015105904783))) (.fork (leaf 105015105872015) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))))) (.fork (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957)))) (.fork (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085))) (.fork (leaf 106114751783081) (.fork (leaf 106114751783057) (leaf 106114751766697))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106114751766673) (leaf 106114751733905)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661834773))) (.fork (leaf 64325255864341) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568025196665124454420)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702859460787) (leaf 134702322573461)))) (.fork (.fork (leaf 134702859460773) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220))) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 1499191)))))) (.fork (.fork (.fork (.fork (leaf 34638307680295) (leaf 34638307680279)) (.fork (leaf 65425170161715) (.fork (leaf 34638307581975) (leaf 65425170161687)))) (.fork (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126))))) (.fork (.fork (.fork (leaf 135802505322663) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569))) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (leaf 94300641405253634983526424) (.fork (leaf 106115288719529) (leaf 136902151184567))) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 136902151184565))))) (.fork (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))))) (.fork (.fork (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))))) (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (.fork (leaf 1564735) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (leaf 69823350956079) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))) (.fork (leaf 4362592289) (.fork (leaf 4362575929) (leaf 4362575921))))) (.fork (.fork (.fork (leaf 4362575905) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601))) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225)))))) (.fork (.fork (.fork (.fork (leaf 12953559217) (leaf 12953559201)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433)))) (.fork (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281))) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))))) (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55530236715013))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125907571875973)))) (.fork (.fork (leaf 125907840311429) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676))) (.fork (leaf 1630279) (.fork (leaf 56630151028807) (leaf 43435608825863))))) (.fork (.fork (.fork (leaf 56629748359175) (leaf 56630151012359)) (.fork (leaf 98531217821732469624815622) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)))) (.fork (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679))) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023109831)))))) (.fork (.fork (.fork (.fork (leaf 118211393151111) (leaf 1646665)) (.fork (leaf 48933166964805) (.fork (leaf 57730333745221) (leaf 48933166948361)))) (.fork (.fork (leaf 57730333745161) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))))) (.fork (.fork (.fork (leaf 128106595147973) (leaf 128107132035271)) (.fork (leaf 128106595147913) (.fork (leaf 128106595131529) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352))) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 50033081294923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498)) (.fork (leaf 138430640403998419151503498) (.fork (leaf 138430640403999518663131274) (leaf 1679437)))) (.fork (.fork (leaf 42336231399437) (.fork (leaf 51132458688525) (leaf 59929625468941))) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))))) (.fork (.fork (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932)) (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 112713566560397)))) (.fork (.fork (leaf 121510062301381) (.fork (leaf 130306155323589) (leaf 139035177109791426989342916))) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)))))) (.fork (.fork (.fork (.fork (leaf 139035177109789777520525452) (leaf 1695823)) (.fork (leaf 52232104534087) (.fork (leaf 61029271330891) (leaf 52232104534031)))) (.fork (.fork (leaf 61028197556239) (.fork (leaf 61029271330887) (leaf 61029271330831))) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))))) (.fork (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)) (.fork (leaf 131405666967751) (.fork (leaf 122609573945487) (leaf 139639713815582235803861190)))) (.fork (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803828366))) (.fork (leaf 139639713815581685712470158) (.fork (leaf 1712209) (leaf 62128917192783)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62128917192781) (leaf 62128917192777)) (.fork (leaf 62128917192721) (.fork (leaf 114912858317001) (leaf 114912858316945)))) (.fork (.fork (leaf 114912858284177) (.fork (leaf 114912724066449) (leaf 140244250521373594172883144))) (.fork (leaf 140848787191137255437123730) (.fork (leaf 135804250415303) (leaf 135804116164807))))) (.fork (.fork (.fork (leaf 135804653068487) (leaf 135804116066455)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))) (.fork (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 142057860602720521998090390))) (.fork (leaf 1777753) (.fork (leaf 66526963769417) (leaf 53332287234073)))))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 103972048106303450790821912)) (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033)))) (.fork (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 67626206978075))) (.fork (leaf 67626341195803) (.fork (leaf 67626072629275) (leaf 138003542139035))))) (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725987057741)))) (.fork (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 139103053652125))) (.fork (leaf 143871470702081848601379020) (.fork (leaf 143871470702081848601378972) (leaf 1826911))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69825498701903) (leaf 53332689936415)) (.fork (leaf 105785658223678075989245982) (.fork (leaf 140202699579599) (leaf 122609976598687)))) (.fork (.fork (leaf 140202699579551) (.fork (leaf 140202699514015) (leaf 144476007398866557538517150))) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690018385))))) (.fork (.fork (.fork (leaf 53332690018337) (leaf 53332555800657)) (.fork (leaf 53332555800609) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184)))) (.fork (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))))) (.fork (.fork (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 16309330147))))) (.fork (.fork (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 16309346531))) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57731139264549) (leaf 59930162520133)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205)))) (.fork (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))))) (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (.fork (leaf 1892455) (leaf 61029942616163))) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279)))))) (.fork (.fork (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))) (.fork (leaf 135805324288227) (.fork (leaf 128108608643239) (leaf 135805726941411))))) (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)))) (.fork (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913))) (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227529))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129454227497) (leaf 66528037642281)) (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593))) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185))))) (.fork (.fork (.fork (leaf 147497805479605312215908520) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))) (.fork (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989))) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605)))))) (.fork (.fork (.fork (.fork (leaf 62129722466349) (leaf 139104127590605)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)))) (.fork (.fork (leaf 1957999) (.fork (leaf 62129856897103) (leaf 62129856897071))) (.fork (leaf 69826572574799) (.fork (leaf 62129856700463) (leaf 110621361574202983892762670))))) (.fork (.fork (.fork (leaf 140203773452495) (leaf 131407143362735)) (.fork (leaf 140203773255855) (.fork (leaf 149311710749391465442230446) (leaf 1974385)))) (.fork (.fork (leaf 62129856946281) (.fork (leaf 62129856913489) (leaf 62129856913457))) (.fork (leaf 62129722695761) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (.fork (leaf 67627683438643) (leaf 138005152948451))) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603))))) (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867109)) (.fork (leaf 68727597867061) (.fork (leaf 66528306044981) (leaf 68727329300533)))) (.fork (.fork (leaf 112434528969722038816768052) (.fork (leaf 139104933028069) (leaf 139104933028021))) (.fork (leaf 136905641205941) (.fork (leaf 151125025714356761367576756) (leaf 2023543)))))) (.fork (.fork (.fork (.fork (leaf 66528440279095) (leaf 113039213253971786519593046)) (.fork (leaf 113039213253971786519593014) (.fork (leaf 113039213253971786519461942) (leaf 113039213249465437307715638)))) (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))))) (.fork (.fork (.fork (leaf 2039929) (leaf 66528440393817)) (.fork (leaf 66528306077785) (.fork (leaf 66528305946681) (leaf 66527500640313)))) (.fork (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775456441) (leaf 136904835801273))))))) (.fork (.fork (.fork (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 8389615707) (.fork (leaf 8389615675) (leaf 8523833435))))) (.fork (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 17114833147) (.fork (leaf 16980599003) (leaf 16980598971)))) (.fork (.fork (leaf 17114816755) (.fork (leaf 17114816731) (leaf 17114816699))) (.fork (leaf 16846315739) (.fork (leaf 16846250203) (leaf 16846119099)))))) (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797)))) (.fork (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))))) (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243728991) (.fork (leaf 69827243663455) (leaf 69827243532351)))) (.fork (.fork (leaf 140204578889967) (.fork (leaf 140204578889919) (leaf 154147487882384119948886206))) (.fork (leaf 141304358969537) (.fork (leaf 141304224751809) (leaf 4210947))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4210951) (leaf 4227337))))) (.fork (.fork (.fork (leaf 4260105) (leaf 4276489)) (.fork (leaf 4309257) (.fork (leaf 4227341) (leaf 4243725)))) (.fork (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345))) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))))) (.fork (.fork (.fork (.fork (leaf 4342033) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4276501) (leaf 4210967)))) (.fork (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))))) (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4227357)))) (.fork (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4227365))) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373))) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4358445))))) (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4210995) (.fork (leaf 4325683) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151))) (.fork (leaf 4276537) (.fork (leaf 4211007) (leaf 4260159)))))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))) (.fork (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4276549))) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401))))) (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4211019) (leaf 4292939)))) (.fork (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789))) (.fork (leaf 4292941) (.fork (leaf 4309325) (leaf 4342093)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4227417) (.fork (leaf 4260185) (leaf 4276569)))) (.fork (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4292959))) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961))))) (.fork (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813))) (.fork (leaf 4211047) (.fork (leaf 4227433) (leaf 4260201)))))) (.fork (.fork (.fork (.fork (leaf 4276585) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513))) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))))) (.fork (.fork (.fork (leaf 4260215) (leaf 4276599)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4227453))) (.fork (leaf 4243837) (.fork (leaf 4325757) (leaf 4407683))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))) (.fork (leaf 4563499) (.fork (leaf 4424069) (leaf 4440453))))) (.fork (.fork (.fork (leaf 4407687) (leaf 4424073)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4440469))) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4424089)))))) (.fork (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))))) (.fork (.fork (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4424101))) (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))) (.fork (.fork (leaf 4555181) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117))))) (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4555191)))) (.fork (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4424133)))))) (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))) (.fork (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4424141))) (.fork (leaf 4440525) (.fork (leaf 4538829) (leaf 4407759))))) (.fork (.fork (.fork (leaf 4456911) (leaf 4424145)) (.fork (leaf 4489681) (.fork (leaf 4407763) (leaf 4440531)))) (.fork (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4407767))) (.fork (leaf 4456919) (.fork (leaf 4538839) (leaf 4424157))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407775) (leaf 4456927)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4407783))) (.fork (leaf 4424169) (.fork (leaf 4506089) (leaf 4440557))))) (.fork (.fork (.fork (leaf 4407791) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))))) (.fork (.fork (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959)))) (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))))) (.fork (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067)))) (.fork (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560))))) (.fork (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14227767307)))) (.fork (.fork (leaf 14228217940) (.fork (leaf 745483) (leaf 1794059))) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 1925131)))))) (.fork (.fork (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739))) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))))) (.fork (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187)))) (.fork (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796))) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))))) (.fork (.fork (.fork (leaf 13825064979) (leaf 13825630286)) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 745491)))) (.fork (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195))) (.fork (leaf 1925139) (.fork (leaf 1925267) (leaf 942099)))))) (.fork (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696))) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))))) (.fork (.fork (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 113259898847256)))) (.fork (.fork (leaf 116558433779736) (.fork (leaf 10201292824) (leaf 14698086424))) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203)))) (.fork (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))))) (.fork (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))) (.fork (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))) (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358)))))) (.fork (.fork (.fork (.fork (leaf 14227767331) (leaf 14228414548)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))) (.fork (.fork (leaf 1794211) (.fork (leaf 1925155) (leaf 1925283))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))))) (.fork (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520)))) (.fork (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776))) (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 113260972589096))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116559507521576) (leaf 11275034664)) (.fork (leaf 14698217512) (.fork (leaf 15771959336) (leaf 11275231272)))) (.fork (.fork (leaf 16308830248) (.fork (leaf 95669054717996) (leaf 98967589650476))) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636))))) (.fork (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 113261241024556)))) (.fork (.fork (leaf 116559775957036) (.fork (leaf 11543470124) (leaf 14698250284))) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 16308863020)))))) (.fork (.fork (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126))) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 11677687854))))) (.fork (.fork (.fork (leaf 14698266670) (leaf 15772008494)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 100067638165556)))) (.fork (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 15772057652)))) (.fork (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12214296630))) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478))))) (.fork (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 12214558774)))) (.fork (.fork (leaf 14698332214) (.fork (leaf 15772074038) (leaf 12214755382))) (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499)))))) (.fork (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907)))) (.fork (.fork (leaf 13691740236) (.fork (leaf 13825065019) (leaf 13825957966))) (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 1794107))))) (.fork (.fork (.fork (leaf 1531995) (leaf 1925179)) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 745539)))) (.fork (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))) (.fork (leaf 1925187) (.fork (leaf 1925315) (leaf 1990723))))) (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 112163608428616) (.fork (leaf 113263120072776) (leaf 116561655005256)))) (.fork (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 15772221512))) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 113263388508236)))))) (.fork (.fork (.fork (.fork (leaf 116561923440716) (leaf 13690953804)) (.fork (leaf 14698512460) (.fork (leaf 15772254284) (leaf 16309125196)))) (.fork (.fork (leaf 116562057658446) (.fork (leaf 13825171534) (leaf 14698528846))) (.fork (leaf 15772270670) (.fork (leaf 13825368142) (leaf 16309141582))))) (.fork (.fork (.fork (leaf 14227824724) (.fork (leaf 14698578004) (leaf 15772319828))) (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 1925211)))) (.fork (.fork (leaf 1925339) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 1925235))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fbb043d859ec10760a3b059d87f6c110e1da70aa0830cc2e120a750bd24c9a6681238209134c7fcc3a16080b05858596c2b3627509434c3004450216289034c7fcc13013fa98624820a414c21fbb041d822ea57530c010bde8808415e2083b0f5d8289c3c7615fd063d8291c2e0608290430827324d5315331904878cc2c6615930ea9821ca595320b1056d4d2a610521fbb0b3d820ec16760ba70ed38ce225e53080105de82ce43a720b7d04c088ca62b363d2985858742a5a531e3b0fd38c8224a5317891c94c2c242e122c809894c208c16f921298fdd859ec10760b3b05d38769c64121f530b19488a62c520829061485e243a1216689c14c7de43c0a30299f78830aa40531f890b344ff261016165a97e4c56ac3b56080b05058596c2d36275091e4c29242cba082896e4c54746b9309310b7849726123a39c9863882bc2539308010f8c87ad410d60a6b04058782c3fe60a2b0a7c88b263ac20ae104c04b3265e921f790415828ac10161e0b054d8256c4ea12f4984008d5244ea20a9b0acd8202c1616082b0e858b9226a9308010b2d8256c10161e0b0ff9828ac5c9309810fa0853e24c93080b058d4e9261016150b054d8556c4ea13c498fc4820a258931dd90aec891262bfa38498fdc855025093166b05098542c2ab53f898fed858ec10761e3b0b5387e9c671332090b1948e26180217bd18c4857f43f420a2714c4cab4410513189860085ef46e12095d0bfc88cc42bfa0bd90f41855043fb6163b041d878ec2d4e1fa71844cc8243c6520898aa0820c42cd12f098618822126e13095d199849c2616c216e104c04ac26641217749984c2ef410d60c6b04058282c15361e8b059582df417a20ba30e824b8262ab636098f5a8542c2cd53a098b3487ec443a132098a9985fcc17e608729604c23642e4934099c408789a48132ef10a8d4e0262f7a15fd18388ffc24013083b055d4ffc62c5217bd0afe8fdc42c4e1e2705d8828ec3c7617710e83855ec2c6217051b684c7c618a6156490f8c596c14253ef1850582caa5de30a0b0b4d4dbc62bb21dd91db84ebc677a215409578c78ec3c4d32f18b1482aec2d76083b051d879ec2c0e1669046a8221241e3085305be4fdc6180217bd0f6c8276476e3154115b8c57f466e31d3b059d8549a7ae30c010b1487b8c167a1ef904fd857ec3bf6083b051d878ec3fb608bb0f3d8541c3e761f7b0f5d82b1c5b62154105d88fec260e30abb1038c20ec144d3fb18bb882bc4796216310498859a43a3a0b890576829825b630c010b1487b8c167a0c3116c885dc42de20a21063887ec43a3a166904d68235415d13cb18b1485dc4198a1631051a859a251630a0105e84c2c63d7616f09058c2df47e63080b054d4bcc63fe6080b0f8549cc63c0a0905043182f42666322d1131848cc61802162905138789c2a4e083b0f1d82cec15761fbb0abd874ec406126318600858a413f61dfb05fd820ec3c76153b0fed879ec3d760a7b1018c550410520c290be08c7424fa309fb05fc4ef463fb62bd1841d827ea67a3090505098f74616560a0b0f2d4d7462cd20a050ebd854ec180d31d18e848864243a316290f3d8541c6da31669051a85d1275a30a271568c20ec3f7532d1841d8541a45a309fb1da08b34610761e7a9a68c76e42bf924d185138789c10761e3b0fdd855ec5ea308291ba8c2e242cd12751902882ef276a3156305be4ad463f7215fc99a8c5ef42e4615230afe4b54610020bbd0fa685d346ca20c4304c087fd416f92e518f0e8ba026ca30bbd0ff98742c10160b0b0fb58596c2b36174d06098284c18860c0305be4814618260a130ab18768c16f927918adc82fe277230abb15c8c20ec3fb5339185de8570c2f860b7c96c8c58a418621e210bb8874243f62166890c8c59a4183217709748c28a412661d5d05ae826f2552315a305be4ca4610020bbd04c8856445c0209c516b08af8413021ff306058582c3a16080b05058782c16161dcb041587dac2cb61fcb0bb582b2c2b3633611bb08307414460c130509880443f7a0c0305018cb0439f208f90ef285a342ec61eb89008c2ef416fa0a43047c853e43fca0ad895f0c2004177a09910ac88b8045ac209810ff98582c3a16080b0f0582c2c12d61f6b0b2d82b2c2b363361060e8288c18260a131b6082e8c6ec20b7d062183034658137618514824cc11660cb306544cd86145209bf052f832a25ac3080105de823d419ea179f0eef8d0046582080b0fb54d986180228610614831ec14f61e3b0a9d87aec2c8e16f1041085f3250c30c010be0828847f4316f11a1085f326f430c010b1485ef4167a08290fdd831ec14f6167b041d878ec2a760b3b0fed8771c104e0a270f5d82fec3b4e15410bfc82fe43f820bd90b7885dc42bfa0ac30b61856742c661e190b7682fcc3a792b218b1485bc415e21e311690c76c42cd1352186008a88410520c7b053d878ec2a761ebb0b2382bc42f420bcc9510c30043b4208611e10c2bc4179a34218f5d890863c760a469c10c5ef43a461e230afe4808618020abb0fdd82bc43b4208289de0c7f6c2c76083b0f1d82aec3f76157b12e0c20a4185216290b7882bc419d20c190b344db06103a086305094eb062a3a0a0d0be64cb06183a0a2305a64f306180217bd1b20820ec3fb61e7b051385504768217f91ba0c2c8c124615fc9da0c30042c521dfb05fd878ec2a761ebb053d820a418521da105c485dc419d216689b20c30043f7609fb041485fe43df209230fd08e1042a8124418a9d82fea708317bd0fed874ec10760b3b04fd8549c2ff20b230afe4ae0614621709061485ef43f76087b041d828ec144e1f3b0afe824343c412e818600858a415e216f10bd8821c445030a310f188b2062a8216690b1d8e2063c76157a9440c5ef415761ebb041d878ec144e1dfb0bfc87be42e8617230afe4f4062f7a1533065187a8c190a0bae9480c30042c521e5104a885dc25c030801051487b3c2b9e0c2f04c0888061952160b1600c782c159534018400828a43fe608cb04c0878fc1951) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16a70ad3820ec2a761fdb05fd8a0d667321540981ac20ec3c7609fb0b1d8789c2ff23bd58aa082f642bf933d584c2831d42ee13dd58ec882cda5bab0a270afe4d756107616a692eac97642ee139d585e287f142a5d31d58ec88264415ed3ed5844a854542eed36d5844d8542c2ab62124956ac56e42a8132d5840082ef4137a1e6d0bd18204c3cb60a0b0ab5877ac165a08ad0ffe89d562d82080c9daac5cd4126a176499aac2ef43b861fc305be82a6c10160b1b0b2d8849413c62d149f2ac20043e623f8504c0833843ae12a558fed830ec10760a3b05038741c48ab168504da8231250ab08010eb8823a43e92174106084de5610020bbd0bb18558c16c609e31352833bc16fa1fc30bfe87b7416e61dbf0b9a824d43aaa15550f2a876443ba20a251bf2828042b3e0ab918f84e256137a0c3d0b36822b42bd61deb0bf58202c1416150b046587e6c2fb622c4968ac2ef43f860b7d054d8202c2bd61edd0ede859346c2b09bd0b3682cb2742b0a29046587b74137a0c3d0b36832a4165a0b690bf582dcc2a1617da9ff2c584414020a109bf2c26e43faa0bf919c287d1267cb0801051482ef4119617a304098796c141609cb0ab5877ac3dba09bd0ede832b4187a164d0ffe832a43aaa08e91272c2704101938e58b758206c1536082d1c624fd9610020a2905de82c6c2e361f1b044d8202c14161e0b0a8587fcc119616eb040d82a6c17b6085b0fc58556c105a33910ab88e3141682156304f1826042c4617210bfe85db4187a0ca9194282da416e53ba5840082ef43b861fc305be82a6c2b36080b05858762c3a1609710ab882d046d4b156104c049a96177a156304f182df43ffa3ca58f6e832b2594b08cb1a52c32a4494b0c3d1c52c7b74137928a5851482ef4187a166d065482b2c3c161e9b05be87ff4464b1edd05964f49614523e25061e832a41196292584058c4962cb621258bd18204a7c4b09bd0e96854b4102608ed1512cfc142cb532258aaa82412444b0bbd040982ff416fa17831fe28a3e4181626c50b054ff1612662dc5060d8282c199623c519e2c25cc137923c58514830f45d892dc5851487db419da082d061e827ac2a1616cb1762c32a42ed231189362c282c3c160c1b0f758d862458b0a2906548ca143aaa24c59222876f2718b238505de4a31610020a2905de87fcc119616eb040d8a3e41302082d18c285c842eda1e5b04ad87db4187a0a0b0f058558c650a0ca905ed8786c16fa1dbd0eaa8568c16e60c93062e49116177a09e305b982b4c2ffa16229fc2c200414521f3106588dee2770b1d6d15c2c57741379338595e88541a470b1f6d040985e0c17fa0b7c92c2c212c16161d5b18c2c2ef418260a130ab18aa426d0b0a290ede8ea163ad215c89542c231419dd328585148232c790b15dd06544b216139a17cd05868270c182621190b2d48216640a1d709f82c202c10352f058b14855043fb6163b041d878ec3f76157b1682c80a410513505851282d924a0b0c010b148211c2c8e083b0a9d87f6c3cf60a7b17a885502540b21990ff94c8162a4209709102c20043fe60981174c854844df138058600858342f8220058be6830a45ff316470a9d829ea4ff30a151dfcc86644a712bf995c88550267f309730ede48fe6171a15409efcc2c6c1136080b0a8582a6c2ab6377898fcc8b24100121f986548fbe658021e9a977cc758c552136f98432858924df309710ead82c2c109532f984008258411c20980967cc2d1c14760c46927ccdd442a8138f996688976251f308010fb08798413013f79864c85a642cd1377999c88ba624ef30a3b043d4ede62c0e0a3b0afd4cde6179a2e790af64f5e61636080b054d8f0644771397984e48a5e63c160b4a98bcc7a343dda0bcd173cc8ba43e8d36798efd82fe24cf3095d04cc8a9e66a423a58993cc226c44f3150b0aad8ba6258f30b0906144d1e618320828923cc27242bd215bc943cc30042ff20bf90aec82ee42a8137b9865485d4413013bb9860085a441622154091dcc2ef43e36089b0f058542c1456155b155c4c6e6177a178b04258782c16160a2b0ead8aae629f21cf905098304c148634b9850182df24973084b119c4e2e610020a29054d87a6c2b36080b0f0582c2c3b160acb0e8588ce62ae21d710fa88334457d12539840082ef43fe60a9b174c8256c3c160a2b0e7c853e42ab21d5904c08f0e62e720b7c961cc2c6c1136080b0a8582a6c2ab620399e0c8ba627fb30ca90504857226fb3158d0af649f66145216290e98821c43c8a16690eea879a4195125d99e6c858a273b316291a6c85ec42b1a15ed0fa38231c10760a3b055d825ec5d023cd9854c87a642cd134d98600858a46ab22e81054c87a6450d216690f3d855ec10761e3b0ea3858ec2f5a2d598b06855026ab30c01055d85aec10760a3b0fed82d1c2a82160d051885eb274b30c011de08d9842a81225985148596c3cb6080b05058232c1396259906548574411d12f99860085f0418423b998f42821d4150933998f6c85fe24733080b0ec5875c25b330c7104624d6663dba1dbc92ccc28a41632171906544c6661196219984058596c5d331fa305094da6614261cf91d4cc256c3c160a2a994cc5a8465812299852a825643d6a34998435829ac10161e0b054d828ac78321f78978cc2f4c4bd2095a938cc28a43a56086b048287ad4100a09d50a95832a42a1616ca948cc202c10d53119862e876f24233080b0b758206c6c33082d0fb64986610160a0b0f1582cac443308050f024f066177a0bc318944d0662ff21df905e2859e250330a0b0ef54c0661636171b04058282c2dd61deb0616822b257d30ca905988260247d32649054d4f7a616363a49044d4d7a62eaa0ae892f4c782c3db539e98bee821b253d3155b18f4c542c113521e98f0587c6a7dd31f790590873e26dd308d50b4249ba6184a17f89d74c202c11561e449974c5f3445d3083b04234f3a64d5232090f1982e4c3ddd38e98600858a42f7a15330e8982c4c3e26151f05cf8f5a41052252906144f5a61802) (ReplayFast.packedGroup 6 0xad10b2d8202c594928a38eaa82dca6147080105de823a4195a1603127249c8e1002222305de4ac8e2b7a0c3d1de148c8e177a09e5054a832543a2a1f15057b82f3c113e17ef18fc853e439f20b390bac82df264470b1d0b4e4888e2ec60a450fb68250c2d420a8c9c11c27642ff128238f298574a60470a870b43820ec147615870bd38ac227787165b11c18cf0e1016328491e1cce4417a60cb518c24d70e7a8608711721824744e8616f10f4c8dd0c798631431f1a82f347582098d1f864f30e180208470623820ec14761fdb0ffd8581c2a821ed918414dd0e6686162893a1c58a41262163119a1c29fc12be16689ea1c75fc3abe1fbf0b5f8e50e4bb22dc894a1c54742de131439f21829742d7d3e43852e8b90e157e15bf0b2f8e90e4bb22e509521c30043cf6157b041d878ec13f6163b141a4e10e6606095d0ebb831c43ded3f8385de8568c481a0a1293c1c7b7447053b8392cc856f257071da310814ce0e2c4a172491c1c596c2ab6080b0a858232c113625990ede4c60e6b320bbd058d8226c1016150b054d8556c16fa1fc30ed185f8a59071edd0bd1876f453d217e29441c5b146da930838b14854cc18e2091d0b78831d4110a085505024cc0e2d7e0c710ab74f40e3c5608ab0ffc859124a070b7512ec820cc620735d50f3d4840e3f860a129f01c5bfc54052e038b5a896645a7a0c129d01c592415c92a03860085ef475da24f51c0685504173a1fdb061d858ec1276083b051d878ec2a7609fb0ac38331c194e16a704c38231c178e157b0aa387e9c2b8e17f905fc8cdd47ee216d904ec858e4198617b90ac182b0c2d862fbd1dbe85fb4103a08f10578824c412be25d89dbec58a444fa357d1b5e8217c52fa083e9abec58a413be177f14becc8244bb217710498858c43e0a0a2d0b3485dd412320bec913ec31b415fe1ee3059e8daf410be25d90bb882bc412622ebc97dec58a43dc60b3d04478c8244bb217710578824c42c621f050516859a42eea091905f68baf614ba1d1c9b5ec54cc597a09310bb882dd44bb231f504194b2f62c52153305168a9746a7a0ab30f59833542fe625d90bba878d4163a0919050c876727a7b080b0aa54b4f67f9208ca9a9ece0f418da343d0b378257c2d8a1763131e8d8f66daa3598931ec7b8c167a1d190f8c82bc411ee095d0e8e4d0f66412179304194e0f62c5215331bae8df74142e335d054b4df7616be2f5d05de8c57479ba2add05be8bb742bda091d0ad18204c2fc616c50fe1855ba5dbb0b6f0fdf85b143b460812956ec2a6c10160b1b12f64f376177a16b512cc8204c18260acb05fe8782c3d360b7c97aece5745239375d8b14854cc106e08b719aec21cc4bb22c4d0bb8854f44abb16310b344e57662ba15a31fce4c5762cb6155b04058542c1196089b12cc897b254bb0a2904998757416ba175d046f831fc2d7a25d91b7a82d442ee13f9d948e82d7c6b3a1ed7045b85b142bda091d050987f0c3a6d359d85de8f2743a3216b512cc85dc4142608cb05a887f0c3ffa080b1e8e857ac79493c9d85de897b41636171b04058282c2dd60c5b0ef5830b47dda16c5050987f0c3ffa23251e8ec7efc157e091d0af64947610160b1b1acc4a476177a0b7d054d85a6c3d36080b05058782c1636158b06558296c1596092b05af87fe46fda17630f6b875bc4b3235989bf6c20047dda16c512f682c64166a2599042282c04136125ed8ade876f43fba1edd10c687efa7ddb15330b3787d8c19e608729d76c30042c5217bd0a998237419ba0add0fd98765c136e164f0faf824fc17fe1da90b598e73413f615fb0efd82fec5a1a083b051d878ec2a7609a30fed82eec3ff61507054387d1c3b8e1f3b0b0382a9c158e15a70aa08750418621ed9047885dc42fda1d1905ba82ed418ea09990442877dc140a2c2d124688f343bfa284d04418320c123a0b9d0419878842b7e0c091296892b412c6171d05f6492b610020bbd040985f8c196a1dc305be82a6c2b36080b05858552c3a161ec90ae4874841301252d840082ef42cb6095b04058782c3fe60a9b06758260416fa0b610ee1822342e992c2d8bde8298c2b5a3f0d0f10876e4198a1f430461820cc2f261ea50ece833943c9123cd8f7182cf4491a1d1d052e8a132739b0c010bde85fe417f233751fb887b642c7217b9066185b0c158608ef0aa08267c2d8a1ed5061d828ec2f7608c705e382fb43afe1fed0bb18853412620a7f0bd18204c2cb6080b0f15822ac43e9214d8bb8826643c921d9c9b26c300415761ebb041d878ec3fb61dfb141a4b1362f7a248d10c68330c17f1284d860085ef42efa09d91c2085fe42a821dfb05fd8b43418621e3b0a9d8220c3d7615a70bb88c63616ea1e3290c6c30042f7a3f0d124685fe417f21ed90b618550417da0c3b051d8231a491b1ee30afd8b43414761f270f314fc362f7a3f710afe85fe4761b2bd105134ac361636165b04de859b410252d0d8600827ec2bf61dfb041d828ec3c761fdb0b0387aec2a820c310f6c8cf52641b0bbd04098558c3dba0b7d1206c5ff416e5380d860085ef42a6624f50aa087f6c107609fb065385a9c2ff20bf91fb885b6413b20ac31fc4828cc63eb1eb30bc9487d63ff20c449f7ac30b4101616ea9b7ac2ef41636171b04058282c15361deb05be8768c115924f58b14854cc18621ed90bfc857ec5aea0a3b05ca821542c0e088499bac5fe417f21db91fb84b5d6180209fb0efd820ec3c761fdb0f3d87aec52692e7599c885f0c1536080b04b5857ac44eb080d05964f1d616ea1632963ac58ec3a761e3b059d8c6d250eb1d9105ef4c1d6180209110ec8822442cbe15bf0bdf87c5c676b154111dac7f6c2c761d3b041d878ec167616a718dac7e9c2a4e3ab49f5acce4410ba0a9b1324876f2756b17bd0a998fe2464120b530aa9878cc496b15fd1c5ac564c10e528b58bde854cc3b8e0a2705d387a742bfa32090aa98276410e617f90ac982fec3c6639358a9d8569a526b154112ec830c42ee13e35860085ef42a661d13058987ebc1466))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc6e92ddc7b642bb2152f04378295412093ebb8bde876e4417615fd05a28289c6326083b0bf982b54746534bb8bde827ec7496083b05a98b75241770c010bde856e43b7215410afe820c4144e20090bb84f4ee13aa0be50b4485d924a770ac30afe4e4ee2f7a1e7b0abd82dec10761e3b059d85a9c3c4e086710f94c8ee100209e50e8a85b3c13aa16890bb287fa411420ab8901dc2ef416fa1623054d8202c2f353bdb849e859a257b70c95163a4cf6e3dba09bd0ede87f74187a0b9d10e58adcc105e0c25176d4fb6e3be60872976dc325479b63dd5143a88b6c39fe3074916dc76442b1d3cdb9c6d8253c3a9e1f4f19ad4e36e2f7a15330e7f8ad6c3dfa0b130f2b829dc4de6344a95adc53fc66b70c010bde854cc40b60859052c8583c151e2d4b0bfc8554c13f615fb05fd820ec1476153b05d38581c2b4e08731904833543c66177306424816e2c520bbd0a998fc6c172a08550f0b828dc18be1f2f0b2f8ae2c6d36158305be82ff42ffa08131fe4895aa6d370c011c4d82e84171a1da105fc827ec107616c70ee38c88a71370c011fb88b7ac70822e729f8dc30042c5217bd0a998eeac7bd616f50f7a857d4162e153705ef8210415fa1dcd04238291c3c8e083b0f1d82cec3cf616fb0ee382e9c3d760b870bfd89764153a320905fc87d4c2aa616790439833542eea0b45051a8f52a7bd7099712f54b7ae2ff23b790442497ae2d6e35131f758ae2a63d70ac70f1d877ea7dd70c0105de854cc50d62e6b0ac087b642ff209fb05fd820ec2a760ba70ad38c8243c66089312b58202c2cb6081305fe82df42b063f0d16b5c564c2aa6087292b5c28a4119633e5065485e8c16d23f329735c28a42c5217a304098596c101608cb0654879a42cd20c010ed88ced250d70c011d258fe242ff20bf90f6c82e842a813bab860082ef42f7a0caf04f385b5c476a282b0e988ecac749617f905fc858e41742154105ec8e2ac1016165b040982ff416fa15831fa54e2ae2f7a1e2b045587fe4148a0c730a978c64c69a13b2b840083004145217bd0a9982d4c2aa63125040587fcc119633e5065487b4418e6098104398c64c12420ba70afe8550410760bd904fd85fe2505725cb0aa98a4942a660c7319f2821cc16a20ba70433820ec16760abb05bd897524b973a4b1fc485fe445960bf890e5c28a410c608130b2d8202c11960ca90ae88cf9245970c010bde8adcc4de6152f0edc856e42a820bd91fa5c57f45e970a2718c9820ec2fe616a70b194cd2e10ce0b3b05bd4f52e4f16166896a5c30042f7a0859062c82a3c129e1d4f0fa7857e4192a3a4a9325c74f43d393a4b84fd88e8c17f5324b8f5d8db8c3c761db91b3c4d12e2f7a15330e898f8d42dde0a330adc8569c48820bf893c5c97642c62177095c5c200414520bbd1b1e82e74624a080b0ff98232c3dba09bd061e8cf9419520b690f688a2cc13020b7d04908560c509a3f0c9245c200414520bbd0ab18278c70160b1b0b8d8226c10160a0b0a8587fcc119615cb054d877ac17b61f8b0aad82df44d4a1edd04688fe1415a23f8304c0855c4195228a5049a874843fd1380b85de8cfcc16fa1ffd0bfe8bbcc101615eb0b2d87b747ac533f3854d87a6c10161e0b05658c8cc42c638a494f9c28ec29f6151890f9c57f464123ee29779ce8543dba38949379c28a4177a1edd1bb98202c11961e2b0455832a43ff232d50eaa8291451661f8305be4ddce2bd6165b0bd18f58a56e72925054d4cdce3d620a8d0fb64f5ce2f7a0abb0f5d820ec3c760a2705d38269c4d5215fc9739c30c42a8136738a8e899e24ce72b1316e44e9ce163627330ede4c9ce2b7a1dbd061e8f21258e70c010bde8eb042f9a0bcd0afe858342f1a154097d9c30046d66295305318283413b217f91c20857ec2ff60a3b059d82d1c3c8e086d0ee6854c447f136b38edc82d4c3b1a0bf9054e827ec7967083b0ee34b2ce14c609d90bfc8ede4190928b385de82ff42ffa3f33840982dcc62c61e5a9399c24cc2cb63f929599c2d4c2bf933338ec6857f2466735d310294f4ce726a16469699cf0645f260a9b0f4d8566c10161e0b05858762c15961d0b13c94e8ce2b0e17749519cfd9412e132339a19828a24467087319048254c2c65343386588ee141951383385de824cc2a660b1b0b2d8204c17fa097305be831cc3b7a158305ce8ce4c52a535d3851482ef412660a9b0b4d87a6c2b36080b05058782c16161f0b0ec587b2c1636179b0b2d8306c15961eeb0e858204c105a0bfd04b9855cc2c4609bd0ede85e0c187a1f6d06548954e3e623f85142a4a54e2f7a15fd1f868c78c144d2e539f2a8ee926ca716290a9985e5410aa09cf15898f80c2b720bf919c285d1270a71fc30ee182df260a70a3b05a34814e2cb622629fc9c25cc10252f939e0c88ca465f127939509855c277273c1904174ae4e3aaa08e899c9c27642ff209fb05fd820ec2a760ba70ad38dc4a6327153305138789c10761e3b0b5387e9c6e252a938ade876f4187a32849e49c30042c663f890ad3854ec17f617f905fc87b6470912f13863d8f1226e2732091389c21cc2aa616329589c7aec6dc6364d0f1d87ee46cf135138bde879ec2af62a43041d878ec13f61e270bfc82fe413b22b509509cfe143ae132138600858a42f7a15330f718228c3a86174305a183314186609b50b1a828d410e616690b3187dcc15d2086d1771826124bc7093112ea4e78e3cf62a4318f1c20ec2b7227d09f71c2d4c2c652ee38610854326dc717bd055d87aec10761e3b0513877ec59c738230afe4d38e2c6a08729271c58a43dc60b3d0fd882ec42cd2364d19ba858c42de21dfb0e8e878ec158d3d6385de8ac3410260b2d0ab187ff416f93163850582f6a42c71d8b0af582c6c12e20ad11e928558c13c628a49131c20041452168b0ec58286c1636179b0eed855c412e20b410fe882da4444a17690ab1893124747083b0a9d82e9c2b4e338892d1c20041132157104b882d04454631851b51c596c2ab6080b0a858226c518922a3851489d447bd2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9550ae8874126edf206f0ae18308c2f86316f1c078f5be177a21f705be8a2dc153631f715db4c5be10020bbd047a8245c2c6e179f0f1f8e1dc2bd61deb04058282c2e361e5b0ede8204c15a62ef29037ccb3c5d2209bd0ede87f74107a0c3d05ce8f2bc755e38770ef58282c2c360c5c94d7c211c2d4e08670ee68c824193a16329357c78ec3d753aaf9e0c82a6c10160a1b062e4f2be177a332f14978fedc18d6166b05058542c3bd6155b04098c8dc2ac61ffd101d4ccbe177a087d0b3e8e1dc2c461deb050587e6a525f2a2f1117898bc5a6e1d6705c882b9a4c5f095705c88235a545f17170e9b8c81a445f0ab7040082ef45a6e09670a8b8765c14ae1d010eb38d6dc2bd61deb0bf5887dc10160a0b0a8587ef43ffa22370f25856ac3eb61e5b0bed8314c3fce0989105b8ed547f0532cf85de82c6c2e361f1b044d8326c10160a0b0f058542c16161e4b04658572c2f960aab0ad587d6c3d161deb05ed8322c3f16155b0f358d6dc70ee08131fdb8e03c2ec60b630ab18208c3ffa0b2d065687f3412da166d1fc1824d43aaa1e550aaa8b63c10021dd11245855c416020c1096c7c200414520a010f0082ae419520a25138787fa25d1f0c010bde85bd43dea1dcf04b787c7c3b9a3bd71a47c791c167617fa9c47c30042f7a0859052c8303c2c1e39d516f549c3e18a615650ac44ac3e2e6a230e9987ca0643cb5230f9d078282c3bd6169b05ed8e1dc15fe0bbd120682ef416fa380f135b876f2741f161b0b8d876f43da60c5c9e07c3004476a3cf70b8485502701f0bbd058d8226c1016150b054d8556c65ed27f796fb82cb43bd60a0b0b8d8ba4467f52df78fe68c81c2e360a0b05ed82dca63ef080b1586487de177a15eb0ef58202c14160a9b0f2d8cbde16fa156304094f3de14922fd6967bc284c3cb6095b0aad8282c3c16150b0ef582f6c3c361edb0b358226c5d221dbd1adb8e1dc54ee173514bb4e5de3eca091494bbc31742da60b7290bbc7edc6ec13e77852488f243ea61fbb041d8c0da54ef3fb705de824cc18ba3db70f098244c2ba53877840082ef411ea0af505964fede145209330f4a826543d693bb78ae983172576f0801059685b0411593db7855b8b75a5b6f0ba704394d6de10020a29042885944115931b78bde8289c3a4e15fd0ec687b0a4d6f15630ae18204c18ba095b0f058786a596f082305058796c142538b7849285e92516f0bbd10588acda416f0813191b85d8c2bd60ab9040585f2a566f096b0af58596c101a3236969bcd6645bae084f19034e4de145209ab0ab5877ac2eb60bdb040682dcc5f2e0cac951bc5e8c646f36150409488de14921f53181b820ec3f7616a71e3a88f22606f16c70ee382c743d392fd7909487f226faf1f531d2549f5e7bae15fa9debc2f146ef52bd7860082a443a2215409eebc28ec110d2dd79c0b89e5c7f2e31d7042788e5a63af0801051482ef42e6a084f17e4889a454ce27510b0a828543fca1e5b04ad8282c3c1609cb0ab5877ac2eb60bdb06758786c2f461edd04de82dcc187a0ca917438260474ae15790b9c85a8416fa160319608317274af0bbd04c9831743c061761047c4b15e3f76167b041d82cec174e1da71904830ca7f2f281704654be5e12d2172504c949e5e14563b978f058256c672f17a3050948e5e10020a2905de8bf2444d22a6713a88596c3cb6095b04058282c3c1608cb04e5855ac3bd60bdb05158786c4c2e351705be89294195209dd0bd18755416e62e8704c085ce429f231f90bb0831726a2f0a290ed18d294177a09dd128387554550e1e0305b94985e2f3a34170ed18b05c13ba0c9314514b05e694a0a289a0bc2ef4402e0b7c9c0bc2a6c502f080b0bd1887c2402f0a2905de8558c1826165b0f2d8256c2ab6080b05058782c2a1608cb0bd58206c1736156b0ef582f6c14561edb0b358ed9c59920b390f21854e42ba634a50514824cc3c5209dd04de820f42faa1e730f5a4ed9e10020a29050085ce4191a080d0aa1853e419a61521067685e8c3dba0c3d065682dcc16d20ca89533c200414520bbd1d4385e8c3dba0a1304de8596c3cb6095b0aad830f410160a0b0f058542c2e1608cb0be5878ac11560aab0bd58206c15360b9b0fad8272c179609ab0ab5877ac2eb60bdb05a582eac19d61e1b0b35832a43aaa0b73174382604618e153517e387ef42ac60c8d14938334c2a861f39045c85f52524f3027045c8550c3cca0a6514138264c18ba34270656822b43c9a1e6d0f504d09e145215d104b48b022504f348704c94c09e2ca617d50f9c8550a5f8f0801051482ef416fa1e9306498580c144a0c5306568d854165a15d104b4829b43cda1ff9166382d3418ba0ac90f4483284148a17d49663c20043a420b21052282d942fa930c7840082ef43d6a16d31a2382df418a61e930b0182894195a361505968574414da1e6d0ffc85914648e0915062e82d343a420b210fb24c91e19920be50ba4832e43d41344785de87ef42ac60c8d1ec389e1c2a8616530af28264a4f0f0801059082d3413260815062e4f61e100209930af282c942ca608e90aa1824b411421f6c9743c7b44195a17f518514ea1e3a6609329543c200439f21f7905908b21e3dc209809a43c200414520c3d0b9e832a43caa16090f5a8896411d21ed104c082364191a08b90b92829942a852507851482ef43dba09bd061e832a43aaa0b730f0183174540f31f90e7c4c81e100209c319aa8cfec78320823054d8202c12d615eb15b98278c3dba2b0d1b0a89d54115933fb85de8cf6c2ac609e31a7d8200467220a9b0405857ac3dba389515868d8542d822e74957dc30042c520bf10bf887f242aad34fb901d87ff42ffa2ef30405857ac3dba361497bdc76e417f1377b84dc82fe24ef716290bde854cc7cf608dd066e856fc11de099f1b59826e42bfa3b0d05fc4f9ee4cf6166f0ef38e1ea4cf73c7b1a5d8e1ec17f209b9040b4f1ee2c521533042a8df94163d387b8600858a4476a393b12ec859a4697617f905fc858e47d7625bb0aa082ee47a76) (ReplayFast.packedGroup 6 0x8130ee887b74115a0cad0b3685af42c9a080cb770c2004e5c209170b1b854043e0234010405857ac3dba3876b970d0b843f2e0c573a7050b8615fe7ce1ba7082edc3dfe4b20a670c202c119574e1ac708295c10ee1edf0eff92c82b1c30b5f24705a3862fea0980a470c28a4177a0933345082e74157a08bd3150855742eba159705cb87adc2b6e1e4f046f854fc3e6615f72ad08284c102609c30bb18558c3ede17c539d082a549cc23c192a9082df4185e09bf0efe826446e120bf90edc88e229cc3080105de82a6c2d361e9b04cd8566c10160a0b0f058542c1616168b0e95857ac2f361dab046d824ac2d561d0b15db822b4165a080504c0877443ffa164d0482824842c4609bf04bc825642b220a25050f8314c781e15650f4f5ce866722179d0be182a6c43ee080b15db82cb412d6080caad0c2ef42cb61e5b04058282c3c56081b054d87a2c16561deb15db822b4165a34010ee89ca84100a0905048182df42ac60c8d16df5ca862ec616b1047658a86b1420a130f2d8282c3bd635b735905d2865d3e3820aa50c30a4105217093c50c31242a8158a1a7909ac82d1436f21051482ef412661d5d05ae85d74fa8216bcb790c7a5cd6414f2185de8d6dc2fd621f70a8585ff42fb60b72b590c2adc96430a2906548232c15963f9704058782c2cb61ddb0f4d8c832aa43385305de594863e221e110aa05e486477e0aff055b9848292431ec93890c76f4a24321e905a55848610020a2905de93d043c5215290e9482ca413ba7cc10f40856643b3217990fcc8239c2eae088f0b478593c2a9e0b4f048085c0418fa1e7d169b82c6c2e361f1b044d8202c14161e0b0a85875543c9609cb0595826ac2eb60bdb05a58216c2ab636d5048282dcc1426176305078270c3c1e1dc52ae05d706102215c8aae0c234ce5826ac104078588c189a1f9d2d60823a416a276c10b3097b062d9215c905f287622ed832b131a89897645fdd46c18448824442a815ac18b048264ad5830a1505118e4dae58309e50f8a8543c2c121724be60d1d045a6e74c104e18f7a2e9830bbd169b8907c701e3de90ffe85ff410461d5513fb543062aa61df2b060c59a466960872bfa0c3004192215110aa053d06de027b410bcf878fc8e833cff1edf5ed0614520bbd0499995043aba175d05278ba44fa833de90b8d8e03c14161ffd0ef582cb2ca83084f05af9e50610020a2905de824ccb102241f169b82c6c2e361f1b1c078f7a410160a0b0f0587ef43bfa08030ffe85ff4138617c30411874cc3dba08cb0ae585f2c3c560aab0ad582a6c3eb61e8b0595877ac17b60b4b13fb8db5419520b2d0656831542e6a09350aaa8258c2ec6248b145285ba412da0b510ffc877443fd20b41066085a242b920c5305ce820bc2c520c252e4090a04cd0256812d4085ea43f520a771eea8275c69763bd6ab40c8b6c711d66818bde854cc3d463794ad40c5ef42a66307513bd82c4c3cae344aa140c2f7c50ea2e8eae40c5c3c3e3e159f05cf8267c2fae0c6f183a899eab10308010514821442ca23dbf05de8e03c3f7a1edd1b7a5bc06100209e529808220419025b01064a82b9ab6031edd1adb877ac596e21f6a980d7004f802367f04058232c2b9617cb0ad582a6c3eb65101308087c3c3a3e217f0a8a87b3aa2031d150f4f5840614520ca9061e8b4dc1136150b0aad8284c1026176305b18558ce4021d1505875c80667223c1905298325464757c018e8a85c7ab80308010514832543e2a27ff0f4087c3c149e150f1b3f8b4dc10160c9b046582c2c3caa0ca90f358f3ba4fff29ff1b3f8e3fc101609c30ff982a6c52fe0c2f0f678807a53ff08010bcf854043e023cff0f6e8e1dc137a15eb061e8202c68013cff8b8d8282c3dba1deb1c3b4e3fe177a367f040587fcc1536297f061787b3c159e2d37120f8e03c7bd21edd0f2a87a4c3ffa27f694bfcc7e45cfe217f9fdb8f06450912e7f9ebc8a9fa6cff086b058d8fedc54ff2e91169b4c9fe3ea608350b2487b9258ff0c010bde82f142ff20bf90edc856e477a93fbf9e598211a5f7f1e7b0b344defe3a721e8905b24eefe18021e910b8885502477f1edd125f4f6fe3d2e29be96dfc204c544a0b6c92dfcfde42c5139bf84ae87afa537f0a3f055b8b4da437f15330ed38219c446536bf8468875c24d7f3bb90e9d88ed4657f0b3b0a938e082797f15e5052a87ad2697f096505eb492fe6fde373f1f9f8217c127e3b3e9f9fc2ef4467e38de9b9fccbbc152a28de9d9fc2ef45a7e097d119fc55f418ae245e969fc28a4177a28df1c6f87dd43afa09170e8b858dc126e1e8f0bcf878fc167e1f3f1c3b857ac3bd617eb0ff58202c1416150b05858232c3c56171b0f2d85f6c3e5609bd0ede8284c10260c3d05ce8288c129a176306548573c4ebe08050f37831cc3aaa3f6f05e282dcc115e0893182f4e37e109e2a5e946fc59dc12ae1d670fbb857dc29ee241e93afc2004177a1f75047a833d43a2e09370f478e1dc3bd60a0b04758753465820b4d05ce8573c1386391e952fc20041452245f04288d6dc443e21f6922fc2bfc16be0ab7138f4c17e2f7a1533174f8fa7c6b3e083b05d38c82410e615531d258f24c59c5359f8bde827ec2d4e17f905198276456653e9f9ba085ef25d3f153305138789c10761e3b0b5387e9c6412321f04394d27e1002165b0ead8202c16161ff30425826043e621570938fcf47c2ab6150b044d8ba44483d3d1f99aa8284a5a3f1f8b18f4826f24a3f1fdb0aa04e47e476a2bd6948fc74e4127217d4908fc30042f7a3cc10bfc85604164623310afe4c87e2aa60c32910fcae0c17ea1e5b140c832b2483f301f1c078b4da503f330f04564c07e3f86201f9ef48b4da7fdf279119ba4bfbe49c617709bf7c213c59ee09c3158788bbc5bde0a950a7b4b7be63de39ee9af7c759c112a0ae69cf7c2a54192a097698f7c208c65de380f174882a5412ae1d670fbb8c81a65df0a950bfb48bbe15fe376e9e77c27543d692cef8fdd859ec10760b3b05d38769c611120ef997c855c27edf)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf0b064c2004177a165b04ad8202c3c161ff3054d828ac19d64ff10a7c91e2416fa173904a1826042fea32c0bea4ca07c14255d4985098cc3c3e594d498fc78f7a4bc9155498b1485f347f4208470523858c410761e3b0f3d87aec2cd27e49843882bc2bc932d370fc75b92610020a2917c9883bc3ae236bf05688afa2b4930ca90eb985fa43d69724985de8777c66c242499f7c82df2f893165b04ad8202c3c161ff30515873e4aa6214f8bc24c54cc174e16671f6d5212687125988b824c24d4c8e150498f468587413994049841d8b6daff13093312cc8c6143a6609733e8498742cf134e71046551e262cb6095b04058782c3fe60a2b067597422c71315a3050950e26177a082b0b2d853e414860c12bac4c2ef44b322e0304658290cbae159898499874cc2e66788905098596c3cb6095b04058282c3c161ff3046585f2c155617ab0b758206c15361f5b04e582f2c14560ceb0f0d87b6c4b321cf90a7c9af44126a62b0bc44c2ef4126615a30ab9825cc16fa0a9b0b4d87a6c2b36080b05058782c16161ecb0415821ac3f560acb0e85873e429f225992184dccc43d697d09b104826f2ba132a873a84853e29a1308d50b345d42610020bbd0fac8240c65320980ac84c58a43f6216350b34823542ee961099c108789c96a21e3b0abd896fa9c130a290499825cc3ae60a130aad8ef0c2a16166b044d983443d696209b818828a2841325991de18232c19960acb05098202c14161e0b04b982c6c2a361e9b0b5e8c61414796009982985aea80131f4d0ba685a842b820980a7f8d8244100177f185de828ac3ad60ceb37788aa1ab7e309330ede856f42e660a290499997c4101609730eb98ca14142617e91704597c6f5e20932a2f8c24ccd3e2080b3d785a7c6145209330ede856f4d5e23284a0f8ccfe414257ef19ebc87b84c5e16ef1850182df414860c432488830342a997af18b2d96bc612e60a12b578c5fa42ce661d112f482f4ac5e30801058d8f5e410166f70b678c30042f7a0abb0b5d820ec14761fdb0ffd8289c2c0e15410502857f42a6217d905318ee62dee31761103453dc6163669711ebc55dc670420bccb3b8c55bc3b8a0aaebdb8c74cc3ec55b718b7987d8ad6e31d8b1f988c6e2e6e31e1d0498833c2c6e31f1116d850dc63fca1de50f77575c61016082b0a7c535c62f7a15330f718744c16261f7d0451828cad2e3080b0ff98cbe2e2e30c010414877042f914171841d8281afce316fb0a83829e419894e718405820aaece309730499559c6100208cb066582b2c10160a0b0f058552c12961fab0b058a47c13021ec12718531c63c161e9aba38c2724a24215bcb238c2004177a165b0f2d8256c2ab6080b05058782c2a161ff3046585f2c155617ab0b758206c15361f5b05258272c17960b4b0515833ac3c361edb044d873e429f22e910ecc8ea1c3d2e6ab12d189ccc415fe0801051482ef4650a15dd0bf4827a42b7a7cb1056487b048d63150904c085d6478716ab184a4964c415fe0ab73158dccc42e7a7cb18400828a4177a0933129c8ca142bba16730f6e8775413aa1de904168589489a267310fde8240c3d7216a10bb682d34d061673185de82df48e2209430f2182d34776d73318400828a4137a17e906548a47c13021ec10560823a2aa6308010eb8855c415826990ac98c28a42b7a1dbd0bf482adc650961318a8e85644185216f13718c9abc18f54e318564859943b115631995f874eacc630af105e68c9a44bb15a318400828a413e215f105648255ac4630c011de082bc415761ebb041d878ec3cf60c7b2218c20a4445208490aa05a0c62faa51d138685c0c62fd20a3ca818c2004177a165b04ad8202c3c160a9b051582df43b321cf8a3e8c73ec140e0c3904c25af4610020bbd049982df42b461f5904818780c142609810aad874e42d42150b1960859ac3d6a1d7311c19474650460c5cb0e8c24cc14d6095b0f5a9bb462ae60a12a768c2ef47af22e911c0b82df43b460a130b2d8796c12b6080b05058782c2dd61deb0515830b439f21edd048182cb289a308010525826ac8d2168d184ac829543e4970d1851492644c1a317e90ade503462f7a1fbb3f288b15c10760b030b638771c144e15fd0fc69ad46163a099ca5a8c30042c520a270f138549c10761e3b059d87eec2af61d3b0614820a43f120c4934a8d71442cd149518b5c82112e2a30b89053885462c2a30c011c94858a2fca317bd0fdd859ec10760b3b051382e9c3b4e32090b1989aa42ea615fcb928c28342bf952518614820a4189247912e28c74242a816c5184658332c10160a0b058d8546c147a15bcac28c58a415761ebb041d878ec3cf60c7b3fc8cb1e42cd15f91852487d4c69514f918b2382f32ef230b930afe55e462eea0cd5043951e46180216290fc4831242cd24d910aa054e462ec60ab10ab88762c10163d02b6c8c789415c94d918f3d82dec7276083b059d87834535d599190df857f2d32308a104c05264616361f1b044d8202c3c16150b062d828ac2ab614f9060987e143ec546918f92822943d820908b548c2004145236bf0ab882fa4166209bd04c082c6c9923080b0ff95d2461452166b0f358542c16161f8b064d855c417d209bca848c58ec2a8160918bb08b21a81230825048e899e470421e23119885ec4575167118ac6855028e2308010ae082b62b6230a0b06055ac4612360a3ca588c762c2cb615710eb68304a8623157b0f1d858ec3c4e2bd73a88cfa7c6a255511840087d0411b145118f92822943d8208d8b488ceb44704149118400853e43e821f78b088c7ad452321ff2bf08cc9fc2cd15e11865082602dc233ee9040053846f2421d19058c85c643e320899059a822d4156a77e105098596c101608cb26088315c42ed4c1184009e04411020c810fcb9d382f02370110eab87c3c149e2598b808c2004dfc216370bcf854043e023400b7f0df38419be74e0bbf0c2d7c10020bbd377087a043b3217990bb38755c149e0901063e896641196080b0b45874ac12d615eb058d8596c120a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x65798400828a4195215e9061e827242d9208150a84828041382168d0ea65b9e6d4f209cf0b17825dc181e0a9511da9a4e2b4f309910a7b5a9e613221e7705fb823dcc4f37b39064a88ed2f8f30a2904b482da419494c798f1f826fc5d2223e92a90511e63b864878bc3cc26f43d6a1ef3051e521e6145209331dd2954841536169b0f4d8566c10160a0b0f0582c2c3b160b1b0b2d8546c14b60acb0e85875c45ca665b905f4822c4137a76713db88204acb730a2922dcc24cc1952176904de926e63a660a3cb8dcc2c642e321f192f9c992e4ed726eb98bfb826443c5d76b9851492ae43d9e0c2f05738235c43f240b8a55cd8ae48572099104ab58ae613221d66a15cde2e43d361e0b0565826443eee15f712cc592e6101e09910b3b5e2e6100240b918ea954842a021f011948853da81730bcf0ae795482be73082305e18288c177e171704c7874dce4917b39a36083002b6730c7139b85ace616aa16d905d25cce69c121dbca99cc27246d0a15e906545f4e6138a6228ae9cc7d2c17a60b0b0aed5d4e618021e8d054e826743c7a09a10f245a4e6ca420c00a49cc96fc8a3171398b0e944e63d1a0bccb09cc3004c8720af7047b85bdc476a151d251c820ec108e7a398be682f34d473160d11fc528e62f7a0a2705d38c824d93215a70a9d8591c2f9a0bcd05068cccac87378990e7f85ef42a666fd90bf78587c2bde23b504cc96c6496a26098b7ecc58a42a664ed9046e8337414fe15bf04cc85ef48bb2083b0fdd8211cefd23ac1061d874ec14760b3b05e38549cfdb145d98bde87f6c3b8e0a273bf4829ec2a7616471d609fb662bfa0b530ec682a729db316290a99915642b521db304af8597c133217bd346c820ec3fb616c70ee38209c144e77e9058e829ec2a7616472eac8eb042bf968d98bde87eec108e16a704149dfa41876093b0e9d828ec2a760b3b05e38309c2b8e1527058e975642bfa0a0d05c987734193a0a32aeacc2cf416a61d8d054e82f342c3a1d3ca2acd2e642f7979599ded821cab2b316290bde82d4c3f7216c30bdc82a74133a16190f245b966180217bd392c92a64641217f305d38c64c107609fb2e745c966180217bd0b539ffa42b4d7c598638823c2b8b30c010b14879442aa216e70bf38279c3f8a16d905aa8b7aa90b317bd05ba855d44b7e1e7b0abd820ec3c7609fb0b538789c2ff20bf90b19947243c656b998f41857f29733659905ba896fc3cf6157b05bd820ec3c760b3b0b538789cec316599b58c8c824a2324d190bde87eec2d4e45190f19855ec16f60b930ec9878ec16761e272cc859a662c762d29288c5ea6664124c98ad4cc78cc620625bea54cc78cce3926c98a94cc74ec2a8162998414830a43f120c4930a85b266883217bca64cc54cc2c661e330aa98764c10e578998b1485ea43f525f68a44cd2d44476a5b19304cc7eec2cf62cef041d82cec174e1da7190499c662c6615533d8cc2d4c49695b19a92883002d6330ba70fd38219c10761e3b059d87eec2c760b7b228c5346610761e7b0513933a48a330c010b14820a4185217090584893e2a23317bd0fed874ec10760b3b0b538549cec3356290f19558662f7a68190eba9f064efd21fdb0e9d820ec167616a70a9391062f83317bd0fdd859ec10760b3b05138769c883316330f1982d4cef216819860085ef4afd277e90fdd829ecffd3083b0a9d8289c17f65ce8bbf4d5284180157e98bde87f6c3a76083b059d87eec13f616a70a93830a42ff21dd90ad2857f416a60a32baf4c30042f7a1e17051b8317c15be15df04af8597c139e095d0612826642a3a35211b30855043fb61d3b041d82cec13f608470a9382fe4758278c905e650ba663aa159105e7573a62ff22c4905fc533a62cf60b3b2714553a615361e9b04058782c16360acb1dc1523a63cae0a770f3f824bc2f7e0c251b3957da62f6e1dd7157d87eec2cf6083b059d8289c9c515b69848a87ad2d6d31e770ffb82fdc39ee1df7057b825dc2aae08f705b385bdc3aee1d91064a830942a3a4c68b4b4c2004177a1d990bcc824044e6141698fd182dcafcd30955066887812dcd30801051482ef41502168104f8857c416fa1ec92534cf4f415357269841d854ec3fb60bfb143c5f1a63f463224ae34c25743acd6c6984ae8255a98d37869057885bc43f620bb114345e1a615761ebb041d878ec3fb60a270efd8b1fa80d335131589897645d016fa984008cbe4402208f933d4c2b043ae147a998388fa7af7532f7b14a956ea62a6609fb0efd820ec3c760ba705c38c824af215da985de824cc14260c1304b98568c14e61dbd05be87c6c10861e0b3a54546a62f4627830509506a614520bbd04998256c2ab623831de18782c2a1616730f6d8226c13a615bd0f2982fa43ac61e430f22572a612666ca9858d8596c83e174a98f6d8274aa95325d90b78592a6155e156f044f85fbc179e67710fea826e416aa16d906628261482e21506a794ce6fc13ed77298f2e8297415ed67298f2e827da8e530801051485d4412d209810f9085b22a6535af1049958ca610020a290499825cc2bba0a130f2d8256c77860a0b0f05857a414960b4b067585b243e9a09c10a845f8a63e9a0c0305095b8a6dd9217f8a714c5ef459de56298ec982e4cb32146298af29b722f4530815050a8775c19ae0b550f91908a2c4533d792264508a62f7a0be5040a828542fae1dd7066b85b643b4a1f0704438321c10760a3b0f1d87fec144e0ba70afd8761c3d4e1e07190489ba413f217b904dc857f4140a0b930442820cc16e24dc8bee4c57f417260832b6e4df9442fad4dc9847285dd2eb930be90ab85572619820980b2e4c32dc2c3a0a7b0f46854ec9f2149c98afe9c7263b263192a8e4c7a0c4a7561c98b308778455f66911059b5bb263bb217b90afe5db265d3256c98400828a42cb61d5b040582c2c3fe608cb125c54b26177a093305098304c1886174d04b9833ac43d21dbcb264c33846d4944c9a2f8876f2f19316c30afe56326d6e27c4919cb523262b1a17b11e10543266842) (ReplayFast.packedGroup 6 0x4404a0eac762c3f16080b0a858226c650a1dbcab6ac5d7c10020bbd328a829f43cfa15830aee9ad541636171b044d90c5410160a0b0a8582e7419921ff304e587e2c2ab6450529429cc5416a217510668874c4134609810b989455413860c1304b192654c9516b558ede826f4173a0cc90fee9f9541016091b054d828f42ac6615529c89455413860c1312c28d27c2ea21d70a8aac5bfcf8a961558fd195b2410257e558ec58596c3ae2528505a885d4419a20ad10e989cc541346639506098270c2dfe7b953e2ac20bc73aa5e9504cb873fc180216290f5f9415417e21ff10fd49e8a42dad50558a7f97e54cd323bbf358a57e569d0a086f0fea826e43ea623b52d029ac52f72b0801055885cc4147a09812d888546ac72b080104b18758c2ac664a9051e8546c14160c0b04c082484932a7194b4cac7c8c125d49958f91820bae32b082f1cea97a54132e16b7394a57a563a7e173f065f832bc17de1f1f04b785b643ea609b91d25827e2e52b17bd0a9997c542dfe3bbf0fed858ec3a76083b0f1d82cec2d4e1fa70a93982543d460baf152a833bac12b17bd0afe853fc79d15f159f1a873fc2c521533358a87d7419ba0add3612829fad62b23b5372c8307ae62b0bbd04098760c14254315858d8226c1016150b0ff987e2c51f27e04b28ac2bfc177a51e5063e9d8541636171b044d8202c1416150b194282f6c2ab63f82bb0ad4e9414520cc9300a928542ed22399194252856137a28b306098596c3cb6095b0ead8202c14161e0b058587fcc1196091b04e58322c10960a3d12a994a12c02b0a2905de9379413c617fd35f28202c3b16179b0eed875c42ed22444b5f2c246c650a09bd05b9828f417b63b85050582e2ca5094de5b8f28202c12360a9b1942826f4147a25851dc28968ae3cb165b31c454796177a084f05be880ec1536169b0acd8577410160a0b058582c6c2a361d0b04de8a3e496220a3cb172c213c89ca48e5057f943943d7d4ce584008260415b20ca10bbc5139616365c45040587fcc51f148e58fce857849f0950e585de9f69451f209e10fb087fcc1816160b04858742c10160a0b0f058542c16161d8b0ee5874ac3d56086b04b5857ac1636165b0eed876ac3f56151b0565824ac3dd616ab0acd98e94ae8a7ba5040982ff416fa080d0fc182e0ca4ca4c650568827742e5a2a37061654996126616090b2a829cc3f4608d9055253196144a0cd938328334412aa7e6904b887ad4170a0804b832c24cc2bba3a7304de82d243a661d5505b2828f43d6a17d5055888ccaf74b0bbd0ec1880ec2bba1d551fc154e962bba1dbcb1d2c217467225da8bed2c200418020a290bde97114df0a0b9d042e95b14138648250ff98302c2c161d0b04058282c3c160b0b0ec58552c3b961eab04358596c3bb6094b0a8d82b2c2b361d7129428f06416a217510668825a416d217690e9882b24da0a1eb504de832243e420a3d0fee876247f060ab119198319411b208130b928268cca4a66250f7a857d43b9e0bef065785a7473aa16d905aa8771c82e20984b292c30042f7a0859062c8296419ce1f5705478253c181e160f04878ee6473aa0a07041d88742cc4b09973a12820bc135e176f0b5b853fc2dfe175f0e7f8325473aa3832b612c76bc5f6608eeba12c5adc2dfe082f0a7f85d7c39fe0c9537425209610020a2905de824ccc68a54c50ec582e2c2f161f8b04258202c14161e0b0a8582c2c3c5608ab0bd582dac2dd6081b048d82a6c1396156b0ef582f6c10b6166b0ead8f064650a09bd276282b242ad20a090f5a99d1413014ec58ea487554a28956c5ac6298d14a98a1d8b04258202c1616091b054d8756c630a0c132e62d3314650a09bca662c24cc2de60a3caa62c28a43ae2724504b482b22b18b1ff306058582c3a16080b05058782c1616165b0a8d82b2cee8b159b2ba2dfe24142567458f79828f47f061f310b11820343b062a371c7258d16145209330aa582d2c10161e0b04658246c2f160a6b0eb894a1416d217691fc29e1e2a28b1eb50400824cc11d209bd0ba88334415a21ef304c087fe4105a0a3d0f9087a24b20972458400875c4a50a17510f9082602b88b0801051482c6c3e36089b04058782c2a161ff305a587e2c3ae252850ba8825a413021f2105645be16d20a4f858514876f46d0a176905a5875c43c16178ab5c2c564413ed4b858eaa82dcc3d6a08e93a4292212fb0b08010514824cc3ad216090ab482824b58209bd0f5a826043de6291f0bbc82dcc3f460ad8bf42c255c142a5a30b742c8ed4777d4e8585f2820543ddd56858ac899a1663aa0976a342c8ed4777e082ead42c8ed4fe816a85b8dc91c1414461ebea942c28742ae162858bbc8dbe42e497c85a7188260416b21778a642c749412c97485840082b2411d21f2104c0938c415821778a442c200413c61fa30bd187fe42fa2082d13918280466e577058514832f475096705aafc824ca8e0b77f9373c5ec1610020933066082b2416961e0b053587c6c3d6a1d7304de5b41610020ac90f5a87c842baa1d88a282c5cd4119208e8ac82c9c8c2fa96905858d8226c1016150b0ff987e2cfc0b0a290ab8875c48e5217693890558163dd20b312ae485b22f40b4a692a905681618023a4b04fc82f042a8209a10f7282a1c2d0e083b051d85a9c2f4e3388b202c31b49c214405851482c6c3e36089b04058782c2a161e4b05a587e2c3ae209692f6053fe6eb9215bcbbfcd6fe42e9e09df0fff989e43c5d5bf9b1fc87d9c142e1f97313c82b9ac7f34df90acc8223c2a9e62790407537e6cbf21ebebafcc7af4abf31d730f5a597e6183a1fc30ee187e7498f256f905ab820dc176e08d7373482794102a7b39334c8575aadf364f93a7c85a54191e179f066f95484f6720c95054d99a64101609ef0435820547f6d74f9851f953e6b1f25520b27cc7b3c2b9e40b92c7cc2a6c2d361e9b2a748202c14161e0b06258552c12d61f6b058d8252c2ed60acb0ede82004145265790f14827743ad236850b6482f943b120a010550830343a99))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x169f04cb858fc183e16b70627873fc2dfe524d0b2a8550412fe570d0fed830ec12761d3b0f468247410fe083b051d854ec167608470bdd82f1c2b8e15270f6682c74141a2b333a9c557b68bda410d2fb6517b62c520bbf0ac782f7c2b7e1f17059b8597c131e76cd064a87c543a2a0bcf0bf78227cda6a16090b2a8c7e47af2524d2b8685afc157e2e51055d820ec3cf616690f1e821c4d7aa0c8905648552c2e96080b0a8582a6c2c563c19119157db610020bbd24b682174b6da1d9905cc9cbd4d6d95b6d857f9db32d6db080105de876643f3209010b808203c162a150f0b04859542e4a09ab05058222c3a96171b257a525b615fe7e6d20b6545b6192a080eb0b6c3254145d416d864a820bafcdb506d2f36c2004177a1d9905cc87e643cfa1f150e8a8543c161e1655396087aac1356080b0505856ac3eb60c2b063585c6c2ef21eb50aea8ca1418a61dbd05a482d92a0db6d3518fc8f5e4975a14ff0e7f85d7c2dfe16b704cb874542d3e524d3de6825fa975b0c010bde87bd418be1d3f0f8a8745417de1f1f0b2a94934ae1a584ca2d6dcc3417ca0aff3f565a6b6180217bd137482fe4c35b09d90f6c89122fd5b410d3a668213c39fe163f29569aab42b1e15bf0b2f9bb32d55b1d9105178273cfc1952ad8baf853fcbe5942ad8bde87b8c123a4ef50f468211c3c8e083b059d87f6c3e8e0a27045385fec3dda2c7f05fc8330c2dc55f2d86279df341802097f0b7f85adc132e082f0f5f83094476a6e59060f858242caa6a2d3296954b42a3a7a38ba96da8e42f99552d969b821faca5b17bd04238591c3c8e083b0a9d82cec177616c70ee38289c174e15a70bfd82c74641226e905fc96564d7321e32b516c200412660b1b0b8d87c6c11360c9b04058282c3c16150b05858272c179609ab05ed82d2c2ab61e6b1942823a47f06380f2932829cc16827e34bbe6c5bfc2d6e09970f5f9ef363d1a5bcd8b1485ef42a661ee3048e93bd4108e0a47041d878ec3cf616c70ee38229cde9a1ebb0b3489764163a1e3d043882a7415e21f4304f992932dd9b4a0d3f0682f3aed9b085d3a7a82c6c101632851de182a6c7d6a5da8b966c211c148e083b0f1d879ec3d76166912ec9f922e99b084f369a8c7e47af2724d29269ed343d7d48cd92ec9cdc2e19b0933266285bcc123678892fa6c202c87116f4d8b14879ec3e8e16690f1e821c43bd97b4d8b1487b8c29fe0c4f0b1f85bfc2d6e1cff04cb825fc2ebe091d2d4287a349dea08470523820ec3c761e7b0fa385b1c3b8e08a70f5d859a44bb20b1d0f1e821c4153a1ded05788554c16a64a4d8be285b8ae49b085d2f7a54936849a2d373a2650936911a0a13060982d8c2ac67888ba26c208ce719544d8bde854cc3a260b13051956136180216290bde85bd413ea0b170a9b87f7c187e1dcd0a8e8211c1076678d8f3d87d1c2cd2087135c6c78f413d94b8da4468ce5ae71b080105148f06417860a9b0b4d87a6c1336080b05058782c2a16168b0aa587b2c3b96082b0f55821ac16b61ddb0ac58252c19561fab0bb58306c12561eeb0b55820b4fb0a0ac90f4482604891a6c8d0fb492e12d91b1eb50f6a8cdcc2bba09e305b95123613261d5505ac98a143d69488d84008256c3c160a2b0a7c8a81c16721d3928189dc363eb20980ab86c24cc13ba09bd25868202c3a66430ca586c5e8cca19730da086853fc2ebe54f4a186c246c15360a3d1e0c8c614ea1b155b32388d822ca1b165b0eed8fe0c1426731504098f0647ade240926625043614ba1ebebf06c24bc2c5e7c0cb706c7d4cc4194e0d8bde854cc154616a30b1782dfc3b22091d18bc528367baa3074b906c7d4c476a620d97a58e92caee97c0d86078773c19ae16e72d425d036947222e905e65903610020a29049987bcc2de643f504058552c3b96082b04358596c3d6a0c130ab48595412aa3c19041182b242d364ce505058280412961d88a1fac200414521e4b054d8f0641826095b0aad8782c2a160b4b0515859ac29f21eb50ab482b2419421d88af7ac308cba6a7d38a77ac2474a27176f584238791c10760b3b0fed8289c2ff65774a57ac20446d0972f5861187de410560a2b04058782c3e3669f0a67ace3e4108d74f5842e94e92a9eb4a75057f873fc189e7375387a8265cc1e970f58600905d42f7960f591da85a7c3ea63a4b17a585adc60ea5775860085ef4184a26e92dbac2fe42f720bb91dea5cdd6f4ea45750f5f8265caaea0a153a3a85d5cc0ea0b0eaabac5b3c19ae6074a2bad65d4109e7474acbac2854102a0acea4bac5a9ce4d215a6a8bac79ec150e7e10a0bac5bd43dea0bdf0f8f8a1d43b9a1f53042388e8c2c8d7a758b478773c142a7474a53ac58a42f7a15330e8982c4c3e261e57053b970d4173d7475b95a8313c88e964758be285d1288eb1ebf060f858fc132e16b70e7f85a7cc0eb1f530b1490ed414667a99281a82e4c2f4e1fa70ec68e4ec14761e3b0b3482f1c138e164935a850ed62c5215330b538269c10761e3b0f3d85bec150e16c70ee382e9ca66a0b870b3482c7464120819049e824642c92327f04ce821cc3b1a0b8d0faa831e42f8a1774b95ac5494189e1ebf0bde820bc2d6e09970b1f873fc2d3e23b50fa99fd0418e615dd369a8c7e47af209bd0fee94cd410760847065385a9c146617930b418eb043b9a087f0f468f6fc12fd53358b14879ec606e16490b34574d663f26d358ff98302c2c161d0b04058282c3c160b0b058d8596c2a360acb0acd8f064ae897e358b0485954114a4e358564831943d695635849998b9413ca15350b9a87854142a0be5040a874ccafa942358adf87c8c145d5c35851985a9c986b083b0f3d82a1c2cd208351d015e0d610761e7b0ee3859a42c92099ca81ac5ef4172649c8a01ac30042f7a0859062c85c3c6fae1df8abeac313cadaa1f9d0af091752b7ab0ceb0fa65af562c521e7b047d854642cd163d584fd82fec1076153b05d38569c64120832aaeac7f6c10760cbaa2eac28a4e3aa1dbd20ea85da43ae171d5840090c542e02) (ReplayFast.packedGroup 6 0x59238b14854cce446155d046e833742f2e094f0faf827fc2ffe6e830ef28267c3ea60a490f4e8771cfd860bc6b911c5bfc180217bd21e1831642cb20ce7064782a3c3c9e1d4f374187f943bca1d0f0b8787d4c149216e5054385a1c3d0e083b051d82cec3f7616a704bd87b1c2f4e17c712df9ea6410520acd35a850f0e2c521533356185a542f2a1f950f0b8237c15be6e830ef282c7c3ea60a492b8182a1c2d0e7ec3841d828ec3f7616a7061d8589c777238211e3a820a2b587163f3561d960c1292774305cb87bfc5d220b1b0f8d8226c7af2080b0f058542c3fca1de5054d828ac19d6155b050f87a7c18265b8304df87d34f086174cbba1c2d7cdd061fe50ef29750c39fe099727818307ae687093305158782c3e36095b20f85750e145240430b2d8256c2ab6080b0f058542c11960ceb044d832a42b7a2b230b7487f74fa06174d0586873fc132e4c4321b887d4c149209990ace8771c178e083b051d87eec1876693904145310e2d3e097f04cc9910e3ea60a492bc15e10e10020bbd16a88310c2d420b7d0481823e280870933050999e0c1536080b058d8cfe2af077e032d0159e0e3d7e4783a74194ca43b795b83bac18eee48ab2382105138789c10761e3b0fdd855ec4b7e46fcbac1c74ec657e6698b2c1d5a0cfd061f77050a8fedc10d60a6b04058782c3fe65c02bf41dba0c142a09f6b741cf5e4e6714e8385de9540c860556838afb8ba44142a3d78bd41dc40c13ca0a150ff285adcce52548304fb50a0e144e0ba71c108c222d9070c33051985fcce94154838a7f85bfcd105448385ba896fc62060c32b441c2ef4189e175f0b1f873fc183e0997278191c0c3d7d4f03935f984248ab157038fa98292415c94703a9d282c6c1136550304058542c1536155b2181d4b2416f97d038a7f85a7c3d7e6b8504cc8f9daaa070bbd0f8d8226c3c16150b06758556cfc5171039ebc94e92a2071e7b05d39e564606d7e03b49c878443fb66151041d87eec2f916603849a991c4a6517a0392df92d42b40740d1314c5a80e3cd2567ca501d2d44704172038515833ac39f214f9200482002b807080105a5828ac2b9209c90e7c853e43d825e10ac01c28a42a960b1b123c5c00e3cd256350f3496272800708cb0405820ac39f256710a7c5dff63c6616330aa98e2d472757bfd8f34958d2b7fb4b5119a85aff696a23e9ea5fec7eec40e27dfca9fed2d44476a5b193efec5ef43f760a7b0b3d8b3bc1076153b059d82e9c17f61da719049c7f62ff20bf928e4858ca83fb0c01162485ef2bdfb091d153c5bbf617d215bca77ec20042e42168cab7ec200411820c0ca37ed10c418017afdb26482002b5fb0a5d334c9b96295fb17bd20be9f3f44dd26ec905fc5f3f613f61dfb041d878ec3cf61ebb1d21593f62c5215330fed858ec3a76083b0f1d82cec2b0e16a70abd87e9c2a4e166912ec8c8247d3e0835041996df62eea1d530faa821cae6fb0a5d048e87a34476a4ef53b7a90672dafb0a290bf4827a4e8e1557d938482002cafb080104e487d34154268e0b4bec55ec3c76163b0f139ece4ea21417d85138789cbcfb083b0f1d82aec2af63a42ab3ed627413860aff2d3e5e9f62a3a727cad3ec7afc109e707ca53ec28543ef1727d8600830943b22335105138789c2a4e083b0f1d82cec1576157b0e9d89764d0fb16f1159094972e0fb76cd208699ef4142a4994bfdec7c8c19ad5fbd8f9185b9adf7b0abb1aac820ec128e162cb3dec7c8c3c461d233ede820bad77b0c01041285bc415e20c310ed885502fb7b6d3518fc8f5e44ff241dd2cde85adc29fe0997315e566f62c5217bd0a9982e5410aa0a8f062f82b7c2bbe1f2f04af857f4104a09310513820ec140e08850b428796413463698b15ec30042f7a45dd0a8e992f4d5ba16f50f7a924f2c97b0c010b1485ef42a220c910b6682b34927a5fdd042c829643a9e160f0412824c4ca7a0a070b038241c10760a3b059d879ec128e16bb0ba3897642cd20cf10438858b4887a1f8eb29ec221477320c5504d19d4341425493d860085ef413ea15f50657824c4b87a0c3f3e1e820ec3a8e0bad0bd685b74134609bd05098596c911a080b32069ac42f87b678d0b14570f62c52524d0f8f87d4c887a78350ea3510f6175a17ad0b6e8268c137a0a13041e8596c10161d55218657f76180216290bde854cc2a820c3b0b1d874ec14761e3b059d82f1c2af615270b349577416261713054e85864133955dd8bde873fc2bf945dd8bde87f7c3cfe167f05c79ab742bfa33713fa050776a73a35991c0b88e5addbb151d04e68211c148e083b0f1d879ec3d763942b56ed5e74f8ba625d0a8e963742f8a08250a9787abc2ec6524d06098596c1016704921fa56376e1ba1f7f29269f572e1bb0c010b1485ef439fe15fd05138789c2a4e615d041d878ec167608cd0b0682aec108e157b0e9d998c45a421540beaec58a42f7a15330e8982c4c3e261faf05cf87454986a0abb0b538b72416ea0c32b0aec3004144e1e270a93820ec3c760b3b055d8211c2af61d3b04e689764171a16f1292ec28c42a81625d843f8b4dca7397c5d860085ef410b20c59052c87e3c2c1e524d041285c3c3a2a779d041d82aec140e5f9d26a482e3abf3b093116e4831d41109779da8ba858a2af3b091d0f468313cd73a5b9d8412826bad73b619d0b7f873fceb39539d84ee92e34137a640d051e93b44be9a091abacec58a470420a270f13820ec3c760abb0abd998c410e21668b0cedcb342c51419d860085ef4179a084705238591c3c8e083b0f1d854ec16761e7b0b7d8289c174e1ebb0ad385fec4bb22c7f190482bc417f2163305d082b0c2cf1589da2d6827942cea1e750ada957b42cc208d3064a87c543a2a410d041782004177a0933208e855f43c2609130a898247c3b3e16090b2a822943d5609ab04058282c3fe61e4b0ad58752c18560c6b1bdf9f2143d69411daf368f5e4da6a421d05ef856fc3e2e0b370bdf9aa14113e424d24468304c142670cd15c2508762a220c910a7f830042f7a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1606bb85c307c2a660b5536859ac6464120c73043998a6418f61e3b05c385a7c186a1774b685df80c1492169eba85c5ef42a661d130589873f4173e151f2b919120c14927e03314c5042eb81609990ac89682c39fe660b2781874bacc17082527819a54c3fdd5a0b8f3f87ebc2a3e09310a8e82094b0a216f0be05c2dfcc8155c0b860085ef42dea1ef53d79832bac8174f03040f87bbc3ea61e8d215982924ba2674b2b005c2a1c2d0e083b051d85a9ca6254ff385de824cc1426165b0f2d8256c10160a0b0f05859cc3fe616eb040d82a6c3b360a2b0675820b4b3e60b7d0ab185c3416d959f3840082ef4fde609030fac82d343e1a0980bf79c200411f215030ffa82934130208a10bb651bce147616babd79de1cc3fbd5af38400828a4177a09331ebc8efe4a9260ca90b74826bc82e665733439874ccc56609bd0bf4830f4c3a21e0b0b05828ac19d61e1b0f4d8336c3db61cf90a7c9af44128617390a9c82ce4130215c105ac8cb042fde0af70f8b82cdc2cbe089f0b8a9138acae72d372768820048712080b0ff985bac185a62b339d9505ce180217bd239985bd43dea0b170a9b8317ca8e658c9169b830fccb66669304128247439ee096f04cc8564418e250c904e6551ce3fbe68730e7b9e1ce104a1591376e5a1ce10020a2905de98acc137a15e90bf49ca4cb92661d10e7c853e415921e0b0f608582c2c961e9b23585cece137a78630bd18782cfa920a2b0e7c853e41582173904c0596cec56608010514826f42bd217e927689724c2f4661d121c482b2414261e0b04058796c145616eb0505873e4185a1e8b0f6087744fa9162b3be59824ca85670a95135f5f2ce12e61d7333018b824142574b38bde92d44704223b52d8c87eec14f6167b1677820ec2a760b3b05d38591c3b4e32090ee6858cc2d062b32a399c30042c521533041290d4c3c5a42330bca821543c2e0a37056f8577cc4660c6d048e99a4c2cde0c713d198541c3a0e083b051d82aec108e0c3b0b139fd0411e20c310aa085634aee17a338462991d412c6163906098ea6429f16233973f8757a846740330e7f85bfc2d6e5432a619c2664152a4090aa19c265c90661e993019824743d1a5cd2a419d80cc123a1e8d2369580ce5cfe097ea019c5ef42a6615910a88832442d6e09973fa09634c3fb61631046a820ec140e16ff2ee98328c3d461684aee9c2cf4fe8258d30fed874ec3d321631046a820ec167615bb0bbd87f1c2a4e38212d4287c543e120ae9063982f72ada7083b3369c2aec19e146d3ae69858c495a616f0b569c2bc495a70abb0f5d820ec3c760a27052395dc2b9a7619d3ace82f3299a71d130589830caa9a717bd0a9982a8c3d462a84ac69c300459021628a469c79ecfea6083b061882aec2de17f538600879ec2af6083b0f1d82aec2c760af10bd885502b6a70c7106775ad4e18021fdb0ee3855041892099ca1a9c5adc2dfe6d52aea9c7424f1416d538e7f8265ccaa57553a14185694111165538baf9254c2b22087f34a9c54748f254953843f824c42a3a162923c98544419227f410fed830ec2c76093b0e9d820ec14761e3b0a9d82cec2b76177b0bdd82f1c2af61fa70ae38549c4bb21669058e8e08411aa68538a9996a143e2a1d150f848792415d216dd0eee826f410e61fdd0aa987a728f275d9316e4897643cf6157b041d878ec108e163b0f139e64abb270abb0f5d820ec3c761fdb05138291cf327382116395664e39f269938a7c85d6416b22f28a8c9c31c415e20abb0f5d820ec3c760a2705238e0849de966938eea987449da21e0b0a9c828ac29f17293b649828aaa5277b190b1958a4e3dde1d590aac8bca2b9270b4b3649c782cc3a14c9384ac9984c39f1549384658202c2cb64c6305095624e18e20cf0b449c20942c620884b849c28a43c521e6933b182794142a1fe50ef29644aee271e7b0abd82dec10761e3b059d85a9c3c4e0867218954c4e2c4e17a72189ce084f5317d13a50197e42ba270bb512df825ec2af60a3b0f1d85a1c160e6d90ac89c53fc189e16b704fb85d7c2dfe5a130b1f873fc132e56130b4f5d84e2dd60c2cab09c7d4c9fc5661385158782c12b62e98ad09c265c2c7e1cff060f85a7c3b261f53052482664a02665e3041d87eec2f9262990f529a4e4ae060c3b051d85a1aa02716290a99820d4186a60c0aff1c5a9cdfc71d75061953f8e89062c5725f1820ec2d4e0c33053a82924f3c54be38600858a43fb61e7b054391bf42cd208350bc487b94e2e272e2b2f1c58a4a2061532bcf1c300458ae448304149c5c4b5c6083b0b53830cc2f6a1d7519048c08c3f4e1ee50f1d85684a1215ae3860087f6cef3a72e38ad085502a5c70a070b03820ec14761e7b0b5d9233299c717d104745d38e180215412aea85e4289c70abf055785afccee2156f05ef8787418e2099939b8988c415762b91349c5dd8e40125b38abb1ccb44157567639ebc824cca4c61e0b0b05828ac3d361cf90a7c9858c1426165b0f2d8556c10160a0b0a858232c2f5609cb0b35857743a661d5521845858e10020bbd04998280c16fa0a430b9c8304c13021e5b056087b04141609cb04b98ae4aa4c71d1b04ad8304c14264c6304059918a98c7093321c4874ccf1116463854d8c614b9897863851485fa4c3a16863840082ef4c7461d9905cc9cd0c11f17fa38f3d855ec10761e3b0fdd858ec77721fc8a3d1c20d42a317ba3846582b2c10161e0b0b2d87a6c8f0563a3bd419d68c13ca0a952b419268cdd0575a38b5b9468c3cba568324d19ba0c142a6728a4d1c5ccc126571a38631823caa3474b233b51855743c9e08df0a9f877fcd58576a385af9ba0c3fca1de50a7f830042f7a1ee327918250418b2165905478753c3e9e14fd0b7e8743c2e1e59230fa9829242dca0a870b43820ec14760b270b5385e9c11467a98a791c5bfc2ebe5ac2ab91c29ec2cf6153b059d85c9c3b4e4d70a591d5a0cca467523369196b0c3dbe79230ffb5b48e191e79230f3b5d48e2d2a7923047b5948e3ebe1df73c91c2854dd05) (ReplayFast.packedGroup 6 0x16290ec89acecf1761e5104a88215c2d2e091d052e87a3495a608f0bc5dc5ef42a664d3b065182a8c2d460b7f048e829743d1a39d919bc938342cfe0c710fee833bc510615bcb59dc5ef42a661d13058987dfc192a0a5d05198f4cc9de94d3b864a9596aea7716290a998237415ba17970edb827fc2ffe15b30ebf828bcc2da4235052e8764485594e3b8400828a416361f1b04058782c3fe608cb05a58ff641301523b9dc8927aac477483b058d8202c153633910bf19d0ee14e60bd2aa1dc549c82fa0b3b0e9d9ece2b07751db21ed953a290771dbd0ade87f7495b66fdb37558cf0c2a956fdb849982b2cd8a21e0b057987a6ce3b57bdb856d93384e2356bdb849987c6c3c161edb053988f0a87b709c528ed8f5e415361e9b04058782c2a960acb37555e76e3fb61ebb0aa0820c42de171db99c88774aa3b71e7904e28f064ed557edb84188947abdb7080104998d664105a09730fb68204c3e4216c50ae287ac295b70a2904999b5f42bd20c3d04e482d2c3c160a6b0f8d876f43dba1d7304b987ad42fc60ac50b6287b14138a15c504e19996c821a16b70a7f8265c2dfe6d5b05478317c139e1f2f0b378757c2cbe1d91064a831c46ca56d5b860085ef4189e515b0b7a87bd43b9e287505ef87f7cddba0caea8add05b4c2b76ecd04179596c2d7e0abf05578787480d1565bb9be825faccb71dbf052e93832f4b7080105de824cc11960ccb04058282c2a960b1b0bb5827243b7a0aa1054685e0c88b709730bf15e16e1002799b046582b2c10161e0b06258552c3d561f6b058d8582c2b9209c930cd876f46d0a439b304d87d342e9a09c10550826028737080105de876643f3209010499854243ae616730f925e66eca36619b04279ba6a933709c528f55c66e14521ee90f585866e10020bbd047a833d43a996e9b85de824ccc1361f4d0ba685f8c180633f9040082c6c2e361f1b04058282c3c161ff30ab582d2c2b92657d04e08303289370bbd304d87d342e9a7f1b0621855b4e635609b8fe18770ca9f17f1b85de824cc3e9a174d06219cc6c2de61f63062d8202c2a960b1b37555cc6e10020bbd0ade953a4e8e20b1b05be82a8410161ff510345946e19d60aeb0f058542cd2371f1b0ba591baae2371edb0aed8782c16161f1b0fa591baadc373421277a5386e180278691a898ffbc13f615fb0efd820ec14761e3b0fed87cec3ef60ac72c0d85504176215b90bb889e2c7ae2170510e85606e3db26370b40dc2004168208c10f965406e2af635130f1d8789c66a15feb84059600adfd7162905aa85b642eea09f9051a82514d1261668b5f5dfd04ac625a84b9f5d3fc4e3d553eb84fd858ec3c4e3351163f577aee6e209312d9c821c4140a58d31b7482354d1260a63061c527ae2f8a5892b8f5c3074a3d70a232755587ae2cb6095b0aad8202c3c16150b046582d2c113646ebb755856f2f5d7557d375556bae14464ff1390152bae3af20ae105e885412c5d70bf920fe85fe2f9d71fdb2f3e858ead9d7382104ae9c3aae9d708cb05658202c3c16154b0b058c7e42b9148eb84c685732e1d75d931728897643d32157b30ce878ec2c762c72bbb5c7f8c2cb6766b04ad51dae14521e29350156dae90b253fcb5b5c31c44f154b6b855d8ac4ca6d7083b05138fa7a86d70b410fe85f5ae177a1e3f1748935ae47d20b7cbab5c28a43b160b1b27fc515ae14520a9b0f4d8202c3c161d8b043582b2ca50a1eb50ef4832a2dcd745110400539ae10860b7cbb35c202c3c161ff32335cc7e4b8057a6b9fdb9daac10d64c9127f85c9ae66a233711ddf589ae180217bd05d38c0d43f4d6c6b8a9998f543b260873061a85dd42d4a0ce4ac35c30042f7a1e7b0abd820ec3c7609fb0b1d8789cb6ea17f8a7d5c5ef42ff20bf9143c877642f722b70add5c28142c761e3b04035ceae180a1744a9d5d7aac11fe0a5d0f5f972a4f746080b054d91e0c12b6155b11c18782c2a160b4b044d856f413ee41abb75582054c6515eab84a499ca2dd575339051453aae3cf276abb43182e7416be084f047f9c24c29fe0c4f2d7982794142a1fe50ef29732c403e09f70baf9dcac2d3d64ab8be4830a43f120c49349c87c44b1a61fdb049d85d541076153b0f8385c1c716d772b84cb9e8ac2d6e163f060f904ac16ea0bb512df879ec12f6083b051d82c9c2d4e16870bde87b8c14921f530f729120c2c66174305c98228aa25717bd0e7e935c2825716ff052487d4c12fe1cff206885f2416125a1327f15e8ae2d6e0c010bde9bb2cf3967bcb0f7a857d42e7e0cbf0b14829243ea66acb0ee382f1c2f8e083b051d82cec3f7616a704bd85e9c3d0e17c9190482c24186616690f52820d4ae057bcb8fa99d72cf8167e8b058e85b1c2b8e083b0a9d87eec12763bb911e45d72e2f7a15330b899fa2c3efd79cb85ba82ed44b7e1e7b04bd820ec147616a70b4382f1cad956ecb85f78547c3c3e640aab65c30042f7a72cb0f7a857d4d5970a490fa982672e5970a490fa995c0cff461ea506195732e14524b8b193c8c664195216e904fb85d7c132e16b704cc9392c2c7e0c1f3a8599d2c193e0abf0b3f9f92cc886097eb3a5c5a7ca2961dbf052487d4cc8867e03041485afc3f76087b162b830f410760a3b0ec9826f4cbc61f7b0b6e878c42eaa0b0905745452efc96097f0e7f9910afc970c3d04de87e8c9fe54e4b8ac89d12c180216290bde85bd43dea1fdf05f785474139a08470b23820ec2a761e7b053d9fe42e89717bd0a999ee2c3a260b130f3f82e7c2a3e38e90a8e96144109208290fdd859ec10760b3b0f3d8769cdfc62b20bdc5c73fc9e067d130f7752e2e145209333545832a411960ccb05658202c14161e0b058d8596c2a361e9b06098284c630a4cc519e25462eb672576304625062e5df20bbcbf45c29243d1a099d0ee382f1c10760a3b0fdd830ec77726298b545c5ba42ebe628ab945cb7242a3a5d92b145c5adc13ee09972085858fcea1609af0bde854cc133208253b858328c3d46167f0f0f824c416aa6d0b0b4298a644ef2))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x80b04359d65c3c160acb23b5828a419526d9784ea9365e3caa1eb4bacbc582c3d364c96b2cbc256414aa1eb50f6a87e8c4e3149978aaa905a2e32f089504cc97bf2c32f0bbd0499829cc19263b510bf153a5e3b7231b6bb4bc5a4c41e156978aad8c7a456454697841783094189e16b70b1f821fc12fe543b0a8e9c3aaf92f21f91e0c5725e3fe60a9b264bcf0649e2d7497850a960ec9c1231f911948f062b12f0a151e0c82a6c1016086b33825825e3f3a7616a04bc2e74a7557f17a8bd825fabe2f543b1f4f5bc5e179e4f1798fc9daaaee2f557d20d555c5ed67617beb38bc253c3a7e0a2f0adf83094ea754b178a90826c2e62f15550fd19145cad9252853b649cc541716203b050582f6c7f054517947c83324c221591784059b2a2d22f0b1b0f8d8226c10161e0b0a8587fcc16961f8b147c96b1aec2f609b2a9088ca4aaf946178514824cc2bba5a48b50bc78b4c2414a1785038581c10760a3b0fed8289c2bf67b3934d65305ed2fa25d8ba0bc7b14f8d154179c0487be2c82f09330ff98202c1636165b222d876f2e02f080105de823d419ea154cbff3d08d42f7a1f23049182c8c3b7e0b3705ef85efc2b1e165f0f8b85afc157e15fd0612950eafbcf6d4704f2832d42a6a0a150f0a8205417ca4fa70ede856f485ce09c306098596c12b62b2304058782c16d60ceb3d73820bc8dcf1f230f5f5eb9e10020bbd0ba69866cdf4e17010f3e85a3285cf1cff2673820bab9cf1e8d0b0e9d03299cf50e70acc82a3c3d1e094f0fa79be9c2b1e0a5d116d900d2a1cf09970baf83094d2ce45670b5b99d9c2f7e15bf29b359d9ed6ce536705a787cfcdf4d6b678b27824fcdf4e15bea9b3c7afcbace23b53d9c9d59abacf0a3f04279826ca755756791da9c834dcb24e84a2b3c7dd42d1e6fa705ef5a59e189a1d913d339f99c3a7e0cbf2ae35f99eacce0b9f0a8f925d414ba544cab33c53fcff4e0a5d39065e99e180216290f2085fc43fe21fa9053b85f5c3bae17bd052e87d4cc0163a4b17a59b8a42dc97867861d858ec14761e3b0e838201ce7556067852e91a1280cf5fa705145fe9eb5fa4e84afd3c78a4e0056fa7b04d98ca29f4f0bbd058d87c6c1136080b0f058542c119608ab0b758206c15360ceb042d8556c1826081304e182ff4b34e167d30cd8588ab34f080105de92c9c2b320b990bcc8239c2eae088f0b478593c2a9e0b4f040782c3c2a1e0c450f0787f5413720bc530539ece43fb6163b041d878ec13f615870abd87e9c13f225d9190485dd42eaa09a5327e5829e2a664fab2c35827ec3bf625d9041d878ec150e0ba705c38c824b6fa6c6aa593c3004177a17bd304d82df42b0617830fc19cd1c858e1cff39138216419ce1f5705478253c181e22db0fc789ba4184a091d04fd877ec10761e3b0f3d87aec4bb225c9057889f64121d72278600858a4b38e48270bf88202419ae0cb71eea85f5c14ba1f530f4693bd47f7e099ca413daf1c139e092f0ee7828bc159e16cf0fe7829743ea65a85277a940d42c8e393536415af1e184a1d91359d9371c18be0b1f0eaf9dbd4db8f0a5d277a5371ecb8e1d3f2ae3c2974e1e965c7ba9d945ecb5fa081eace3c30042c520a410f288254410d20c690f2b85b9c2d2e0817061287644123a0a5d1eb9823c2b58f080105149f814a50a1d712b02832a2858f0bdf0bdf876fc2b1e165f059b856fc3e2e40b90bf78227c2d7e0c250fa985ef4d68e7b390fed858ec3a76083b0f1d82cec2d4e1fa70a938c824fb916b47a57e8db54157d734785149f51c187a700306545f51e16da363d04165b51ec3d6785b3ded995ec3d7e4a470acc82a3c3d1e094f0ea787d3cb0767e7b060788b6cd9f61f1b0f0582d2c13927efb052e832543e464034a523d8a1c13860c130bf182b142d8a09c50ae29411c11ce1757044785a3c2c9e154f05a79f5ecf4fa4806a823dae1cff0e6cfb3f3d5fe1e3eea1d17049b8217c127e0b3f0f9f8573cf4fa35990bef5ae1e10020bbd058d87c6c10161e0b04c585bac10360b4b04e49bdeccd0e1f75067a82bd43a2e0937042f824fc167e1f3f0ae7879bce4d61f6d19a89daec107d668784009f9ec2f46082d0fb6823b415420c3d271d58a1ed10e0a3f26439b3ec109e7e7aa643c2c6c10160a9b04278ce44fcf66bdb0bf15a21e2c521533388385e543f2a1e17051b8223c10be0c5f056f8577cb0767e7b04e79b3ec3b220c950f8d8782c169609c906449fbec163e1f53057282a1c2d0e083b051d827ec187616272bba5c41ef9f61e79061287644147e6e06af03c2474aef56e0785de9c01c11ce17570b478593c2a9e0b4f063e879f4a2da7c07367d945ec2f1d7c078f8d8782c10b61623060985f8c3d8a0a0f1a89897644ce648078bd18763ae00f7e7b06369b3ec16361f1b04058782c3fe608cb05a58572413920c8920869fbec29fe163f064a9f7ec39fe61fabefdc58a42f7a1533059e82c4c2e2609b32a26929d42d4e0aa9041d8771c104e264ab0fdc265c2d6e6efabf7dc5a243d124e3ab77dc8ed4dcb26e0d040092bec1512168904c0878243ddd4afb8514938ec19521e890b0487bbaf9f77d7b3bbd820bad9f71dbd0ade830f4650a080b0aa582724dd560ccb0b659e96c1416150b0ac58306c13d65edab7bdc20043e42719abbbdc28fcb075577b860087a3414ba4ef525699734c108e1e99041d92324fdb616f0bebdc2004177a1d9905cc8203c138a1778b2bdc20ac1456162b04058782c2a1608cb348d545ee192a0c250ec89cdf2fcf70c010bde960ece3767c7b042c83164181e22db0fc7832543e460a5d061293bd4691e1ef8be3dc2ef42f7a51bb0f0b828dc18be0adf0aef8273c3abe0c950f9182974184a1d91048e93bd4108e16470f239dbd41076153b059d87f6c2df60a270ad385fecd35a17f905fc8b1fc3e5e1ec5174c8204c17fa203b0ac1859e42bfa48c90f418c632e377623b0499546ee83760c250417506ee2c7e753b0b5b820bc3e464ababb5dc289c3c4e083b0f1d82aec2af625d912e452aee1802) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d3f0fef976bcf41e1cf6aed7c2524c35e0bdf0412824c42a3a71af143a87c8c2b9a4cf536fb5c6beb25e1dcea8d7c265cf95d61afaf57955f482ee1ff2af57db0bcca9d6eaf8bde823c415761ebb041d878ec3e8e0a270efd8fa7c17f236e3066185b0c2bd97caf84129b2bab95f4dcf2dbb5b2be177a410f04279173c3f7a772f04fb5e2be2f7a15330e8982c4c3cfe1f7f0b778940c5ca27cfd13c88d9329e5f25c90eb75dcbece5e569731c459cbea25e1cff0baf988bcf25e1e790a7f974baa65f0a290f14879a4b4fa4066ae97d8e244706410d3ff395c5cc2b609e527045e4be105e592fae4b8202c163674970ede544be12666c2f2abe87fcc18161d0b320b8202c14160b0b058d8596c14b6159b0ade8284c83165b70b117c59849d5653ab2c179b0beaa067ba30ede856f4a65241ab14bc8256ab05f1cff298787f3c179e092f0be7828bcfe821511064887f6c2c761d3b041d878ec16760abb0e7d8281c2af608070a9389764bbd638210f8a99a629b9f710f0ede9573e16364ce1348b5173e177a677723a7972a410161ff3054d82df4ae9e4acf0efb87fdc17ee16f704bb9a18c85ee1661057b93ca4d2a54acfa78b824bc2f9e162f051787f3c3c3a5f4f378b93d3c2cc27f413ef387f6c2c761d63041d878ec199e0abb0abd89764b6715f4fab27955f4a5914f4fb78b9dd3e14ba5156aba7c23dc9e2e09cea3a7c79e4d89e0adf0aef823dc12be0c9504989a5f49a9e1d5f0f0e9653a9a9f16610ec88597cca9f564f23c18fcc4b951594f85de92dac11e20c710bd8859bcf89e564f060994ca43ac64d6b0ede5593e1002165b04ad894b410161e0b050085b8415360ceb16a89f79af89f165f0f918d70ad89f5e8f0ede856f42dba690f21c794ca42cb6095b04058782c3fe608cb270482d2c13ca578f0efb9dc5cce2d578fbdc7827dcee2e530ebdc7ddc3cee2e1ff70b7b87bdca71f4b6b260b8b942871f17bd0a998328c2d4617b30b3f82dfc12621e1d0fd68751c168e083b051d87f6c3cf616bb3d9c952a2bd1f0bbd058d87c6c113665d704058782c2a161ff3054d833ac2ab60b7d06098310c3ac61cff3f8785ffc3bee0a7f0ebf823bcc2da6b0f04988787418e215bf0ec89023e96d608f0bf87d8c3c961e0c9535879dc3e10fe16ff25b59305cd2fa2e511ea15ac3eaafa174ca587c5984a592530f8ec887afac61f1ff70b7b87bdc3aee0c95260b950ecb6723e9f25b59ada42cc2174cb487c24ccad2e5af0b887c28a496ee610f8f149eff2821f084f3d075f83e86224e0eaf07d0c444b7e4e0f8f2e924daec1f0a290654822c4e36d460f84ae96e0af41f5eab35fb5683e13327636b507c58a42a6609b5046a833542cd208730a9e877cad81f0c010fed8541c2a8215b906625103e140e1607041d828ec144e15fb1f4f85fe2c01f0c010b1482fc42fe21f370b6b832dc13ae0999041296ce4dc621dc8b5fbc5adc132e53f6b9fbc2664520153f78baf853fcbbed43f784cc82094e5155df78b1f927dadbef16f10b5d828ec168e17ad05d68268c2dba23830509527de189e6cf72a7b85ef4e5ee0895061285bfc135e0c1f0e7f85b6413323331137487be42e86211eb97bc5bfc105e68f7217bc24cce7d659170ff95b3deceee54f7054a993daa9ef099120eb593dea1ee1fe5387b85bfcd1ef1ebf36eb821fae1ef7ef12df8543de2dfe082f0e7f83094135e087f04bf8266496d62e50b3bbc24cccbae569720f856ddefcee697725bbc28a41266097305098796c2ab61d5b1de18282c2a160b0b0f458226c10966efd38db5a5de14521e2930bb5c5de2cb6159b18c2585de650a41778405972a2fcef1dbd11c182c6c2e361f1b044d8326ccbae0a1306098202c14161e0b0a8582c2c3fe6098b046582aac2b5617ab054d8316c3d160a4b04e582f2c13560a2b05d587e2c3cd6418b3e5b976a410020a2905de824cc3a6615a30539855cc3ec60a4304219bea4a36e0ca938db82cc43bd21ee904c087ad4956e15e50b12832943e8267a8b8dbda2dc100151b78400828a43c5208e90ba88260411b272b72d5b87ad4154a35050bea56ade2a6a62b7255bc289472ed72b7840087484e48962b7be3c857942c497cb78400828a4c96e09810484825a4410964b7840082804198240b704b85a2de12e2436b0ab85c2de104a6952a85bc59849d566684a05bc2004130215b10ba0833043ae1773786098c614998967379f4f8af6a8e6f7b390e9d82cec2a4e3e9f183a5ccde986e1faea99bc7eeca6d64bfca19bcfa7c58fd7d37aaeb8284aba6f15330442826142eea0a050b318d38a8a6f089b0a858556c672d6937a188924ded7fa4bfd0414830a4180216290fc483124476a6950bb1bc5ef42a661ea30b3f82dfc19de09311728831c4157652e3041d85a142a0e09b52a69530de2f7a15330e8982c4c3cfe16ef0fbf8d12c12620c712d9c94b8c15761ebb041d878ec2a0e09a7061985ed414ea0cc50b7c82612d7af0c010b1485bc477820abb0aa0820ec3a122fbeb6ebc547439fe7156baebc8ed4b63155d7a0c58304acbaf0b1b044d8202c2a160a9b0aad8c612e3af1ebb121082732c3af0c21061c5075e2cc2159104179daac933617bf2b6bc270cd50966d78e8c82ad44b3208cb05658202c3c16082b058d8596c2c161e9b20ab8270c18260a1318c28ba6412c6418b3bab85984e8ae17cf0fe78233c199e1e1d0498948ecd2717757aaab85f3c2cfe1fbf0eb79d15c2f8a0c7127f882afc4b920abb041d8251c3e8e0a2d0f468f472aaaf795704179115c3d7d79578a8e873fc92ad6957852185d9292af16ff38abc26bca2af082523c95855ee8760932a0abd615c105e3c1906098284c5d32418b3a2b859849fe2087f060085dbc3d7e097f04d785f142a3a554924649f3ac5ab1745785de873e4eb1234b8a22bddfc49fe24848ac2bcee4c6309685785659215e98e23c18b82bc20ec2a7615a721415015e3f1258d2bfcbc74543e2a0c9f2dcb87fbaef2f084705239867410761e3b3ced56e5eb92e) (ReplayFast.packedGroup 6 0xb3018b14878745ca2767f0554878c54801830185de8580c1819bd01b43e83003ba032e990f2d8282c1656cd018fd1855543a09f501843fb64043c3a162904d785d7c12622e81520082aa4ecfdd90184d7825fc2ebe621f39f59a4dc105df101b10f825fb62031e1d1ce474406adfa154cc880c28a42fd238a4d080d8324672dc1018b1483135dc028e0104d495bfc3bedee018b1487aa4adfe08f6c700f680413edf6019c1095deb6c034b1704007580618020a270a93820ec167608470e9d8b5641399da018b1482664cdfe0aa90f34a300584020a957100bb004135de2018a8e821fb440308252c8f70806403e0a95660082dfc175e091d7600c20942c62a400e600da0fc95bd8c0185148c66419525bef062782a55c001a4018b7887aec3c760c7b0614820a418926bd6f400c3004184a53371f4f830a4105223b52ea9640063c622942f000c7afcdffe201f0e7f858fcadbe097eb7ffc73fcc7fe087f0f18854742dfe163f29ff85dbc2f8a5d930b7854ffe3baa5adeb1ffc21fc3c62151d0b7f858fcbb265aff0b78830a4184a0b09041787f94183d49ff841d87e1ae3ff165b0f2d8202c14161e2b05959bbfe100a7416a77fcc9cc145176ff8be289722adff0997337fc5adc8dff14ff207f5ebfe40121f46ad7fc7eec14f6083b0a9d87f6c144e16473cc95f3fe180216291282993fc2a8224d13cc9593fe3fb67583041d963fe2b761fbb0444830a2e1ff1fdb1de0820ecbfc540ff8baf830042c5217bd04cc9c5fc2dea1ef50afa82f7cf2fe09cd04238291c8a7e083b0f1d859d43cf61dc70f5d82bc42cd21e190fc485a72f2ff151d048e87f7c403e0c3eb8bfd20fc94fe1ebeb0bfc7c2c1916080b0f0582a6c12b63184bb3fc58a415761ebb041d878ec3cf60c7b1682529fe39fe643f3e3f85bfcd5be082ebe3fc79e49d566abf0ec6833343d1a0b8d0466936fc152a0c010bde92d448a7e15fd0f818740c5e0a08010ea0910fc2a420b21043f9b75c14622b8137de85bc42f8a7dbf0ff29797afb7f086f040f85d8c59094dbf8400879fc3efe66bf0ea0828c4887e1521054a914fc590a17630b7785f142de261310f5d9af5c3c762f12b35fc3004b6be15412a1f87f6ad57f0c010b1485ef42a66633f04f292d448a7e533f0a8e827342e06160d2daf820a43f760c7b041d878ec3fb608bb0f3d85bec3b8e1ebb0aa0859a456421db10be2829842e8615fd043c85c4cd595533f8f3f9280ac67f613f3d6f50cfe108e0a47041d878ec3fb61e7b0f5d9647aca7f71d70b78514fe2c5208470b23820ec2a761e7b053d8b412c27f08010bde854cc162617130f3f85474987e1d410b06910fc139a787305908591c3f5e153b2f2f829ec2a3e0a95314c530feb6be6b532a1fc2a545311643f900f9a0fa887f080104c08bcc43fc1683fa4ef825fa907f1cff0b7f82a5496a26fdf0f5f5ff7e10520bd92daf5bf7eb3be087f0bde85474b7be3ac1199982f32b7bf162904238291c2c8e2505041d878ec2a7638050f3d87aec14f61f711a3c859a28bbf77fd0a995e77e5ad61e32acefc807cf1bd69dfb26f942da93bf163f0627830042c5256df05f885fc414ee0b37348882f22adbf1ebf0b7f87a34f5bf0a953a5956b7e2aaa1eb4b56fc2254b7f94adfbc6f87afae5bf0c010aa09634c187608710f1e8a7cad9bf0c010bde821343f1a3b70b26fc59849d5642e8bc6fdae7ce1be1661275595a12e1bf0c4f0600858a48ebe1e5104a882d9c2d2e0999048e9b86c3ee1475f8baf85bfca6bd5b5f86249015ad6bf0a132ea48fbd42cb5535f84fb826649cbe163f06009697c12fe091d24649de5c9de9455f85148c6646d82086306548596c13ba15d104059d84cfa915e5fb309825643ef14e5f8600858a417e217f1065b9527c17915a5f8b3a82094993e08010417825fc135e4eab15028db0410c6165b0f2d8202c141616eb0ef5830b4d03609810490830049dea1e8d04238591cb79a083b0a9d87f6c14f615410e84830a2d73f31d50baf830042f7a6e9f042c8339c3eae1e770fc782254184a0999048e9e67e4dd209fb0efd82fec10761e3b0a9d879ec3d760a7b12e05ba7e18021629394f8254416ce1697061282664123a6e1b05785ca7e184a163f04fb8225413324c9f2f7e825fa993f0cb7157d9527e5ff24ef4b24fc5ef43dfa0a770ffb87dfc913f0c2538cb5c27e12926bef05ce87e74f03e1e790b7f9e47ccbae1cff0627853fc3d7e175f064a87c8c2c7e6ecd2a968265c476a5d1f8600830942d6e151d32969c834ea5a419cbc8fd9c5ce23d591f8b1485bc4d77a255cb88fc73fc189e0c95370f9c7bc3e46761eb70fc265cac3e761f8b2f9a87aac3f163f250685d7c2d6e0c252b2d5a87e8dce163f0b5b9fc5c3d7d621f8ff98742c10160b0b38bb5b07e144e17fb3a0fc30042f7a0bf930d685fe2f03f501f04175607ec21e0a28b40fc7ba4f60a1fd0b80fca05c3fe5501fae4b82854eb2e4f1704058782c3a160b1b0b2d82b2c3a360b0b3ba256fbe44f2166ab5f7d46a4d2de327918cc876f42b7a2a053ab7935bc39fe456f3c97879e42d6e0c2528f79c7bc3e4676eeb8f7d7ef43e2d51ef84cb99c5cedde1d91337782a3c18be54eebb77c2f7c2b1e54eeb377c30042f7a0c4f2a7785bd43dea1fdf061f878742b9a0a4730ce878ec3d321e311858553bece2e7f6f0aef8757c2cbe0c950ec887c8cdb8e76f531b782c7afedf436f0bdf82afc2d7e0c952a1d8fa7cd6de166129d591cdad6df7ceb3e7e95dd4113e636f85f29382286df1d910f919acec821a4696a6b7ca3e4ed91756faabe94ca4d85e564ea2b7c28a4187a532f06545a5bec35e4e6f3737964bc2dce08cf066b8303cf95d6e6f8612989ba9cdf0c010bde85bd43dea09f5058b854dc18be1d3f0fef976bc195d626f84d7830042f7a5faf042c8316414b20b8f0ac788b6c3e460c950498877e45bd61dfb063a878ec3d762dc8afd7c5adcef5d6faf99259f1629f5f7a0f0abb5debe180217bd28d785bd43dea09f5058b85a3c18be))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc9f5670c24c56a82d5410b428268c1506f8e10a88832455182d0412c697e3862c5217bd30ce9234c82fa479346a0859a4704215fd05ce82aec10e2098d3bb5820ec2b9a09630fa385ab42bd9ef61860085ef5bac2619d53b085bd43dea09cd0fe9857334ec316292469859a410e2d021057882aec10761fdb0b7d8771c144e0a5d58d074d8611960acb04058782c1056160b15038c7e4d325dd618600854441922e9612c698550410e21fdb061d820ec14760abb0f7d8741ce6e299616810875bb32c3b7a1323a7a5862c5217bd047e87f7d6a820c395460873ed4a827370d0b0c20052f4216610a8883245d4c20caf05f787c7d3a8290414a50820ac2c56c4410b04a99861016150b0b6887fcc2e9609810f4482b23d4c30c0105149634c2a8216e90fed830ec10760a3b055d87bec3a0edfa14ea0820ac18560a2b0b158202c14161e0b0a858232c139609ab053585d2c1952770504aa87ad5a0c2081f054f825642c121725063282b23a0c308717bd0833c416a208e90b0487bbd4f02086eefd0c2cbc3a5e1eaf0438bde85a042152efbd0de19d6f4308c50671829e32f430c010bde85a7dd74216f50f7a830fcc33a0a5d04e67ae8727420a5d4b50a52842d5e1faf495087abb27439da10b5787ebc3d5e619d20be9f3ac14ba7992ced0c25554f020a5d7cd087efc3efeb5a185b79764c2de20af1051887ec4176258d2fcd0d86755342083b055d8ba049e5da9a18fed85bec3b8e0a2758d0ffa84b9a6799304c6856343ade0a7942a07fa86180217bd0a9982c4c2e261cfd0b77a150414f20c610fd0826732d43151f0ff7a4a84103dc6a18b1482aa43cd2410d43e0b60858442ab21715087c7c173e0a9f064fa4a86bb262e80f150f3c842de20abb0f5d820ec3c761fdb05138291da94294a1065785abc3f5e7992ea50c2fbdde4194a184008295412b290416850a75058882082b0615a188410160a0b04c587a2c516215b0e850cc7e415c21ff30b058202c3c16168b0e95824ac17a22218f790c547cf3261feee790c30043c6208310f3f85abc3fde1fbf0fefa41043ade0c7112e49ab4c1576158d15fc6ac862cc21511619082d443c6216af064f87fbd2082c440e190fd484187e0a9f0f579fd053a821fdb4310820ec3a6266d2fa90c28a542421f1f0f7782cbcfe820a554ea087f6c10560a2b041d8202c3c160abb0465829ac93d60ca90f5a8775418dda1218bdebd8841576083b0fed85bec2a0e7f41057ea488414f29440fb10c33c493d61d314310a750429f21e390a97618861452082b0b158202c2a1608cb0ae585d2c195298c10b4487cf413919221865782fbd2082096ee110c30042f7a68935ea08281c2c0e1511041d828ec3fb60bbb0ee38311cfe821e490b7a87bd42bea1ecd0be982673b04317bf055f85afc2fde089f05ef878c52042d0218f2aa9e03204317bd0a99855bc660649eb055d85aec10760a3b0a838289c174e0a6704628338c15c615fd04398564c3bba71a2c3e0c30043cb2c1c155e082afd4e820aaed5e0ed70507829001057885abc193e1fef0fdf831c5878390410eb760f062f7a16bb0f5d828ec3c760afb0523820e43a4609830be66d70618020a290b3082f0439f21fd90415828ac39f6080b0f05820ec11960a6b0fed832a4fe820caf05f787c7c13aa3cbee0e0c28a42c621ebf6e60b1b042cc21cf90415858ac1016150b046585d2c195209c90af4b36038d830c010bde85bc4157616bb0f5d820ec14761e3b051382bec2c0e0a471b7482a0c187217810b1085f342dfe3820ee60c7cf55982c0c104bf6b30618020a290b3082f0439f2082b04058232c2b960ca95460833c43a62169f4c60c27542d121fe8d460c5ef4157616bb041d828ec3fb60afb3fa0823f41871c0c1860085ef42de216bb051d82bec2c0e36e90541830e42c421e8d329f75d06187215fd0b10923ab4e8316bf0bf78227c3c6290410ab78cc0c93d60abb0b5d820ec147616fb0a8382bed288208c50fec8338c2b020a78dea0c58c465e216f0cea0c53e439f209593149735063c7214f8c6a0c78746b91f541840e8ce5b6a83d4416aa0c58a4140e52e352a0c20ec10e22fbec2a0c5f15b282200912e4765062c521e7b1d047a506100214f92488825949fe21d21221f7450610d60c6b05358202c14161e0b0ff9878ac15560b2b04d5828ac100209590fbc9b84439f209810ba082d05ee021e050b12878e41009da418400824cc12b20a550f5a821ac18d60a6b04058282c3c161ff30595826ac14561cf93708826042e820b410552829cc1609f441860e8a814e7d5d44184988221328830c71323a791062cc20b516220c256414aa1cf9041589864185598418b14824c4b6720abb1978820ec155221d0e820c21c4e6e190418f6a878e44531a04184cc87874184a799effc0cf064142a583b0acd8f4a463f1af81bd7f857b39f0377370ade63e06e02e1f6b26709946baf030c1d05f09266bcf0349eb0ab769e063c721ed514e461e06159640030f058582c63f19b818b148289c2c4e1e276b00905f410760a3b0f1d85ec42aea08470463855ec3ee209cd0f1887ab4d71a1668e6c0c28a50b0209e9065482b2ce9d61e0b0aa48582cb8058581f4c09d9ac12660a6b0f8d9d7e3d3030933043582c6cebf189818b149dc4c9472166912ec820ed200216a70eba92a63fd0317bd0a999d75ce9661fbb0b3d8b3bc3b1a083b059d857f4174e1da70ac989c4b8d038a8105ba896fc3cf60b7b041d82cec2d4e086722ef62a062f7a48990a996ca062a663a4b3cef8d2ebc5030c010bde9f7f4926e0c290414879ec12f6393b0624820ec1476177d0aa0827ec3df60c211a0c692062ebe4b511998b02041386a0810b7f873fc3d7e0a230417ba004926e53370bfc9ff7c7275a0818a8e8a9e3810308010514a7c0410a20a516e8067c06109e3199150282add6e018f019c108d9cbee0309590b926dc064b32e7010b7fb1c03ce0340ff0f34a30038e0373eb0e7f83004105ee801299b8fa7c185208290bfc83084b6bd) (ReplayFast.packedGroup 6 0x81d28d476ec618021629393e8cd443f7e0a270f138549c10761e3b059d82aec2af61d3b057885bc42f62087110447b6c6180236f10bde736c63ab20ba30fbc87f8c3b0a0904cad8c565c3d6e2e91058d87c6c1936080b0f0582c2c3fe60bab0f359cfacb6d1f1b1997c93aab63630bbd0eb187e142f0a0b7d0eac8241460521f78df58c232c101686b0cf58c7b543c7286b1040587fcc155615ab0512ba50414561e0b053596b7b0d63086b2d6f7eac62a660c730fd1821cc3fc61d5304b1877cb1563772932217cac6173a6442d958c7e957962081d50809c27cd3be4f29608087afb7963d9516198b62c43d7ec8b10bf687fb43f7e1f7f052e9a54cfe8281d10fedb4d8410760abb6028762c76162f7310fbf87fb59163709f34efbc2c6ee528e00d858c28a4155e16bf6a6887fb45d3209d5384f9a77c63325697065482bdc173a1e69237f7dcc75462ab313b94b04042fda1fed0fdf9764dbca216f148008257414627cfed598dc27c2fda1fed0fdf87abd294290410f34829756b41c3318636bc4c43cfe0abf048ea94c42d5e90410eb7831c554620af1055d820ec144ef600d298c28a42c0ac9310b7b9c27da6c2ff110b74878a5d921c9318ac8825749865f1318f0e85bfd1ba2709f69b0b08c534620aaf7ff08256414aa90414a508cc0c2ade1e690b04af14570220abb18fc820ec3fe621d10405858e410561f78cd18ea8c58f222e50d518c5984b326082b06158202c14161e2b0595a7b44135dc2318514858141262ff110b74878a413aa16895018be0c42cc27f412cc9a18843fb61d31041d82aece6e1f8318b14905f45ca2433f24698e0842d761669051d8235415f616076e48a85434063162943e8859845ca248d3055d85aec13761669041d828ec2a7608d50ffd82e9c3ef60afb0b03bb7430fa359934310828ac3a621e0b39b894b8c14d60abb0b5d826ec3d6a083b051d854ec18aa1e7b0ffd82e9c3ef60afb76e8c299c2f0e320965a8637471da216612cc9820ac1856080b0505878ac16569ed15768a074415ee69390f0887c443fb6163b041d878ec15761cfb05038201cbbd581d1bfa0856443fb620096f2867b4612b29041377f6bb462aee1591055763b4682fa2e513e7582aec2d761ebb04dd820ec14761e3b0a9d879ec11f616fb0ffd8541c174e16670edd87dec15f616070533831ec148e17871904a7d44180ae4d10bba85b55a9a21577367582abba9a30a5568a08f2fbc9a317bd04daa6344704279934780aa5442aed98d18600854cc15ee0aaf4820855bc660699610462991d42b020ae30fd0821cc3b920ad5044467d462c5215330498bd80415eecb5104da8335411aa08730b34821c42a7a715175a89b3c415c67e70f5a8c238c12a66a0ee5a8c5dd4ba6e16d50f2cb0d442ade1e391a4c9365b86a30c010b14854cc146a16350b34821cc3bba1663047982ba42b2661d6eaa8c59d412ea15b50fda87c543a2a0a954e28827dbb2a30c1d39f59fbc4b189a951c820875dc7086996104628563419c672510ae668546180217bd0b428221414c6d740ef28f594415ee0c1d38f59cfac2cc2621f172887bdbaca30c4d0a8eb49442aee2dc934ef8544419227f410ff687f6c3dee083b71c8bc94639f60a072ef57494612b290410ebbaf1443dee1fed38ff8ba6378a32e817220927ab38a3709f6bc085fb43fda081d0e7fa5f850f220c3f0fdf87dfc103e0a9f0b5fb4d85af22c051060287fec100e083b0f1d82974108e163b0f139fd04f325c05185148581412622dc97f88833c42cc21e2904ea874c50c42ba110e7c75e461576083b0fed9fd058f230a5d2ec961e47e622eb910f8f82e7de7220c9ef5c8e76442a3e0bef0ff7bce47c7220a050602b3244b671e3918ffd8201c10761e3b055d858ecfe822e80cec8f4d8563220c050ffd8201c10761e3b055d858ed73227f41174089725878216aedcc8c32bd244209594820a52844b9216090b30ab78363230c01051485ef42c0aff110b74878a413aa16896e4885bd413ea0cbf042082bf43fbe09315d48833c42de249eb0e9885985a222096edd48c58a42a660abb0b5d820ec14761e7b0ffd82e9c168e1669050282eb418e21ddd3f3882b8c10e5dc91c448879fdd923e4915c48b32461576083b0fed8289cfe8238212f03792462c62274306189fd4df12315112c696e24619e216f124f5874c42cc2d1110eb76224721222e812d9c96eacfe819091c8888c7e43fe6080b04359b65bfe230a290654858242caabb115c0882d642eb22f290a7c820ac1856080b05058ca143d1609cb26716ec4663f20ae10ff98202c2d161ecb0be8a1443e6230a290bdf82afc2fde089f05efb4d85ffc216050498be44463f20ae10ff98202c2d161ecb043585f44db2e0ca90b04859550a2315dd04747e4461452aa110f34832a413aa16894888833c43a6233036888e18859a819111855d820ec3ff60a050ac2ae84439f2082b0515858ad0c42080b0f058542c131615ab053585d2c2b621eb50564874e49909ba1185ac85d645e521e5514e46a846145216290bde854cdaa82e011055d820ec3cf61ffb051382e9c2cd20a050b74832a42c1216555c0887964130a0a630b31857f410e60ce30a9e8254cf091b8118e7c830ac1456162b05058782c2a1609ab053585d2c9c6a1724f008c58a419e25b3904388d743ffc30c05055787fec12b290414a50820ec2c120abb56f0859845d0197e1e350a3b842f7e0abf0b5f85fbc113e0bdf6af082abc12b290414a50855bc2c12ade10b308c7e45d021ff3055d8202c1076082b6ca0858e494f9ade18400873e58882082b5330858ababc30c010bde824c56a82d5410b4282a0c2cc6b1e105e09d38c187217b1057d91bcce6e1b1e18b14854cc5d0248d3055d859a4107608710a8382e9da04208730ab782b8c11898ee1d0b0a4b84187e1fbf0fbf8207c153e09315d70829748f25bae18a8883244fe8258d30fed820eda0420abb05b787ec419e192e18bdeaf385dec2151f05f7ab3843fddbce18bde87c7c173e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x156f0557a63242cc27bdb18ea600a63d2e0bbd0499825cc2fc697c90b3082644b462174d15498310dcd1197c9e5e4826bbcf930ae7046bb4d24179d87c98b4a8285c106e08df79a48597bd793ddc9626482f4b97930b5f0f4ba17243e960b0b0aed8774dbb920bd2e1e4c2ef416fa0c0d062185533bb930bbd0499b17241636089b04058542c1536155b05398324c9cd617e2e2e4ebb24126585c98400828a5499209f10af8877c4136e1e010580874dc3daea2890f6482254133282c9536482f4c1266cec9040582c6d5d9316730ede73b262b560a930aeb85b647ae2163904dc8d2fb4d930933056d87b6c13b6080b0f058542c18b61f1b04ad82a2c15d61dbd0ade85f857312174d0ab69116b05931dd3056d85b6c10160a0b0ad5826ac3aca0bd704dc8f5c43cb216d90b928575b49938b490f5f7132615b61edb04058782c18b6e148cc64c2ef412661dd3056d85b6c3db6080b05058782c155615ab062d82f2c13561f1b04ad876f42b7a2a930f6e85afc157e7cfd43a4859cdcd121fbd6544aaa230e930a250bf782c542db21ef90b1c826e42aca089ec5a4c23fde693b4490405b4d26177a0933054d8316d92921dd30b6d87b6c13b60a0b0f058542c2ad61f1b04ad82bac3b7a2a930f6e825cdcd1217e30fde8310da202174ccca4c300c2a9a4efd0fa672526177ae1490f0587b6c17a692096bf8785263e36095b0ede8aa4d7311fe498400955f4d61e15c932be87d3413828300c724c2004112a0b150a8aad12410161ff30465856ac18b692492abe857241392b2490f4f8287c3d12d448d924d946c89367de6c924c57dc7daa0b777a2487b6c3c161f1b04ad876f42b7a2a935cc4b2a25cd11f449854982f4b6893f8490499751263c120980ca24c24cc189ae849054d8202df0930b1b056d876f42ce60bd2f424f01c50e120adb0b6d87b6c2bb6080b05058782c16161ff30be582aac2b560c5b05e5826ac3e36095b0fa5876f42b7ae7890627a6e23cf1316612b4285644b4621d910f6782b9cf7b59b898417aa6242ebe0b5f0b1f826bc2dfe0ab75ac4a77c43dbadd8904b38765c3f2e98f0eec4c5ef42a662a930b5b853fd2fe2f58986519d8db6b130bb5063a85adc132e15337cc485ecd55e1f9898a7fbabc373130bbd0499825cd81e2e688d4c4c79d4112a0b150a8aa8a255d12fe890fcf87b7c2e5ea88905377fa26177a093304b985f8c1086d688d744f7224177ac7097d4487ef5ad131e971549b9a2612661d3304b987d8c2fc5fa8985de82df5d5121e9765447aa263ddeaa898b129b9ab95130a2905de824cc650a09730af49a55c2fc5a2898400828a413e215f10f648255bb9130801051482ef412661595060b87f5c13de1d1f0fbb855943aca1e8904c082ae43c121fbd0b92954442b91a889849987e4c15e6173305de824cc3dba09730bf18258c10861f6305be877f5ce122dc9055d820ec144e1cff0bde857f466a24e96f384c225c2e6e2a92e384c59cc126587098b1482ef42a661dd305e987e4c1126a9090bca87e54151e0c5f056f8577c139e166f0f97876459a120b150a8a857bced2e0b1ee684c2ef5741215ef0b4982df410a60b1f04dc83394150e1687041d828ec13f6162750786a426180217bd7d048216418b20a59067387d5c129e160f06078243c3b2296094f04c7be5dc1309fb0afd820ec1476d9410b0382354d125960985de82c542a2a1d0f3b4b85c3bf41316b769046e826d67216d90f838221c10760a3b0513857ec66a226e8e904f8824105d9209fa7882ef3c41314ff0bde854cd60121f13052b8795c10ee1edf0fd785bbc3b220a930a8f82c542db20b5505d287c1c110e083b051d879ec2d7625d912e48b7243efe9f710f3f6c0262c7ed1f14ef8befc439fe1d9105afbdfc43dced0f1044b8324c177a0b7d04218b20befe30bbd73f8b5fc619260b7ccbf8f43c410fde7f185de8210c5906e8f15a787efc6162a15157ef8bcfc527e20bbd04f79da5c3a3df3f185de82f9ced2e1fe6c9f8ed3c4177a084305be85a4c183dfdf185de8575ced2e0bd6cef8c30042c521e5104a88554410ae09e70ef3876442ee20abb0b5d820ec1476150705138581c66a2324b0ada87ed42e8a0af90442747c61802162905da831d43cea9af10fc8825442aa215670b0b8215c3bce1d915a7882ef412c60843046282df43a0e1693051d971642c4e3350cd78eabc599e1eaf1a80d8976355e317bd0a9982a8c3d460baf0677876444bb21e7b04bd8e78c10760a3b05038741c7a0216f90fa2733c63b22a4f112ec7d3c61086b4f18499859cc14e623830bf1693c63cf6157b280d820ec3c7653eb0a97663c7a1e20896f478c2b5da1e21736e478c20043e820b410f026c3c67fca0800e878de9f44ce590f18f058256c2fc5a0f199a88ef5b81e308430bf1603c6138a082effb8c590c2a99bf71861e87fa3bee309dd047467dc66b325697058d87c6c10161e0b054d87b6cc32e23c2f3b8ddb24540a7afce3b8c558c2e1a1f6cfdb8c31c43c3aaf8146a066dc6139a2cf90ed66adc62c7a1553054e62dc6152a4b5161b8820bc184a493734be826bb86e3080104319157d0ae216e904c082484105ecd71860083094a66ee8011f4f898c4185258d3061085fe30ae317f504e89ad7b72e315d7052abdc0332e316610ec89fa1411adc9719dcb82d2b12e30af705b38255c2aae1e770e7b9a77d8201c1718b4ca300302e349b904997f9c7bce20c230417779c610020bbd0499b01c5c8e215350b9a878542fca1615060a82b9c11ae09775dd89e83c7bf21dbd2e548202c3c5608ab0fad8ba643cb6095b05058782c17960b2b0f6d874cc2ce6097320d48274c100a1e530e828cf443f7a0ac1066c791c61266f0710edeba1c41016165b056d9d0ec1425e871849982a6c2ce62f192ed47c1c61636089b04058542c1536155b2ed4701c616660932c038c3004185220050fdd829ec2c1a083b0a9d87f6c2c8e15410ac682f332f63c7b112cc79ec63d8a09c5046771ec61196080b0b2dbd5037763) (ReplayFast.packedGroup 6 0x163f04cb8313c2dfef9598a7f826bc39fe7e0eccacc28a42c520bbd0499bb16544b20bf70efb873dc3fee1d770abb879dc2dee09570aab825dc16ce0c9534be92dacad2e25e30e9887ec42cd21e69452c8202c16361dbd0ade825cc187a17e37a4c832a314b30bbd0b758206c1536082d63b882df344b308010514824cd7d3216e1574cad165dfd1ec59841b823dd3532efe90b70ad166aafa080b0e859905c12d61f6b05858566d8791b8598b30b2164139e09915f4c823db90b317bd0a99a76643b9e162f049785b9c145e0cd7060785f3dcf620ccf0498b7664152a1e5d349c82664476a1fdb061d858ec10760a3b0f1d85dec140e15870fc38751c164e16a70e83855ec2a8e1fa70b168c82410e615532c84830cc16063212eeccefa6412ed9d9984c8a9a657d320bf70efb873dc2aee1e770aab82d9c192a697d3d9c9305c3fb6163b0e9d820ec3c760b3b04fd8281c2b0e1d470fe38329c2d4e15470fd38549d0d31be998400828a412669a99574cc27c42be2a2893734924841696156304b9a43c34d3308774d4c87fdb0d33da990b7b824c59531da99855ba6a66177ab2497a4c9f79b953317bd0a9982cf417ee1d77494ccc8242c5a08731f4f8554c2c6a6feb041985dd42f2608d5053185a0c73d1f4998ab19092369339f190b30a126411aef1e904a4bfc6309330991604cba2642aae0b676a747a26610020a297f8c857c42e52a2893a38828f42a96080b048d70266106e08f77f8cec925dfd25feb362867c662a66d3190b17824bc145e09cf0be7b9ec4199e1fcf0f0e824c418e208f1055d820ec174e16671904821cc2c6a0ae30b1e94303a6330c014774a54642c821e410bdb829dc3e6e16d704eb832dc192a1e1d0498831c4df5e47a9047865467d2320a8f062f82b7c2bbe095f0f97859bdaad21d5ef48cc30042f7aee19750c8216414b2094f0b0782e3c121e1f8f73f4824c418e20c75297182213dc330c010bde87bd413ea1d3f0fef832bc12de0c3f51748787412620c710f4c823c440127c3cf50cc32542c52e819054c87a65883216690f3d820ec1576dc1905bf87abc3efe4c16ee0cf30643cfe1faf643485bbb9833b4190b3f9a5f42d5db4198f0ebdfa412624c172da9823c3883309ff0bff876bc3afe0a7f4ab4823bbd033901904ff85ffc3b5e1d7f053fa39a411dd901984bfb7fa43cfe167f0eb785abcd2fab4e8eff4cb9442dfe8fe8f7f4c7fcc1196557d592463fa76fd2f7e985d7bd3a36fd317bd0a99bd62496d5e7e98600baba42f79c7e98400828a4177a1edd164185e8c3b7a0b1b0b8d87c6c10160a0b0f0587fcc155615ab054d87a2c179609ab0ef585d6c17b60ceb05be8d6dc16e60c430ab18210c1486174d0aa68c0642fea09930ee8824a4684e09810b12874842ec9f1e98ee785b9c19ae0c0f0be7825ddcf620ccf0fe79a4e412620999063887874ada61fdac774c30042c520c4105208794412a21d51042b8795c192e09e70b4b832558ad1eae9842c8316414b2094f0b0782e3c121e1f8f0638a610345d315330e9f85cfc197e1fdf04b7830fde4d2b1010571901241575f4e9eb34854bb69d30c717874753a613221ef70b7b82fdc3bee1cf70ffb875dc2aee1e773d9c832543fb64c173bb17c3a62c524b6b35b585dc42cd20c31051abbda413f65ba9041d82b8cd81def6986008ffbc7d3e092305918549ca82e0b3b0adc94a634ed30c0104db82edc10ee1ed7056b9386c86224b6b1f4f8248c16460a270a93820ec1676173b0bbd827ec198e1d3b2c0d8ab54a82ded698ecb87e5c14ae7e0f0f737d5a61322082edab4c26442aadd569864aa55a63c3a093106389023b8ad31e1d3757615a61946f668fcb4c200413020c0d044685533d2d31f9104b387d9c142e15170ecb87e5c14ae15e70f7382b9c112e0a97064a831c5acd24c1739b88ee44f6718e69a5b5ac403ecd35a0f05d76d9a61332dc68eb34d50ecf9fa7ceb219b699a63b921e5d299b619a63e3225990aab82b2c152a1e0b0f4d9062c630a600ef934c30042f7a1ef504fa87f7c195e096f061f87715f6e1bc69b84fae1a3b8d31e5d5980671a612661d33055b824cda8d20b190f4b90823a8d3e469229b8d663c8d31e97384f9382570d232790ede6e1a6f41e4faf0e7b879dc2aae51aee434c31c43c3a093104786c1a610020a294854a16a410a216510b00b6ea43ba60adb0b6d87b6c13b6080b05058782c2a160a9b0ab58256c15d60a13060985e8c2b46c3c8edd4e36a42cb61e5b04ad8202c14161e0b054d855ac3bd60ceb0f6d82f4c177a09330539859cc192608ad05be83035fee18da985de824cc14260c130421829cc2b462ca905e9616a725521dd305e9b01c5c8e20a29049982c642e3208b57954822a543520a730509686a61266165b0f2d8256c2ab6080b05058782c2a16091b054d855ac19d6089b0e9982ef41266167305398324c2d7a0b7d0b21828f42e9a154d379095bf3e5530b5f1de19855c142592a98514824cc15b616db0f6d8276c10160a0b0f058542c11960b6b054d855ac3e36095b05758284c1826e4716c548757416ba16bcec54c2d7c10020bbd0bd189664630a1e0161e487ef5329190a9856285b143d8a09c50ae285ad43a6a1f35065aa51250f92dd29469487bc412ce0c370adb82cdc19aeb44975e48202c3ba61ff3046587b6c2bb61e0b058587c6c3e961dbd0ade9ebac55268e490f6e8555c1322600eee94c7e442ace161705cbbcd243e2d8d29cb14a24a42b2e1eb70f27854fc2b5e0c2f1748826fd97920b1b04c88202c2bee1ff37894624a616bebe28f894c5c6c3e360a0b0f05855ac16960ceb0f6dbf92417a5be29cf1487a5dd7919e2985ab878dc11ae0ad765e482645bb925d395144658a6180217bd0ee982b6c3db609db0aed8202c3c16150b058587fcc11960c5b0f8d8256c15d61f4b1748876f42b7a163f74148216418b20a590fb382d5c191e094f0ac78583c121e2a930f6e9ebac3f1e0b8f0f3b831c413329840f414c2d7dcf9280290b8b856fc3a6e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32e9051372216155615ab051287593610b080104c087fcc10161f0b0aa59d703010b0c010bde85834141a3b70cf82c2e7460e9ef05aa1d9f3acf9fa970505fc85834141a2448cb82c30042f7a543b3e759f3f42ff2ab050ae6826342b1a3bd4d582c291cc33a1e3b0f4c87aed2001d305852e8c1d3260b1f23417ca1fe43c5ab60505ceae814dd0ab505055b827dc80ce517b3ca0825fb6a0b08630ed1a381411a6203b0ac1826bd7bf223b50fe2b84143b9a0b8d1fb8989ac2ff2320905fd8e4d56501e105cf0285fe4e83e1ed904ec8289c93fe1d0ccf02c5ef413f60bfb7b028d2eb1c0b0ab77a7c7d8162d067056db02ee014156eda05430279816177a0bfd0ffe82cb30c0b4f2904fbae8161722b3f8ed02cd6641636171b044d9573c10160a0b0a8585bac15361e8b0ef582f6c2ab6cc055e02c7b742f462bb70616831b4d42dcc0585de87b742f46731505be87ff42ffa3f8306569265c3aaa1dd0dc02c2add7761d8058400828a46332e7f9174c9db242cb61e5b0ead8202c14160b0b0f1582a6c1656084b6bfc87d443e8209710558832c4100a7e69065475fe6440a3f851b5179fe712e246ff0f34b05c30ff3a5f905c8aefe612bab3f8edfcc7eec14f6083b0a9d87f6c144e0bfb163f6cfe6b6d61575667c64fe6184a151d2ec98eb047276fdf992ecaf4037bf317bd0a998211c2c8eb6f9041d854ec3aea0a2705d38569cce321e32d2fcd819c14baa2f8c2fcc211c3c8e083b059d87f6cd83de9f9858d85c6c1136fef904058282c2a1608cb062d87a2c3f16760f0fb17fbe614520b1b044d8202c2a1608cb0fc5832a419622a32db7cc5ef4108e16470f23820ec2a760b3b05dd85b1c3b8e0a2705d38569c2ff60b1d1904878cc2ff20bf92cac9ae6345f323b52e8f821fb05f31d190f8c87645d9f209f6ce7cc5e8c9641ecf9bb9496dad99f31d7525a8bfa03e9f3709f04fb6d3e63cba391eea7cd2d45c50194f98514adde43a320b190b8c87c64113208b553bcbdde568f20801051487e4410a20a5104b387d9c142e1d971af78759cc5720c2565ac874143cba086352408225beef3977905146dde63b7afb790ade65de62a2e1e37065469de614520ae7046b832a3f6f31edd0f4b85774145216290a99bd1e42e520c3d304b9185c13ca672978bc829a42f2a1f950f0b828dc151e0c5f056f8577c139e095f047b8757cd4f209990f0e83094ac3215ef0af282c7c149257031bd082a1c10762020f8bcc30042c52163f7f3c859043f5217b7053ba49e3fcf316ff060085ef5ccf2085906738253c181e1e770fc782e3cd4f2a040f33cc54cde4f217b3042b85edc2cfe162f05bf82fdcd4f209990612b71a3e4f314ff04cba09e524f30cd75ab497da48c522afac13cc27dc105e6a79242c821fc12fe0c255980731e690b24b5166b87d1e61452b479855b832a3a8f390b9065a82ad42a6a17350f4b82adc126689b90599b4ee416be093371dc8c664540a32793d7e876f42b7a4eff2d78828a4177a165b0f2d8256c10160a0b0f058262c3c5608ab054d87b741656156b067582df4adfaf9690aa68250d91e20c4304028791417d2b600e9dce0ee49346e3b9de34914dd51721dbcc1dcca81464f21dbd299482004177a09330b2d8796c12b6080b05058782c15361edd0595855ac19d60b7d7cb487d342b8216c104b982c1313730a2905de824cc3f7ac6b92a818ba443b7ae8b905d1a02e414261d950f2d8256cad920a0b0f0587b743d160b2b0675b52e43e99c6b9e25c82e8c1426165b0f2d8256c2ab6080b05058782c2a161ff3046582dac3d160b2b06758226cf5fa2e910ede82d7c14520bbd277f87b749dfa154d6a5cc240c3fea0b050bb482f438973c8b90aad8542c11362e910edeba2e616bea8b98f6eaf1a391732b83585c622e63bca1fe54ad86c2e611fe0b5f5e34642e61266b069059982d7d9e7180b985de82e8c142633d104ad8240c3c165bd4e79cc2ef538d20ac50b6287b14138a15c50b5a874d43e6acad90fde877f42ebe082f7c9c82a55a672ad38f99cc5ef50ad21532e99cc30042f7a0859062c8296419ce1f5704a78583c121e09914f046b4e61802162904c882665cab21e4105f885fc43f5217b7053ba99a3f273d139789cb24e527b21cf70aaba84e3927309670a8ba84e3e2731ef10f1ba84e3a2731f6705aba4f643ceda139c71c827dc10020a290f4bb38e413e215f10f6e924839c73251d77f4638e6192a16295beca50e417ee1ff70ebb855dc16ce16f7260b9a5f41262e7d93d9c82245a9d21fdb0b1d831b410761e3b4fac8561c3f0e1d470aa385fcc19aa16630bba858b4146a150d0b348777410d99439d21c87a5d27b1a4398400828a4177a15f10ab382edc10ee0b01056ba8a24982e154b05a585d2dcfb2080b0f058542c2cc20b6b04ad82bac3e9a174d3a388300c2d1a156d0bf16df663b2e09b749ec877dbcfb3162955ec82fdc3fee1d770abb85bdcd2fa4b6b48ec6af67e7b20a57043ba4f63e7b39ed949ec82edd1bb193d9f7f4b576410160b1b0b2d876f412661d337344ba26414b65b112abe6376615ae697d25b5bc763abb30a292b4bbbfa4101615a30fb582c6c2fc61dbd0ade855b42bba0c3d11009ac3be3b316290f6b85cdd23b325e370ecf07643f624d08e0ecc30042c520bb10fd8aeb642cd19ed98600858a43f2e15e70f738225c1262697d25b585dc417621fb10b348235575b3ead90f6c8ebc5ded1ead9a207a4364d125cad98600858a412661d330639b1fa516b21f9104b387d9c142e15170ecb87e5c14ae15e70f7382b9dd2d20897064a9305cd2fa09310636a7d64f6724b6b0bb882ec43f6215410b3487b6411aa440f0442a43663a8a15450f7c877ecb7521e3b05f982e1cb2119f598bde854cc167a1fdb0b1d874ec10761e3b059d827ec140e15870ea387f1c194e16a70aa387e9c2a4e9298e5acc2645dad18b59da4c831b570b2995904a482a542ebe082f04cc830042c52e5590b208790417e217f10fd485edc14ee1dc9339494cdbcab3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd8e58435829ac10161e0b054d8f0655989f0e5d7b2b839361cb17cd05e682835f109e0e5c072a2094ee9e1eaec072f7d942d5e08252f0377d96135e9f658412905f5ec01af65d3b2825fc2edef7658be29781b6ecb1fa33e34874142ab20bd0d3b2eae95ccca9e650f8c82854147e85650514821fc156eda41060fa0d9412aabeb10654829742dd2b7a4c1b2c2ef43d6a29c90435831ac14d6166b0a9c8202c14161e0b0a8582a6c16560a2b0aadb6b130acb09350eea82f543f460a29055b825fd0f020ca90f34b7994eed6acc50eb18782d90ca172b0535875650509de6585ce9ef333ccbce650b7bab99612bab664e732f89943dee77295b32c26651501d6658eba82dd45ca1e66585f182f0c1046d8657532822dc2e6edd2504ab7a99610fe926512cc82b2c3c161e9b051f8f06324cba2657132f749413eda26585de820fc3dee0b7d04ae9156413320a9b04cd96bfc103e080b0a85830a43fca0a5504aca41043d5616ab06048ce0bb0cb1f19050a82adc147ec86585de82df415361e9b04cd8566c10161e0b0a8582c2c2a961eab043582d6c3bb60acb0b558742c2aaad7a4dbd2d764d1301d7a58f5a87b543baa0a2918fc858941952770505b996b05ee020992d5d2c2004177a1d9905cc85e642e021d8f0bc7aea95ba4a1677050a929f4faf60be30af1b96941016098b045583114148a1dd504d8796962d161d2b04828255495d5f9a5840082ef41386382105138589c3c4e1527041d828ec3c760b3b055d87eec3cce157b0fd3874ec6412eaa50ecc82e642f3225d954e28283d754a1f79253e877942cee0b0f04ae91bf3754b0c2b050582cacf8d1eaa58514824cd864ad3254c5287a54132a1d950feb874a43cbe155f0fbb905f5538a1f19050a85f142e5e3fb714e4829bc10d60a6b0a9c8202c3c1633090ff9828ac2ab22a06cc52c2adde14a1ef70b7b9dca54649f0a58f8c828552149d0a5d8d887f8b214b25d954e2afc94173a097f5192821fb7e4bacc50f0582b2c14d61f1b04ad826bdb64aeb250aaa87ad42daa0a290eea832a42bbad4c57d5876c962d3eb3257592e2c943f7e76ff0eb762c977a0217c50bb76cc962aaaa780e992c5f7c107e0a5d5192c7a353701c32584ae9e80b064be6c50f5e88fa47831dd25860082574133282c57e629764cb5fe80710f188211c10521d090fb8820ec3b42251edc92c79e4192a1f230a7fa4494184a3673052e88ed56df293f8c892c3095c44a17ed7b1282bfc11fe1e9705af828fc109e9304d712c759c2bee1f777ce27d8963d8a15c5052e826bc96d685f911dab84143b9a1d8d05c68a80c7ee2286b0bfc822743e3a0c9d04fd820ec5169e22585afa3715df8a0aff441282975284a178f0ec7bd095704abfc56ce27d0962d8a1ec55278ac093284b0a5d7412aff15b38ad82543fcae09610c66404ec12c20fc152e9304f412c5b143d8aa4f14812620963fda081d0fdf6c0963c1ec025050764096135e176f25b5a0093804b78694012cffbc77a2a9c4dfe2d406c96d623b554e27bf16145209330eae82d742eba0a4f0aff855fc18fe1fed052eb6f143e3226790afb76f16137a0b1b0b8d8226c10160a0b0a858206c3bd6155b7ae2856bd0bf217cd05e6877d4161a0b2d05b68768c2ac67d6ac6e2eefe54b89f5c58f628218c6d82731573029f5ab4b8b0a5d0f46adbe41799f9c58a7b859ddd509d9c5845787b9c141eea84d4e2c97654401c9c5860085ef46a4236610aa087f6c107609fb0423963fc6c820bf905e685b0ddb61eec586008589c2a4e0a3b059d82f1c3a7678a10b4e79b163e32acc510f487af30d8b0899050e93dc41379dac5e6d882df3358b0a9b0f4d8566c10161e0b05858762c15961d0b372478b16ed56701f197c70b16ee1a0b7cc162d6f7df98b0bcd1d60be213b98b1d5905d185413d98b1715228c6b3162c16466ae662c54e43ac63ae943586d31618e29960ea62c7f743d7994c5b118821c42f62286935eb984c3f18b0abb0fdd8ba042cea0828f462c20951a81a8c5c820a7ac3918b16d905aa876944fae17f8e862f03146b321f1b3f7d8e5e3818b080105148d6641636171b0f8d8202c14161e0b0ff98232c2b9609cb05a5a6d142d1215490e90832a5610a1ed16fb866d1610020a290f6485d042c1209810654854857ee19345e6a287afc183ac14556a28fa7c2a4e0b3b0e9d8af5c13edad45da7c827db9a8bd145044c82875728a1ebeeaa2c96fc90b2157b15788fa7b8a8b4b511f4f88ed5c501b945e0a2b8114156ee945d8a2b9dc413ee894584d787f14bc1db14584a6911e3a28b814550a2b8516183a1ebed0a2c7afd828b1f9d702260516184aee4504fb82664fc1e09aef722c200414528f850f168207410c66405682294cddc88ae0457a228270caa42164d055b82a6c3d36159b04058782c161615eb056587bac3a160c2d059687cb413ba09d10654826042dd20921663c827dbe88b2a0504fb82664156e8b70f222c2bdc3a6e09991998830a41052e8454bd8b9fe3d08b0c0104e182fe42ff21fa106108ced3a08b0b9d3b94b8117a8f209c32a9082a6c3d36080b0f05874ac10d60b1b0565a53e31f0ba9850ff6a4e14138631991502985fdd70a3e9f0f13878ec2af625d979c27ae163a6eb0f112cc9025db009f385ea3c82e74926e09f6c9c2ee615bb0a16f704cc87974476a720d6a7c77617db0ac5856a3c7b616aa420a9b0f4d8202c3c161d2b043582c6c159694f962c2c2e7413ee099952406e61615ee0abf04cc9dca54901a985cf42bfa15830a0c1d6a3c82e7413ee3e9f04cc92d43830b0abf2f8b85afbfd0bba85060ebea15a8f19e8584e1aea14183a5521054d87a6c10161e0b0e95821ac16360acb4a7cbea16173a8278dd42c2bdc157eb6690b5f7aa16189a93050bf687fb4103a9c8519a89c9ac3c4e1e3b0abdaf213050b1eb50bc282413790b0c2512ecb6ec3390b0c250ec8821fd890a097ec642c27ec3bf6083b0f1d87f6c3cf61ebb7efc712161802ef050bde7e2162f7a098d0ac6857f5010a) (ReplayFast.packedGroup 6 0x15df0600858a42f7a15330f7182a55b16a0b95042a82b7c3d66165f04e787cbc2cde095d0f918266487ee3fef1b299285db7f20c2904fd857ec1762083b051d8e26c3fb61f270bbe855043cc62f98ec5aea2d43b7ee8b58adfb6cd3516b14ff585ab6cd43e46162ed85ac2a55ee6a163f0600858a51e6a0bf10bf885edc19ae0b3704cc82574a66e1dc8c79ac73fdb669f7358bde854cc3dfa0b13053b824bc2f7e095d1a257ecd6189a0a236a3c76cd7926a0a3f759afccd4189ad4790511820bbe66b80f17f38b4cd73a6a1ebf719ae935413ca16750f3a87c54152a1d156fea674d62cc2082f3b558f065be2a09c3054d87a6ca9d2080b0f05821ac16360acb0ede9dca4adae5a8504f29185b926b1e797f1aac4d3e26b0c4d70226c4d6192a81350f91af0d4777e0a5d11da604d6147e9344ff1ac2b142d8a1ec5065a83255386abc35691aa18d521721dc304e18778cc12e31835d1a618d6155ee2350ab76e8d7346a09997cac668d62aee1d770b7b92dac73c64c176e1a8978ba46b08af0f37b88d6d2fa4c17611ad2dad046bb4e96e1aac0d3786b0c4d5c92770d7c3b21628ce1ac5985286a5a7904a49f79c3b221de347c08777b286bb8350626a42e4c13609c333949a9e3706b1ebf3935b4c13306bd545741ad383c3cba4b5162a28fa7cb0d5b0358f7182cf415e2177112f1830c43a3a31eb77b46ff57724a098eefeaf8f542bee097705bb8cbbc2eee1f7704ab853dc3ace09c565eab1f563ce2d55104e18f0641536acd50405a1e542aedcbd58bf687fb4103a1ef70b7b9dca509a9e3d58514824cdebaa85d50eae82d742b2e1eb70f1f857fc185e09c541927d756182e1fd70bcf85b7c3d9e09c56c728fedb0bab0aff0f4bbbb542d8a09c50ae2874d43e6ae7b106678573c11ae0acf0b6782975a5aa70b70be7b43143f9e091d28c97bb561002b2d50b408235c2baea28905eb829742a961d4b04058282c3c560a9b0595a7b4478320ad7385b85cdc103ac970d96ae0b54105dd2d58bf687fb4103a1fcf426a85f3b05ab0a3f6f8a85fb43fda081d052ea535359ab0a9b0f4d8202c3c161d2b0495a7b4329ab097f426a821fb49ab08ff6c6a820bb09abab053e75905f4f325d8d584e282bfdd1abcde5444a8213df6aa1f19486ab74543eed90d5a794b03553a2a1d66e06af3d542c6e08af0a7bbb4544b3243f71fcb85f7b9eabd7554daa89664d0ae97b0ebaaf1d54cdae0ad721fb85cdb8eab1577385b85bdbf6abd59545ca82addd6a99b55ce8a8255bd6ab1e97051f828a5b2aa09496f8a9725ceb2e709f05ce8202c3c1609c30411825ac2bd60b1b056587bac80ce0ca97caa8b4dd22020c2d2c4b85e8d780a2274fcaac26bce16e087eecaae3e54ee52a15548aaa74542aee1ef70b7bae95502a99155f162a6b147831a15596999887de36181558bde854cc2c3a1e8d58728211c2c8e083b0a9d85b1c3b8e0a2705d38569c163a32092141aadc4a525ba558a998270c3a461e231c1093aadc58a0a270b138789c124e32f90b7b820ec14761e3b0a9d87fcc3a16621f04238319c118e0bc70fd38571c10160b0b0f7b82c74a09232090b2d8566c2c3a1e8d0b06a021418260a133e9baadc412c609a30ebb821cc3b8a1671066a8df64155a1ead04798764c8fa18f95d5ca855dde162082504e18f0641536080b43cac2c6cee5269530b7b8b4dcbc0e1ef6d5cac2575da2af0b0c5cac305c3fae179f0b978fedc10d6166b04058542c15365c970aad8f0643eee165d261990fdc2abe27510f2f75656142a1de50ff2bcf95cfcaebe54cca87ddd912a09eecccae06541386382105138789c2a4e083b0f1d82cec3f76157b0e9da4f93032bca95774aab9942aee77297d4a7ba579d2ae2c52e5773a5678320b79169982a6c2d3654e904058282cead6151b40b87ea5712e23c1904129a54c1536251d0b7b72a56173ac68105bb855ddc92ac2951e0c8fbe5d929c295a755b8b1465f216f7310f9739c3dedec959e0c82a6c2b36080b05858762c3a166e49309c7925712e23c1904129a54cbc0e0a9b0b7b825fc10160b1b19037225612bac214c44ac213d7fca831504a487c653e2a0c170feb85e7c7f6e29192e4b77c57ff02709ecf8ac2adc3d2e0a29051f8b0e5002a81152e4b9d65ce13e080b0f058270c7832168b0435824ac2b3640670585832a43a16d1150aaa87ad522021dd50402add93062b0b5f568a853ddba2b095d4e8ad84258d01ed1584e1b1a035a2b8015580aa0455ca2a09573634b0855a429e515d48a9dca5722a1d67610a82f9b722b25996df28a815642a3bf8d48ac295412b291153b94af85413edd115997c8e2e3222b080105148214414a21e04c08ac74ad202a0b2adf0ae3055142a09c31e0c82a6c3d36099b04058782c2a161d2b049585aad3da216257b809a344181208931677830a416ea5a98c50aca8149926b215997cb9fe3a42b08010514827c43be2b970e10ad1564eb06382105138789c10761e3b0fdd855ec92718c158400828a43a3208b512cc827c43be2f7010aeb99664eb06382105138789c10761e3b0fdd855ed3bc9b0158f55826ad202b080b050582a6c3cb62038c00ac2b2c90ae3198dff2c2ad4142a1de50ff2bcf95d7cae7e57df28747c3eee460f04f779f96b8d21d670ff396e0c17cdfbe58f38bc2c5b7cb09c35732827dbd7cb09570aeb82f5cd8d25b82f9f2c53dc3bde460f0b8f64f963ce225d95b72a7795e16214f70ef782575d9899de584ab8575cd8d2ecc4e6f2c2004145217ed0ff682074143af8e504408320410a20c5105288225c152e8ae504e18e084144e1e270a93905f410761e3b059d855d4104a17c50fdd855ec3a761ee70af3b9b94142a1fe55b72d71a43aceecc505f379b9705ca1f19045a971a43aceecc5237e82f9c3fce09590f1c8e0a315cbdd254fb28759c3dce1f19050aa0b95eeca15e6c172e73941536080b0e95b340339cb3c195a72824d43f461d051ee8b429369cb0bbd666282df5b98a0b2b0505831acb5bdf8e5fcd282d7de1c9))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x165b0acdb3734186e0c77059b8555cee52f48d50aa82a54c3922afb32e487cdb9b9b0aff0b14854cc78320c1305098258c1346aecd0fae8237419ba0add0faf856fc3bee77297a46a855414fe1d7f0b0e87a343dda9b710fa3858341076eec504238e08576e9aecddb668297c7f6e09e5526a6db362a6677297a46a85545d321ebf526a82a542aee1ef70b7bae9543d1a71390423820ec2d8e1dc705d382c7556e20c73043960b37c19a15e10b149ebf43fe61d0b040582c2c2cb6159b546687ea418ee0cd72a90bb1d4192a7d37174c82e7473aae8cda99b8abeb519b0aff2a90bb1d429fe082f05af83255d289e0cddfa6831dc117e0bbf5e1a878bb7e9b163f0b5b82d7c105e0c9567a6ee4942b7e9c4cfba6c7e75d8e9b74d85af82addf29a0a3f79a683254152adb4d6ea6825dbb69b0a292c0f832a41596082f45a6c782ceb2df34d84cb85bfc2ebe0c4f0b1f853fdba9a16b70e7faf537389a082eeea6c28a4a3b6a155054d85a6c3d36080b05058782c3b160b1b0a8d82b2c8b721d70fca6c28a43c520a3f04cb85bfc189e163f0bafbf934173a756b040582a6ca3b6f135052eb79d3fc9bee4d04f2a7933bc9bea8566466793611a6aa4cf726c234c2d6e14ff0e7fa99352c9a1e7949a2659363d7e71eb041769936189ada4d0f3c93aad349ad8d4ed26faa14105d9a4d84e196a13d49b5a85526a6a936147e1cff062785adc2c7e09970b7f853fc2ebedb357626a9e34105e0c954e26faa152689ec4dba48aaa343d6afb8d0fce82004145209333a48aaa354b1a1eb50ec582e2c2f161f8b04258795410160a0b0f058542c16161d3348c685f2c3c5608ab054d8316c3eb60a4b05a58226c3ab609bd0af4830f52d1a0ac90500854234f1b093328ed875cc8ad5fb8d8499874cc2ae615557ec685e2c3f16084b0f058542c16161e1b044d8756c3b7ad98d05097f636145215713548a663417d2447904dea1b141136150b0aad9cc55d3f20812d2c6c28a42ae26a9105f4aca352319d98da23c83173331b0a290499855c417d209bd044d8542c2ab66ed0c8c6c28a43dd20be904de85c6c3e36089b05058782c2a160a4b05a587e2c15921d713d82854232d1b093328ed855cce62e7315040987fe418a61f63644292543551b0a290ef485fa45a3e5284d946c28a4e92209bd0f5a85c6c11360a5505058542c3d161f8b38db9a07c3ae1cc8d85e78325565e9f48d8f3ca4553691b1d19058c85c643e320899045a82ad4147e988cdc46c3095d069d88dd2068777b311b16290a99b10343cf2fb0d728685e5410aa083712cc8232c1596801504058782c3e5e165b0f4d82094783231854bd88b80cfa6e1d5f04af8258c2cde0c7128c57ec362c5215330fae82b74136e2599046582b2d002a080b0f05876bc2cb61e9b04128f064630a97b105099f4dc3afe0a7f04d1823bc3c3a09310fd698024b671e50dc0868795c10ee0a770ffb8966411960acb04058782c1056165b0b0587a6c783297b105099d15c9fe2e40cc086c30042c520ab712cc8232c1596801504058782c1056165b0b0587a6c783231854bd88b80c14267d3704b18268ce8ae166127f8873fde81a1e5104a8855443e2e1de70b4b8279c3b8a25c9055d85aec10760a3b0a838581c48a9f40dc334b903415ee4f2963aa79036ee5266d6d206c5645b1a9c40de80687bc42ace083704db82edc10ee08d704ab822541322ea8540a2740362c522599046582b2c10161e0b0b2d87a6dc7ea1e17051b82b7c2bbe1ea904e7823dc112a0c2504c8aafd4138655210b2f9d7a412ba9cf96dba8757b57eb97b118c28c66412be1d5f0f9792dadd189e3f5eafa85e5c3b6e09ff0bff877dc145e0c2504c882255786a15bf2a908c665f2b1d5f5c67abf3d485d20c010b148234c152ae1f54f7a82fc42fe217b7066b82cdc3b921f2306128257497f9e1f58f2b824bc2f7e1f2304ae923a539f2649ecf7ac30042c52c6f50f288254410ae1d810b5487c5c2dce095d4fba71bd725ea1e2d4bd8a73e41386b2f504aebcbd42c5e489f05bf7cbd7224aa4d4d97ac76fd268a0bcec97ac73fd85ea095d682270bd6cdaebc35407a7f3d616ce15570ffb82fdc12ee0af7064aab89319eb0c4d789a95484173a97b106098284cfa6e318518cc8258c134609f7054aa83d5e1ea16e7336b7c3d6184a09914774bcce4e66ecd44d07ac335c13228668c07ae4d14cdadff7585119c07ce7d5df758fe28e08b3eeb0c2504cc85dc4a66e0abb0b5d87aec51020c29041d828ec3c761dbb04d39d54b76eb161d587276dd6123ac9c4cdbac2cdc17bedc74d5bac30042f7a0ac50b6287b14138a15c552ba8216418b20a59067387d5c151e094f04878303c2c1eee0972ba88b6c1322e6750f3b795d6192a1ef8d2bae11d54cea163f04cb85d7d42e9d975860087c8c6ca64a171ff782ec413f6083b0fed855043db22f08d0baf01d558eae6756f3a832553ce9de75859bb71d33ceb17bd0a9987c8dacea0b13053b829746895d6758b5b873fd7249e675b04bbb1d34ceb16615a3aa29d524ea16e705b387644fbce1f170ef1bb1d314eb1dcf0e7b8a1d4c136ec74c93af01d5c4ebac753ef38778dd8ea3dd50ec8b71d63b7e17bf745a7b1d6189ad478d63ac7fdc2aae0bf70efbb24d368eb09cf047b87644fbce165f0ef1b51e308eb094974da83135a8f21dc304e18778c152a31834ada858fd00eaa07504c88273b40eb0991603ac24bd876980758600858a42a668bb551da82e5410aa0a37056f856a4139e1f2f0b378d94c12be2cb31cf19eea44e860bb104fd8b7ac10761ed9128f62ed62f7a15330589829dc125e1e5d1a2568ed77b6ac3b58b178335c145eeb34dedac30042c5209997cac82fc42fe21fa90bdb8797497fa1dc8cadac3004148208570f2b85b9c3bce09e704c88c92ce7ede9b5860090ba5c36a0a410f2b87c5c2dce09994ef8786d6152ae6b5475abbad5b16a092f0bdf87c8dee69eeb58e9f8773d2d6a0bdec75ac58a43f520cd7059ba5ad63e46b0b4f35ac28dc18be) (ReplayFast.packedGroup 6 0xa9504e6a09762c8eab050a9d875d42b4e0c32f62ec73fd88ba7f410fed874ec10760b3b04238549c70421ecce22ec73fdd1aa1675426a6e176104a7370ec2ec53fc2dfe885d3fa0a3e75ec39885d8e7f87f6c2c761d3b041d878ec167616a70abd8549c4bb238216aa88b1d3df3b1e3d0438859248f458f9d8f3ab5543ef3b080105de824e42a72c2c4f3cec30042f7a0ac50b6287b14138a0cb576ce8216418b20a59067387d5c129e0c0f04878583ddc129d9d0ac783075595a0895699c676763b22e574f6cec30042c52e19d0f2087bc4175209670bab830dc126e0a77066bba6743b220c95052eb9873d33b0b37060eab2b556ea0949044a82644173accecf0cec2d7c109e0a3f04cbaea742a2e1d97052b82b9c2bce1ee75b4e83255ad39b69d8e7fa6ab3ad3b1cff0b8b83075915a697d260b826458469ba9dcd4e859857a599a9d8469905b42f7a15334a4e87bf416260bb3043b824bc3f5eac9d0bdf8307556ead8ed05ceacbb46895ac9dedd687c8c173aab750ff682074f15d949d8b1f873fd513a09b70517bbbb5786ac6ed05ce8307556e9a89d8e7fb02757e3a08d70e9b82b5c982ea769060eb22b3813b1cff0626af0d549a9bf1d8417873fdddda863505ce83075cdd98f1d8b1f85d7d4e3a1f170bdf856fd65e9a71d860eb9bb4173a09970b7fabbb4105d9b1d84e2b0c74173ab31d0b2f83075f669b31df0a2b4c77d15a1f170b8b874dd36e9c31d8f4b858fc156e175f0a7fad4743d7e0c1d38f5ba2b4129af440da8ec73fdbc3a1ebf060e9c7add15a094d27f8bfdd5595a1ff30e858266410160b0b04cb8596c2b367d375f0e875bc2d5e1e7f0ee2bd4037c3b5b9d5980778763d7e0c1d38f5ba2b4129af10127f87d876189a16b70e7f853fd49a9e61d8600858a43cf2eeed0f7882fc43fe217a90fd48259c2eae0c370adb82e043f0208d3410eb63b4184accecc10ec5ef439fe17ed0ff682074183a0cb70f9b82cdcff7a0c2559f6bc074108e16470f23820ec2a760b3b051382e9c2b4e17fb19049c7f48505f01d8bde854cc39fe0bcd1d60826342bfa0a270b138789c10760a3b0f1d873ec13f616a70f7d8741c100e1fa705fc85fe4180a3209051c878cc2c661d930439857cc3aa609f316cc859e367db17bd0a99873fc1262c8c537d7ba7b4179a3ac104c68db8c2bfae8c505138789c16ea0c75041d878ec140e0ca70b538201c3c660a050bc985dcc2d09e9ed8bde873fc108e16470f23820ec2a760b3b051382e9c2b4e17fb190482fe5beea253b0b197bbb62ebeaeed8e7faf0d58dda0c1d71568309429fea6ecf376eadd5c089a6ed8e7fa60d38ddb1cff0adfaff542e2e09bf052f8777c184a93450b6287b150c69b2ed8bde854cdd9da1d13058982ecc3cae0a770ffb824bc8906e558f676f33b4132ed4ece676c58a439fe1fa974668335ba9db082f0e7faf0d509da4235431a613b639fee2ad0a7fa2513b1db09495336879e4138a0a150baf828a5c55a0a3f6f8a9d65cb92e709f1e0c82e743c16080b04e18566c15960a6b0f7582fac3e360c4b0aa59019c16160ca90e8585ba463f2b74d77368313c2c7eed6d0b7f853fc3d7e09970b5b873fdd49a1f150e8a873fdf2aa169f32cb8307bdadb16ff0b5bad5b43e2e15bf35426d5b62a220c910a7f8265c39feea4d3fa09634c3cea1fb53fcb87f6c1876163b049d8a1a410760a3b0f1d854ec2b76177b0bdd82f1c3f4e15c7058e9a14bdcdb0a29488087ad4b12e09bd0af482b243caabc050a84699b7c4da0a3f0baf820bc192a926d0ae2add342cc20c4f0b1f85bfc39fe099763e6649b74f9aa26cf136c5d7dc559a26d861285d7da8da0b9d062785adc132e16ff0e7fbd1b42c7ecf4cfa36c5b143d8a946cea36c313d0759946d8bdeae1b5d0da1efd04feb6eb42f7db86d8600831041482b7acf436f21b429fefface436c58a42a661cff05ca82154151e0c5f0b2f87cbdb2ea166effd6c30042f7a163f5bd68216418b20a590b07a7824121db7ad8b5b873fd775a1f170bdf856fca61e0c95431a6eeb7675adbad8bde854cc16261e570ec8832543e46344ad9d6c73fc192a1f2361d68265d7869c3ad8e7fa7c13075b1e970514afab43cf209c50b1fa46b5d35a172904ab828554512154b05a58202c3c16091b054d87c6c12b63c1967c07a6b639fedf15046982d9c3fee15570efbb4cd3235b1cff0e8b858dc126e093f0f9fb6cd37d5b1cff6b5687dd43a2e1637049b824fc3e7ec9350ae775ab639feeaad55ba87bc42ace1e37043b8235c3a6e9aad8ec8af0d3d55b163f04cba4ab429fe1cff0b5b85bfd626992ad846bb01d3c55b0c4d565668ab63e3216b50eb3873dc2cee1f770afb879dd6919acadc456bf4b5d15af8ad6456825dc2b9e080f046b82b9c3d9ee674fc56c56643ece0c8f0f47accb3d15b0a3f0427becd3915b1e794856622b6149e1e3f263cbdd342bed90ad8612bf4b416be08010e7fa2cb411020c810fc88259c2a2e1d97052bbb1d5e26a0c9504e185b143d8a0cb50af387b9cd2fa4c17559685985c259ab2d8e7f9e1a504698b2d8427828fd665bec75789a8770c3f860cb555ba9b9a412adfd2d8fce827db7a5ba7cd062683075725ae12d0acc87d9c16ae0c8f0f478793c2e9e0c0f55ba826443f3a1e76dc96c5a54142e083704478217c11be09df04e7aadd413221f9d047b784b6105e0911044882645545aee2d045f82ffd8459ee2dd31687dd42a2e1e370b4787e7c2a7e1cf70fcea29d34c5bc22d0aae8765c136e164f0faf824fde85a1df6d516c7e442ace08e70b0b8745c172e165705b387e7556e9c22dc016ad0b43de209670bab830dc126e15b7063b8555de85b1f9d493a6d0b6180215410fed874ec10760b3b0b538549def9a0b9d5be682bfc126617330f4b8200439fe084f649a85a0545127a05763a600b62c260a57043b82d3c3dbe1f3f0eff87fdc3f3ae274fbe6c73fcce6db7cd8527878fc2bfe4c79763a69f36a61e082ee3e6e0b343cf209e10ef08cbe43fe61d0b040582c2c10d6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa150405821ac7f6d9d03fa81b540c156ed8ed35c282bdbea0708776c7687fdbaa070ab70e7fb63b415ee1df7677eb0275786a95bd04f2859d43e2a1d1505bbb1f542eedb103ec76853dba2071ef104b3830dc2b6ed8ed0aab6040e129216b7046982a542dfe1e7104cc853fdec058e038b5ab9e73ec07c35d7301820bc39fef7dcf301c2ef439fe1e7904e2aa00c16321719045a82ad4be72a2030ebe8245c2f3e1e3f6c46830756919a203840082ef411fef4030ecc82e642ece1d570f8787de4cf122598fa01c7a5db00617ed0ff682074183a0a5f055f85afd0bba99dcec01c2d7d311998038636878759bf9a803e0018565c149e1e3f04dfbe0f4183a15350b9aa22e38007084f53fe828fc3d2e0b5f4d8e9a4e5dbfa1d3769fe85fb43fda081d0b5fb07f4157da7fd8f4ba0ff414be1ddf0e9ba6c74d272d3fd0bf687fb4103a16bf60de82afba7fb1cff699a9a77c173a09c311da60ff6183a0a23051fbb7f43fae7a6af6fee6c742cc2c33ce6fec78b53efa09e5055a823fdcbf995fddb4e830bbcbfb0b5f051f87a5c15fe084f0469b07f412920a1578deb657439fee17d604eb7934fe825975052e9d60b83fb8efd677ea7bf5b87af5695a1e67bf6189ac35d34caabd739dfbf1bd7e7a63bf639fe1e790ef287f9539fa0c4d4d7e87fdc16eec09d3fa09dca4eb059afd8bde854cc1332159161ae8257416261f131c7482e7c109294c57c62876d410760a870572673f7363a1661747e82664d2720c3b051d853ed31fad31d060e8227c2fde17bf0e7fbbe75156198fd85ceaa3f3d1fbf1bd057b6a3f6d2721fdb061d820ec14760b270b53853eca256c33d0e7f8227c2fdeef9d795867df7bfba08d368debe6f4189a1e976dbe82dd43cea25d94ade879ec107616a7052ea69f3b6fb0bbd0499873fde2fa157d0b098784c2a26b69d0f17a89f439fe16750ada87c543a2ae3917f3ea79f4123e1d9f0b309fd042a220c050bd782564d1a20c3b04d5828ec14161efb0e83830ad698a17790f1c82bbbe2fb0a3f0427b59f502fae17d849787c8c3b226b3ac0beeda74105dfe7d8e7fa1354173ae334cf3ec73fc19227f410a8887f6c10760abb7928759f63cf2f27d0b3aab1f411fe0ab7052eaa9f42dfec09ccd3ec5ef499a61532d53ec73fdb0ba16ff4d267c9f7c72208ff4a3e85bfc39fea27de04e9fd043a760b3b0a938e08414ba1cff2d426b1f639fe1edf0fbbbd755813a0b9d35f5651f63e2a1d15403e87f5c3dbe3fb70fbb8747c13def5d50435829ac173a080b0f05b117415360a2b0b308f064b325807d8b7f873fd577ad5511e0ca3ef4173ab7bd719a63ef639fec45d5bdec3244fe8215110fed820ec15761cfb0503977ac2d3e09af566a8307b577b1cff05eb8575c14bac45d06489fd042a2299710fed8552c3a96083b04058282c15761cfb0503878ac16565deb4f6882b5b2b7b1e750f4c82a65813a0c917c487e6f615fef1bd04df82bdc2e2e0a5f04c7874dd6379f1bd860eb8ab3637be1456c76746f612920999054a82bfd837b1e970bde854cdf07a98bd0ac88257586ba1d130589821dc169e1edf0f9f9c3fd04badabd04e187c8d957a092eed5ec3005a1ba0bcd0b0699c43957b1cff565e82aec3d76083b0f1d879ec18f609a7237e9146418660b9f0a8f875d56561acbdf462b5994edfe1faf061985bbc2d4e1da75462820ec16760b9f0f3d859ec8df998bd8514b08f43cf2084f405e87f5c2f3e1d290f948297cbe720c1d3d35602f6147e1cff4d8e859843e221e11349c87f6c1876163b049d820ec14761e3b0a9d82aec3f76177b0e7d8281c164e16a705e3855ec100e1fa70ae3bb8f4a2563209419eb0cf6156e71eac19ec74ddcc7a953d0f5a85b55ea7aea3d0f3496d7ce5bdf53d8b748775450d2e780ca9ec54cc39fece3d751e85ba4b1a62869409e94464c2a235e90eee82c7410e617bd0e7fa2ac4c956ab7105819b37b027b1cff0bf782954155e08252ef57b8f6173af9dd698e738f62c521e6904aa859a4155e08715c2e798f610d60a6b04058782c3fe60a9b05158f0653cb9ea3d8514832a4be7208cb05658202c3c16082b0b0587a6d3cb9c23d842782d7dd87a0a3f6e1ef6574183ad044f61ec73fd687a09910ae7824bd7a99b43dd21eb987410ee1f3f478e690f6179e15cf046ba9c73f07b0a2904998757416ba1eb70527878fc3bfec35d04df83074137a4c793f78bb1d4185e0b9d04c8b9873bfbb1d19058c85c643e3208b5047fadf73efbb09915c466df7616be0bbd0499873fd33ba0b9d42ee825f42afa16130f098544c18ae1fb70bfb8dd8411960acb04058782c3d56160b197782574177e0c1d2d75878bcdd720c252a1d8fa7cf9d68c850bfc98bac3cb21f25048f617763cbab9dcfceec3074ee51b9ddd156830749e5199dd857f8234d43baa2ad0b3b8759c183adedd7e7ab7d7556b9a1dd8f4bb7b7556ba09c3686eadd73bdbb0801051482ef555ba1d9905cc8755c169e1677065482a541196c35d040585a2c10561d2b4cae97ce43ef1aaddda46830743d7e160d04fb8200418020a290bde854cc2b220a95604e8744c162608770f9fa0974e1fe0ca90aa08232c159609210bd88563410161e0b05e6820ac2c1609c30f9182604125e49110b1c8fea3a1bb17bd0a9982a542b22c35d0be68744c1626825cefaec28a412ae14f73e4b6bd7673de56857e7a923a58139b75d8e7f97ce473de1e976dae82d3c101e1677325cae233b6bbb48d060e8777db2b9ab5d8400a0d741502087704abad234152a0c1d0e9bb0d762b22c09cc1aec28a4195208cb040585a2c10561d2b051fb457473de995d5a4683075f9ea42e96caeb0274125e1f232474765762f7eb2f4ccaec73fc169e69690407992e4141e0c2529c77457610020bbd0f3cbf9743b320b990fbc7f977691a0c1d5d2e87afb3cbb1cff0b3087844d27214f90e7c87f6c2c72f79d041d855bc66060abb0be2b697374bb1e8d652e76976b672786724f5828d450d1ca5d8bde854cdd8ba1d13058987fdc2b22) (ReplayFast.packedGroup 2 0xbaf8313c132e163f057fa040d210609c50b5aa380de37a15b70effa57f4137d9083cf8187fb4103a0a1d0b5b853fc10fe980304bf67c0f455af1bd0427b6c0c2b2e1eb70adb878fc3bfe09bf1748857dd6d3a1f1b45a6830bbb6071e970469b440de60616370bcfac40be6079d030feb87b7c3eee0a5f5b4e87b3cb92e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| pos 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| pos 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 106 ||| neg 107 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 106 ||| neg 107 ||| neg 124)) (b32 : f 32 = true) (b42 : f 42 = false) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b62 : f 62 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b96 : f 96 = true) (b106 : f 106 = false) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 84, 86, 97, 106, 113, 125, 128, 145, 193, 212, 215, 249] := by
    by_contra hno
    have : (neg 32 ||| pos 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 84 ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 125 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 193 ||| 2 ^ 212 ||| 2 ^ 215 ||| 2 ^ 249).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h125 : (2 ^ 125 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h84, h86, h97, h106, h113, h125, h128, h145, h193, h212, h215, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 125/2=62 by decide, show 125%2=1 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b62 : CertH5.Sinz.extAssign p w 62 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (61, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 61 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b42 b43 b48 b53 b56 b62 b64 b72 b96 b106 b107 b124
