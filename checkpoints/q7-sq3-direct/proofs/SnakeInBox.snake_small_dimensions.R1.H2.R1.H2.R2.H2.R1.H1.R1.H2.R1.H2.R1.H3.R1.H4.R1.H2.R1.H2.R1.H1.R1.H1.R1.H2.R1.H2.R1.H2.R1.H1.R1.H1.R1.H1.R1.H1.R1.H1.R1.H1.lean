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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (leaf 9866092675) (.fork (leaf 13087318147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))) (.fork (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595))))) (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 81922811273347))) (.fork (leaf 90718904295555) (.fork (leaf 81923079708803) (leaf 90719172731011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)))) (.fork (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))))) (.fork (.fork (.fork (leaf 21441483431939) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)))) (.fork (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 83022725570691))) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))))) (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623)))) (.fork (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743))) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621))))) (.fork (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981)))) (.fork (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521))) (.fork (leaf 40134926082057) (.fork (leaf 79790579942186610048679940) (leaf 79791760533807327459983364)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404)) (.fork (leaf 79791760605869320014209030) (.fork (leaf 79791760605869320014209028) (leaf 84122371432583)))) (.fork (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 92919001325703))) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581))))) (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941)))) (.fork (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481))) (.fork (leaf 110512261243017) (.fork (leaf 118482109776551452418818180) (leaf 1138699)))))) (.fork (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149))))) (.fork (.fork (.fork (leaf 42332338626565) (leaf 24740957921293)) (.fork (leaf 42333143965709) (.fork (leaf 24740957888517) (leaf 42333143932933)))) (.fork (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252))) (.fork (leaf 81000833945388945089052676) (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136196747268))))))) (.fork (.fork (.fork (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669)))) (.fork (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 1171471))) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 43433863536647) (leaf 81604190059559036492267526)))) (.fork (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723237347941498886) (leaf 87420906365063))) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759)))))) (.fork (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 113810124955783) (.fork (leaf 113811198697607) (leaf 1187857)))) (.fork (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))) (.fork (leaf 88520417976457) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680))))) (.fork (.fork (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 29138736029701)))) (.fork (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))) (.fork (leaf 99516339658901) (.fork (leaf 99516071190661) (leaf 122109330011296305306026116))))) (.fork (.fork (.fork (leaf 122109330011298504329281668) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 30238247673863)))) (.fork (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))))) (.fork (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 118209782210711) (leaf 122712686017380005652349062)))) (.fork (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 48929945346069))) (.fork (leaf 48929945346057) (.fork (leaf 48932092846103) (leaf 48929945329673))))) (.fork (.fork (.fork (leaf 48932092846101) (leaf 48932092846089)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 123317222723171364021371016))) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571))) (.fork (leaf 6107144219) (.fork (leaf 2080595987) (leaf 3959676955))))) (.fork (.fork (.fork (leaf 3959644179) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 10537361547) (leaf 12550643867)))) (.fork (.fork (leaf 14698127515) (.fork (leaf 12550660251) (leaf 14698143899))) (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123)))))) (.fork (.fork (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883))))) (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122606352326811) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))) (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657))))) (.fork (.fork (.fork (leaf 53330676293649) (leaf 106113677910169)) (.fork (leaf 106113677910161) (.fork (leaf 106113677893785) (leaf 106113677893777)))) (.fork (.fork (leaf 106113677861009) (.fork (leaf 1335331) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))))) (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))))) (.fork (.fork (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))) (.fork (leaf 125905424130181) (.fork (leaf 125905692565637) (leaf 126943852662114104741478532))))))) (.fork (.fork (.fork (.fork (.fork (leaf 126945623585576177102004386) (leaf 126945623585573977877397636)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 56628003266567))))) (.fork (.fork (.fork (leaf 56628540137479) (leaf 88859811120685952419553314)) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))))) (.fork (.fork (.fork (.fork (leaf 127550160291368085293949090) (leaf 127550160255335989672951942)) (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489)))) (.fork (.fork (leaf 57727112241189) (.fork (leaf 31338833174537) (leaf 57727112224777))) (.fork (leaf 57728185999369) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))))) (.fork (.fork (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 101716168335525) (.fork (leaf 128104447402149) (leaf 128152926073696271925018760)))) (.fork (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864))) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 95119232770189) (leaf 103915460010125))))) (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964)))) (.fork (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 61026049810471))) (.fork (leaf 34637770743823) (.fork (leaf 61027123585067) (leaf 61027123585063)))))) (.fork (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 105015105904807) (.fork (leaf 96218744414351) (leaf 105015105904783))) (.fork (leaf 105015105872015) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))))) (.fork (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957)))) (.fork (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085))) (.fork (leaf 106114751783081) (.fork (leaf 106114751783057) (leaf 106114751766697))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106114751766673) (leaf 106114751733905)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661834773))) (.fork (leaf 64325255864341) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568025196665124454420)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702859460787) (leaf 134702322573461)))) (.fork (.fork (leaf 134702859460773) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220))) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 1499191)))))) (.fork (.fork (.fork (.fork (leaf 34638307680295) (leaf 34638307680279)) (.fork (leaf 65425170161715) (.fork (leaf 34638307581975) (leaf 65425170161687)))) (.fork (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126))))) (.fork (.fork (.fork (leaf 135802505322663) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569))) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (leaf 94300641405253634983526424) (.fork (leaf 106115288719529) (leaf 136902151184567))) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 136902151184565))))) (.fork (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))))) (.fork (.fork (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))))) (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (.fork (leaf 1564735) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (leaf 69823350956079) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))) (.fork (leaf 4362592289) (.fork (leaf 4362575929) (leaf 4362575921))))) (.fork (.fork (.fork (leaf 4362575905) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601))) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225)))))) (.fork (.fork (.fork (.fork (leaf 12953559217) (leaf 12953559201)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433)))) (.fork (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281))) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))))) (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55530236715013))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125907571875973)))) (.fork (.fork (leaf 125907840311429) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676))) (.fork (leaf 1630279) (.fork (leaf 56630151028807) (leaf 43435608825863))))) (.fork (.fork (.fork (leaf 56629748359175) (leaf 56630151012359)) (.fork (leaf 98531217821732469624815622) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)))) (.fork (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679))) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023109831)))))) (.fork (.fork (.fork (.fork (leaf 118211393151111) (leaf 1646665)) (.fork (leaf 48933166964805) (.fork (leaf 57730333745221) (leaf 48933166948361)))) (.fork (.fork (leaf 57730333745161) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))))) (.fork (.fork (.fork (leaf 128106595147973) (leaf 128107132035271)) (.fork (leaf 128106595147913) (.fork (leaf 128106595131529) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352))) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 50033081294923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498)) (.fork (leaf 138430640403998419151503498) (.fork (leaf 138430640403999518663131274) (leaf 1679437)))) (.fork (.fork (leaf 42336231399437) (.fork (leaf 51132458688525) (leaf 59929625468941))) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))))) (.fork (.fork (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932)) (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 112713566560397)))) (.fork (.fork (leaf 121510062301381) (.fork (leaf 130306155323589) (leaf 139035177109791426989342916))) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)))))) (.fork (.fork (.fork (.fork (leaf 139035177109789777520525452) (leaf 1695823)) (.fork (leaf 52232104534087) (.fork (leaf 61029271330891) (leaf 52232104534031)))) (.fork (.fork (leaf 61028197556239) (.fork (leaf 61029271330887) (leaf 61029271330831))) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))))) (.fork (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)) (.fork (leaf 131405666967751) (.fork (leaf 122609573945487) (leaf 139639713815582235803861190)))) (.fork (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803828366))) (.fork (leaf 139639713815581685712470158) (.fork (leaf 1712209) (leaf 62128917192783)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62128917192781) (leaf 62128917192777)) (.fork (leaf 62128917192721) (.fork (leaf 114912858317001) (leaf 114912858316945)))) (.fork (.fork (leaf 114912858284177) (.fork (leaf 114912724066449) (leaf 140244250521373594172883144))) (.fork (leaf 140848787191137255437123730) (.fork (leaf 135804250415303) (leaf 135804116164807))))) (.fork (.fork (.fork (leaf 135804653068487) (leaf 135804116066455)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))) (.fork (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 142057860602720521998090390))) (.fork (leaf 1777753) (.fork (leaf 66526963769417) (leaf 53332287234073)))))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 103972048106303450790821912)) (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033)))) (.fork (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 67626206978075))) (.fork (leaf 67626341195803) (.fork (leaf 67626072629275) (leaf 138003542139035))))) (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725987057741)))) (.fork (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 139103053652125))) (.fork (leaf 143871470702081848601379020) (.fork (leaf 143871470702081848601378972) (leaf 1826911))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69825498701903) (leaf 53332689936415)) (.fork (leaf 105785658223678075989245982) (.fork (leaf 140202699579599) (leaf 122609976598687)))) (.fork (.fork (leaf 140202699579551) (.fork (leaf 140202699514015) (leaf 144476007398866557538517150))) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690018385))))) (.fork (.fork (.fork (leaf 53332690018337) (leaf 53332555800657)) (.fork (leaf 53332555800609) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184)))) (.fork (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))))) (.fork (.fork (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 16309330147))))) (.fork (.fork (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 16309346531))) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57731139264549) (leaf 59930162520133)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205)))) (.fork (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))))) (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (.fork (leaf 1892455) (leaf 61029942616163))) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279)))))) (.fork (.fork (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))) (.fork (leaf 135805324288227) (.fork (leaf 128108608643239) (leaf 135805726941411))))) (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)))) (.fork (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913))) (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227529))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129454227497) (leaf 66528037642281)) (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593))) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185))))) (.fork (.fork (.fork (leaf 147497805479605312215908520) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))) (.fork (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989))) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605)))))) (.fork (.fork (.fork (.fork (leaf 62129722466349) (leaf 139104127590605)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)))) (.fork (.fork (leaf 1957999) (.fork (leaf 62129856897103) (leaf 62129856897071))) (.fork (leaf 69826572574799) (.fork (leaf 62129856700463) (leaf 110621361574202983892762670))))) (.fork (.fork (.fork (leaf 140203773452495) (leaf 131407143362735)) (.fork (leaf 140203773255855) (.fork (leaf 149311710749391465442230446) (leaf 1974385)))) (.fork (.fork (leaf 62129856946281) (.fork (leaf 62129856913489) (leaf 62129856913457))) (.fork (leaf 62129722695761) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (.fork (leaf 67627683438643) (leaf 138005152948451))) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603))))) (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867109)) (.fork (leaf 68727597867061) (.fork (leaf 66528306044981) (leaf 68727329300533)))) (.fork (.fork (leaf 112434528969722038816768052) (.fork (leaf 139104933028069) (leaf 139104933028021))) (.fork (leaf 136905641205941) (.fork (leaf 151125025714356761367576756) (leaf 2023543)))))) (.fork (.fork (.fork (.fork (leaf 66528440279095) (leaf 113039213253971786519593046)) (.fork (leaf 113039213253971786519593014) (.fork (leaf 113039213253971786519461942) (leaf 113039213249465437307715638)))) (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))))) (.fork (.fork (.fork (leaf 2039929) (leaf 66528440393817)) (.fork (leaf 66528306077785) (.fork (leaf 66528305946681) (leaf 66527500640313)))) (.fork (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775456441) (leaf 136904835801273))))))) (.fork (.fork (.fork (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 8389615707) (.fork (leaf 8389615675) (leaf 8523833435))))) (.fork (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 17114833147) (.fork (leaf 16980599003) (leaf 16980598971)))) (.fork (.fork (leaf 17114816755) (.fork (leaf 17114816731) (leaf 17114816699))) (.fork (leaf 16846315739) (.fork (leaf 16846250203) (leaf 16846119099)))))) (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797)))) (.fork (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))))) (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243728991) (.fork (leaf 69827243663455) (leaf 69827243532351)))) (.fork (.fork (leaf 140204578889967) (.fork (leaf 140204578889919) (leaf 154147487882384119948886206))) (.fork (leaf 141304358969537) (.fork (leaf 141304224751809) (leaf 4210947))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4210951) (leaf 4227337))))) (.fork (.fork (.fork (leaf 4260105) (leaf 4276489)) (.fork (leaf 4309257) (.fork (leaf 4227341) (leaf 4243725)))) (.fork (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345))) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))))) (.fork (.fork (.fork (.fork (leaf 4342033) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4276501) (leaf 4210967)))) (.fork (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))))) (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4227357)))) (.fork (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4227365))) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373))) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4358445))))) (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4210995) (.fork (leaf 4325683) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151))) (.fork (leaf 4276537) (.fork (leaf 4211007) (leaf 4260159)))))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))) (.fork (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4276549))) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401))))) (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4211019) (leaf 4292939)))) (.fork (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789))) (.fork (leaf 4292941) (.fork (leaf 4309325) (leaf 4342093)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4227417) (.fork (leaf 4260185) (leaf 4276569)))) (.fork (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4292959))) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961))))) (.fork (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813))) (.fork (leaf 4211047) (.fork (leaf 4227433) (leaf 4260201)))))) (.fork (.fork (.fork (.fork (leaf 4276585) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513))) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))))) (.fork (.fork (.fork (leaf 4260215) (leaf 4276599)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4227453))) (.fork (leaf 4243837) (.fork (leaf 4325757) (leaf 4407683))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))) (.fork (leaf 4563499) (.fork (leaf 4424069) (leaf 4440453))))) (.fork (.fork (.fork (leaf 4407687) (leaf 4424073)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4440469))) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4424089)))))) (.fork (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))))) (.fork (.fork (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4424101))) (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))) (.fork (.fork (leaf 4555181) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117))))) (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4555191)))) (.fork (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4424133)))))) (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))) (.fork (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4424141))) (.fork (leaf 4440525) (.fork (leaf 4538829) (leaf 4407759))))) (.fork (.fork (.fork (leaf 4456911) (leaf 4424145)) (.fork (leaf 4489681) (.fork (leaf 4407763) (leaf 4440531)))) (.fork (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4407767))) (.fork (leaf 4456919) (.fork (leaf 4538839) (leaf 4424157))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407775) (leaf 4456927)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4407783))) (.fork (leaf 4424169) (.fork (leaf 4506089) (leaf 4440557))))) (.fork (.fork (.fork (leaf 4407791) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))))) (.fork (.fork (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959)))) (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))))) (.fork (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067)))) (.fork (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560))))) (.fork (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14227767307)))) (.fork (.fork (leaf 14228217940) (.fork (leaf 745483) (leaf 1794059))) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 1925131)))))) (.fork (.fork (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739))) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))))) (.fork (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187)))) (.fork (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796))) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))))) (.fork (.fork (.fork (leaf 13825064979) (leaf 13825630286)) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 745491)))) (.fork (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195))) (.fork (leaf 1925139) (.fork (leaf 1925267) (leaf 942099)))))) (.fork (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696))) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))))) (.fork (.fork (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 113259898847256)))) (.fork (.fork (leaf 116558433779736) (.fork (leaf 10201292824) (leaf 14698086424))) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203)))) (.fork (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))))) (.fork (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))) (.fork (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))) (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358)))))) (.fork (.fork (.fork (.fork (leaf 14227767331) (leaf 14228414548)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))) (.fork (.fork (leaf 1794211) (.fork (leaf 1925155) (leaf 1925283))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))))) (.fork (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520)))) (.fork (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776))) (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 113260972589096))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116559507521576) (leaf 11275034664)) (.fork (leaf 14698217512) (.fork (leaf 15771959336) (leaf 11275231272)))) (.fork (.fork (leaf 16308830248) (.fork (leaf 95669054717996) (leaf 98967589650476))) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636))))) (.fork (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 113261241024556)))) (.fork (.fork (leaf 116559775957036) (.fork (leaf 11543470124) (leaf 14698250284))) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 16308863020)))))) (.fork (.fork (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126))) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 11677687854))))) (.fork (.fork (.fork (leaf 14698266670) (leaf 15772008494)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 100067638165556)))) (.fork (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 15772057652)))) (.fork (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12214296630))) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478))))) (.fork (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 12214558774)))) (.fork (.fork (leaf 14698332214) (.fork (leaf 15772074038) (leaf 12214755382))) (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499)))))) (.fork (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907)))) (.fork (.fork (leaf 13691740236) (.fork (leaf 13825065019) (leaf 13825957966))) (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 1794107))))) (.fork (.fork (.fork (leaf 1531995) (leaf 1925179)) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 745539)))) (.fork (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))) (.fork (leaf 1925187) (.fork (leaf 1925315) (leaf 1990723))))) (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 112163608428616) (.fork (leaf 113263120072776) (leaf 116561655005256)))) (.fork (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 15772221512))) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 113263388508236)))))) (.fork (.fork (.fork (.fork (leaf 116561923440716) (leaf 13690953804)) (.fork (leaf 14698512460) (.fork (leaf 15772254284) (leaf 16309125196)))) (.fork (.fork (leaf 116562057658446) (.fork (leaf 13825171534) (leaf 14698528846))) (.fork (leaf 15772270670) (.fork (leaf 13825368142) (leaf 16309141582))))) (.fork (.fork (.fork (leaf 14227824724) (.fork (leaf 14698578004) (leaf 15772319828))) (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 1925211)))) (.fork (.fork (leaf 1925339) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 1925235))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xfae03c881d301f8c07fa3020182110a380ad6301c37b1c1db40ffb2fea07ecb03e22dfc0b8005c2076b03fc80fe0e00c0fe95aa22f6381e40c0da8e9a076b83b681f8e0ffb03f6244b91df4dcb606c7b65a03d0c3a5c0cb060453033a3b181f3d811ac0b88ebf07db83bbd0fa4dcb6079bae9390a84068003581dbfb02b981550ed45b8d143a877a83b816e3477fc1da81fe65b8d03bd23becbf72dc816b0f17b500a780ae6054782a2c0eecd5f11ddd5b8d1de508f7039a01d841db45b8d1d550494076b019600a940ff60473813301fe580de15ad73cebac2603303d023fceefbc17b91fe609e7028e18029098c098e02b4015a84e7c602245f581d101f3c0fc72c46a1706c4b410010bdc87f8300ba266c099c0e6e075583c3c13dea47926690e973006a2df816fe05c002e081f480fd48fd66ee85dcc83eb588c82d882e1efecd80051d34079207e381fb1bc1e85c1056502b3a74441e40bfe487e2074b81f58b8d8a7256fed83b2cbfca8b7e05bf817001facdfc10fd50e972ff001f481f760ecb2e3629c95bfca8b7e05bf817001facdec10fd50ff32b32afb950b9c061c2b7105c1031101f88bfb68ebf6b2f5c6c44335e6185a397df10a78056a03fc5fd3ae5b07a183eb01f881d2e07fa03c801960bf82849402a117b1cba9a8ff32fa197205b27a20bf55d321749835d7ee0bf72dfbc2f0e92d5ef0b41644bac2aa65baf55ec7af3f0ff304f3829ec14fe5f9c42c897eb01dfe07766e40a82fd4a76c1ae17bc8cca426602268bac285d403230323c25c687ce424814651a31e8adb037001c2829d571b110cc5f8b426609c950dc286e206f917e30b8ca85c103e423df91fbc0ff32e7dc6a882e75f8aaf63877a9392a36fd0dc286e0037101c981cac0df21a91179841fe607c847bf373ee353d77f40cb05ec52f67a16441d2e5f6d42bb02b9c26e8ded446f3a1b801cac05d2be5905ee433223fccbe8e8bea06430321c19145cb607a3b7c891fe60ae6056d02a3c151644e32f9fb7cf00f888f9b4433082fd1114050107af21350458a86e1435621b880d040df7070581a84a32c09ee44e387ba83f101e40be6a5f4043d22313c1136dcd6b96c1e821fe6559042e7566387f981124417e888a06dfa1b800dd5149e13ce5f27457317c680ff0076a02e917ca81fed720617bcb2cc19950ff32e86a3fdac965138c0ff05f1407fb03fccb902a0bf46e5a1b981c94108302e903fcd42b43fcc1f6e0eef6aebb72050b9cd7d6151e0a8b2f8023afc1f6e1dbf4777a3e2d0f78d5d7435821ac90b9c06800683974450d9406a2043304c1d93343fd81fe65eea22aaa4c1dbdf085ce2f7b566387f997445089220bf4445036fd0dc006ea06f981c086bdc0f9643d6356683e0c3fcc0ebc8eba42e917445089220bf444511d311b7e8d2a4695a1b800d0006820375037cc0e040d4703530d7b88b781d6a15ce09970265172050893123e0ff45ec703f601de91d1c07d203c603b2ef6341706d51d450edc6c12500998054a03fd03a5c17bc8cca6f0797a31113405d42eb0a322c0c8c077003cb03edc1f9e3fc32e9017ab50c380c4f2f5487a48200b76150b3c8b0644730ff32f4d21ba91bae86e006e38379c0de2072c17ec098a00cc287ce47c522bae3535462ca66a3fdb07afa19851eec8e56472db46280dc006e603e72379c1bccbf620944de2144f381e40bd008ebf07cf0252c129e07d2539f01705acbc1f881fe65c6c44330223c110e272546dfa1b851b8c86e4437001b881b8e0dca03750377c1bdc0df3038101c981cac071e06f501c001cbe0e3a2f1d8d48824125e6043b535e38765978ccbca80ad7455b1795cbc5689671f5b3ed384bb02aec258503ce19948ff32f1c978ad12ec32c64961179014c44a2a1097aa2eec0b8c067045ef23fcc8d50354963b521819f66c3fcc1efc855203d521481af741738bb9f7196128c896702aa025990f548470ba1d06b0435921a001a0e0cff036501a88260f74f2094484a9539f01a610d348680068381a801a0c0d97ba79079003eb1786d0fc45d4d42e0d10587f99785908980f3a03d2595eaf09370cd0ee00fcfb8f1079e479d01d62e39412890cc88bab02eb03b5c0f240fc707fd975840fd885c102f629e3047be571b43d0a1738089970ce131604c604c70263c0ad007f8bbed044cb11d07d602f7219911fe65dcc42e7177410be80bea06430321c19140751076f83bf921ba8698434d21a001a0e0d57068307ba40ba807ee42e08d7581e8ea75d02908dc283e5e35cf284c027f96ba209a7052787c485d3ddce82e0a53bad512170529e41fe80cb05dc22d5123b981cd605c12ede95e7dbafb75aa1d2e5dbd2eb521870bb0b75da080084a242f7376a9133604ce075581e581dcc84a942a501a61bac20680068b01a801a965d4c539f09efac4b217041fae8b0603be21001080284a245ef233291134054a2e40a322c0c8c077007e7974807f8604a9441521a610d348424046f02c680d000d0702cf21a801a0c061c0627810310f48a22444e312bf85ef233290a94089a2eb0a2cf919160646ba4104a243aa03bc9d27c7bcc50b4579f52e25c8187f989cf83de60e972eb6a1e580f008ee653a4d88eac4b217041f7775360800dd60420501dc00ea8d89642a5017041d96889ab90304a24254a1a610d000d1603500352c0fc45d450f7997530b12c85c12bcfa9740ba9adc8143d22313d2e243f7abd343fcc0f2c25a503c029d240f04852178e5040042f72279cba7e899b026709efac4b21704ba5c3f5e1fe60866044389c9513e489f346dfa2718b9ee06e007b5260640dd40a3eba5b0b17ba5327361cc3ad7910ac44b0a17bc8cca6e8da322c0c8c0eff444d015280b388e2668352372815d60e5a0cc30ff32e88a82fd1b7e8dcb437001b980e200e4a08418b3787f99562d15cd56420a408ece1fe40ff62e84082fcb9f170de1fe60dbf46e32372d0dc00dc70373039581bd40e4a09ba0420c8aaa571a178e0470049331788573c5558200217b909c809caa343040145ef21468146c0a37028e015a4b9b684d00268813480e720eaf03ca01e050f088f06641d973701e3485c12d4d21522732c226eba9c1005128cdcc34413823dc095c0734075701d840ec8077203acb732d1136054902e95c3383b321704b534d76a424a01520089805ceb73307d603c801f880e985cae474503a6c0ea4073a473d239ddb96c0549b96b0ff3b5590ff3074721704b512afa51d0601132b10d72b110cd697a0cb02da005ef23329b9288bf70323019b80ee007a447afb72681fbc85c12bb536e340b9c5ba6348b5aed462781738aed48b7f02e03d4787e303fccb914876c03d136eedac3c5bb142e701706bb543fccb9025c7e43ac23b2d0eb4ba0c25b901706d44c3fcc0b22561eab2507a047f996eedac6085ce02e0dbb387e303eb8b8e40e8f07ef03f6abd341704b76685ce03a603fd8b7741e820a385c6142e7171991f4c85c1acdf51432d4583a3c1d1c0ecbaed90e9707e301da81f5c0ff22e2b23f5d0b8235e36d45a165208bc3fccb87a8fd742e08d78db516859411fe35dfcb5348cff4685a13300d00068603a6036981b343b2f2e1f03dad1eac8fe7051dc057973b406687eba17046bc6da8b42ca1011d1fe416441dac0ff307f955928200a251913ce5bbb447b811f811fe095e04af81cd01d5c0761076d01038103e06582e1016e340a436e6617bc8ff305bf02dfc0b8005c103b4a3b3d0eccaf7f029096f98b80e871047132389d0dc00dca037301c880e5c0e5a06ff048245fc6c14217bc8cca47f98167920d6058c05fd21c891c8c8e47437001b881b8e0df3037e039581bee0e0b03800397c09fc89fe42808482409c48cc746632326c0ce08cfa0655819f0266c279a17bc8cca47f981190a3123d7d2de58167920d6058c0c7682fe9a31687224723a15d80ae206e006e381c080e520e5603800331d0a040c9e46770a1685ef23fcc0e208e264713a1b801b9406e6039101cb81cb40dfe0904813f9aefa1b94198d0fae07f995878b76285c12d51a14841fe56ecaaed5440e1fe758321fe60fda2aff03a380fd807d207dd81484a2c88a36051bd63085ef23329b7368c8b0323019b81d4e0772077fa1e916091354eb732074cb72b094647f98257cb3161d660f408ff32b0f16e40562158c21fe65aa347f95148824a16cc913ce051c02a103eb80944daa303f1151f574d6ba4e5f21a4c1d0b9c0d070340018701b34869a0359035dc0d7c0d8f0348834a8730006860254a342c12ec13f12cbb16cec0f220fc62dad83fd81fe40fd743a603b581fe6592b454782a2c1fe6554f47cb2e9a43e0c3fd81dac5b56074783f6942ac222808920ff203a603fccb256a0bf596322b9c15be3a7f46dfa1b851b8c86e4496101b800dc40dc706e5037681bdc0dde038f0397c1c7405c6650b04a2602202b5d748c05ec44bd01269154e501e12155b2303f103eb80f4085492d92228e8b2ec886603c883f181fec0ff303a659f1acf95b2287d75aa3829083eb8b62a85ce03c883b580e980ff607f996c5c1f8d65e6146c0a37b6290791b5c10bde6d8716c2d17ee05fc2d768fde8200a104408256bdab6120ff2b5ff0946466523fcc0a9c055003c501f441f4c8f4f6ba68f668200a2f791f8c5af642680134409a40f06641e0784876b03fccb5dc0e8f07ef03f6878640549ac615ae645ef233290c8c0ea7044d81524189e69161fe60549062796b840e99587a1fe741f21d2e04a26d5f2279c0a380fc62d6216b2d129c075442a1122891a54869643400341c0d8806ca06c781b50260f03e61fe6547d032c01cd81dfe0eaa077dd66587f983a2c1d8c076403f203f3eb36c3fccb56a8aef074583b180ec807e407e79592479d43fccb556d76a447b839a81d8e077003ac23b2d1137587a1f8c074c2d5223fc81fe60ed607fb564683ac570182c8da9a84c782b581cd60ef3077303bbc1df40ee7b12d5a882d2f96a2cb51e5a8903ba23ce80f000758039d03cdeb99c26681cde0789078bda6683f101e42b37c279ed4241e481f8e278c2cbb8efa82909697c0fac040047f9969a108100409044f81cd01d140e9b03a915c6dac8e8549030e028d8146e0569073d239dd5f4a3a0c2d352219ad21c3fcc4b0f58820f2007e22b8db591d18760c3f02b495da94b3a1d52173e1df2b3e4859102e096938b486899a073781d580f120f17079383cb80f02d76a422602e7c773c2a580e84076003c401f400fb007dc03ce35da908980b9f0ef107a042220112008985a2a2d1da1fa00ffd6886b4648aef074503b1c1e2c0f9f07e503bcd173f5ca2b4428baa074d81db01e4c0faf03f21685c77dc227c1cd40738074303a2c0e9c0ea6039b22e7ebb556800b42c88f7039a03ab80ec20764076d01dc41d548b9fae4904014415236fd1b9686e00373039581c9459f742e7167d80ff40664466703a5c08008ff303c815925102c48a2540bd71b864301d480ee0079607db83f3c1ff60eff45cfd72387f9bb3983c903f1c1ff4278cae373c320f4159a044f3810f010f613e9467fa342d0d0006860358036981b3459d943b081dc40ecc8eaa529d9625caa84054a127086fa949d23b3e0ff40946466524c1c0c828642431a018b0b3748baf02ec017640bb40faf07ed23bed4a7658972aa101fc91fd68b86058b82ddd8ed88e2f458301b80a37607100841d76eacdb21f493b7e853cab250cca529d9625caa84132e07ebb56490a940eea477ba3bd9aa5c0b171391a1c410dc00e36071d81cb80b8c476a03388670acc1a21e8128cafd7467fa342d0d00068606d303668b314895f03b881d654254571b42a48ecbc265c05ce0ab98ecc8df541fe84254571b47f901e810fac0549a297597e43b881fa00fdcd61e1e8f0fc6076b01f580f408549292703f6ac8e42e7eb8dc1f580ed4594f03f11659d0a92054a2cb6965743ba412897c0c04a9434d21e811a0ee9ae0e980ff607d701e441f8c0ff22cae83b581fe6591c0f4104a25b71355080d948d9646cba1a000d040d07068d81b181b14069a13b408eb82512251c0fc4074c07fb01e441f8c0fae2c9fa17386b56868003650db88ac8e05d2ae7b593b429e593ca855d899832c592a832c03b581fe40ff32c99164d113cf45921faeb5e30f4105912c96a279c6ab8d92cab1b50ab0f41061c50ad2856ab2507e207f981e441dac0fc603a603fd81fe40fae2b36b646db1e407a042a4942ae8b24892cb1540ad76c77a2e7c080084a243322892cb15458d2456ba346d0d1c8d1e468fa1a41154e068003410341c1a1406860665963101a7c0d47035401b280da20daf034901a580d900dab02f6225e80bc258b4424d21008485419916dc48ceb6b5106644665833a8155458df468f2347d0d208d07068501a181b0e06c806d582f6db19a190a094488ea512a96331097c278802f6346c00d908d0a06d50a8cc9f961902094488ea512a812f8b14d63124f101746094486644475212f80bd886c84685036a916ec128912ee04be02f6236391b1e86c843410341c1a140692034b0347c093488eb541b890a83322db8819d43a3315198190113fe06510637b42251524128912f6097e0f8b285282512892c0bd88ad746c721b210aa4068206850345c1a3e3b635f0288eb83cf21526bd34279eaa24262c098c098e04c7813200ad0056a03f1588c8290d60bac090fbb84a323329b02289e72c379614d153c055003b004cd10d30869a6a0001a001a0e0f4f46d30365c0a4013070a1891bd0301cbb2f07d5a1f510c680f664238b46284a323329175e05da03b604cd10d30869a6a0001a001a0e0f5b46d30365c0a4013070a1891bd00c84bb2f07f5a1fc90c5807b845c38119016bea4014e6d5840475381dc00ee40eff499a21a610d348680068381a801b4c0d0606cb84c1c8de806425d45a8ff2c09c1005128c876a099a21a610d34d40003400341c0d400da606830365c260e1431237a060390c84bb2f031a018b07516886611fe03fccb02e88a7022a022a81d1e8e7b474b21cf1147612744375237590dc006e2070503818aa252cc0b026077a529e5571929dbad9844d558dac02a23dc1cd4076003b601db80ee0075843aa21520089850aba2810946499a21a610d3486800683836981b2e57e3474381d880fb40fba04ab81e710ef08548029081130afd4861c109503e994bd685d427ce15db47d5d1bd02862133103ea23ead1e9eb5b4a31757d5474f03b6c0ff80ffe077da1e890a42044c02a4158781fb4a12a0998cd4fabcc15e7d4ba0040144a3219600a9457c32bde211f811fc0ede03aca1d9912768c4f0290817517fa43a9c0f488fde4627817504b88cf9c7c93040144a335ec5114e045403a80206c12ac0e8f473b21752bbe55e91168e46f467ce01870af4c85d42bd3a3d197c881fdaa489564a1fb651640f3d0ff32bd0a1752882ceb65ac3d5e020e6c0eaa077f81df80ee8877a42a4d23a82c89591d425405ce237a019050c84bb2f0a1884cc40c68062c03be21528af045787073b3ad982908113097704e671d99d15983aca113259854591d6cc18887c06d7ce147e620e0a4204cc04772ecc80dd48dd646eba4089094286e003710371c1bb6072c65570b86a70d05c4a393076603ef571d8200a2f790a340a36051b814701474575242680134409a40739075781e280f28078443c0a3c19907657534db421130ae663b9e0a9227deae20573207e301d301f5d5d0a08028c4f0ca6ae8503dfe846e037e21b801b7e082a44db921eab80b5c69ae66573d42a4d73c83b3571d85ef23329189e5735432301dc80ba469161dac0ff3a49d3a41ae3708662b8b15ca0ae488e76439b2226c73de8e8f463dd71b879da3bcd2b84b641ae3757016b8d2e7bd18f6571b0abb8226c1fb60fdead1705919e2b0eff075501df81df759260f388778444d8e7bd1f4c8c7b9e2b04942b65a16449e2a8c3b030e031ec0a9418312b6a03f18ae00d7024226079c822601e92b70c1005128c8cca6b7415b890a9c055003b101f6812b4079c47a7a3d99329a87d44cd3063cc4aee985c023701bf135ec86e004db9f1485ef233290c8c077203d222e9cd22d5b781e8c075903d1566b8200a251909984d4f423f023f812be0ede05d38bfd049dc1005082407500753839d91cf6873c422606925df9c10054ba056c3420903a9c1d1e8e76426647dc82a515accad7056bb2b46a1e911fbc8c4facef0fcb079db5ad03ef4251912be075943b32313eb4341d880fa20fba0200a251917bc8cca463b81528ad1a854e02a801f6819ae0fa643ce23d3d1ecc85d406278133077e01eff4ca6ae8509fda04a1437e237e908dc06e0037106c8d1b7e0e4f05f7020a918ce4cfaad140fdb07ed566d87f915a19acda8c4f1e8d054a2b3b83f18080289466b3c211f811fc0ede03aca1d99099805d41d99093b87f9d66d85ef2332917ee064603b901e911fbc85d4348b059103114f15ab2481f88acce8591278aa18883d051e008e7e565c07ebb56490a780ae6057382a3c0a940a8babfb086603d02d56d260ed47d030e01b291b2ea5ca43400341c0d6006c6034d02f6d4a763ada542b214f1d0c4279cac7f591a0b23440e0a9256404627958793f7685d22b7107e2a2c9051a051b028dc0ad205492b0e15878ac4a56306742230ec0c380c7b1d20860c6b1741ea9ac463daaac5884cc9a9f0eea4775a3bd96b6818f31d0615874c7a41ea11eceafa51d060d6d0972c561dac0d0591a49d4dc3128d08662b0a29e59092839ef444d831ec81f03eeeac1c859127422d9040c3825394f2b0fd75ac9d065a8aa8f071174e22b428a8a7cbdac3431dc0bcc047a4477263d008c20b8b4d78cb7ba927078caaf183be80ee887764f7483bb91dde07540779039ac0a3855e90473915550c3813074365356680d0054f01dd50b7e05bf817001dee8ef6529dd590825121991abae55d045d5817581d340ed707e383fe80f42851ca4c10741075f83e781f6c0f37428e14e34edfc1fe81d2e55bb451b0147014740acb056791bcd0f328f3a03ac01e691e6c85d22ad28ed0c1e7cd185079fa171193141001ab4c881603ac23ae99144875e42e9034a91a56868003410351c0d9406a622de04c1c0eb4bb430767217023a4d56803d042df816fe05c0079fb564079f41f88a8fa8b7e05bf817000ba556520d948d9743400341c1a9606a48b7907f46ac807f083fc156343d0541a86b9e2fa064cf051c03fd14f64a91007902ab7a263cab08d45d1ddf253c2ac0b5170735d55e51d8c07a847793516c2668bbf00e9f8fbeaabab55b02668ba858de955715d6ca1d6977e03b3a1dd4bb431ded54d52a7401daaab5d51703aa43a5c0fc404a26aa6a1250a8faba4e5d35af90d0b9c06800683818700c4006b406bd01b180d340d771cc0012a5aa9e9d96202201684748c0c5e280f15c883d62ed0c3f8553e14a7655422aa2151701dd48ef7477b354baaa05468da3584c1e332c3e118d8f0bde466522e18162e53864388238990dc00dca071b038ec0e44072e072d017182412305063b5325286652187018960c470841ad571a346072247232391d0e4893e9477b21b800dc40dc706e5033fd1a16be11038801cc40e30071e072f838e80d000686077ba17184904920906d303668170c0b170583142010c8286425d9791da80c68062c0775a19c1147608e602ac84df50b540b57033c2326d17c553a81dd4c687429001870260e86ca434001b184a7632a5077b27658703c3bde0ba8545b8d0f0741075f83e781e9c9dbf4358235990d000d0a03650e9381b5413070777a2e9866183bf007d5245707d3c150814f60a7f29f394fcca7d654cc4777b52243de553010c38108343912391d1c9486e006e381b981bbe0dea06e5d3e4aa54952eca6740eea529dd4afaa5c9468dea744c1d09ec19960365236594b94868003410d6ac1b151d028e90930742900ca940d9497141ded05ce205881dd91dd4d4936a50a4c1d27df526e6ab8d1a309f4a3bd97c2239ce1def13074365236690d000686068d8342c493a9c868e90930742900ca94703c06ca477b21fd10d0006c6381305d4a843079029ff151810928098f2a3e21d041d7e0f9e0edfa4c49d27503fdf21c1da81d2e04a243f104e18a80054401d272e9ad7c868680068381870260e8d16035801a901b34b9800343012a51a165445055502b5d80880abb0280537683eb151691de485d41210c0b1830e40b1aa0015018a880545343aa29634a8435096a894253b2a27239ada8421cfa266853ed0a05150989fdc154809a85444129d950f83be44fa49d1c10010944845002290a0786a5b501035355060a850861c0983a1b291b2e86cc43400341c1a140d4b0352035588b780a46203ba8b15090206480f73012850aec995a2814324c49f4cff382002128908f808fb8e9d26a858358420d0e448e4743700371c1bbe0dea4e49040042512262c0ad01334423e023ec80ee0eba5334ac1ac210687224723a1b801b8e0ddf06f553dc86aba1ab10d00068203650369c9c041a6975084cc60ad40542053d829fca7ce53eb29f994fbd1f168eef5e0c07bc92c7039ad1cfeb0760e7d08e72343a1870a6741df20ea88eba43af2963583b43bc91ef6bc181f1d08e709ba14ed8a7b84687477923ded0ba9466e0ea88eba52c6d19b82002128916fc0b7f02e001708a71e840802048114008a2045203a421d29a750861c0841a1c891c8e8e4a57d021b801b8e06e6057501480147c0ddf06f50372c1cee8e7a69d9a150814fe258e0735b466c39f54e81131e056812c7039ada3362fd8039f239fd09a809c72507525d29be039ad1cee898f02a114e80a6ee39eaa73886ca43400352e02cc4c1ca72c8564062f8282d22ef4a160bdcd19902fb346750d4c86820358bed6a96781f5a9c3c1ac10d648680068381b28260f466aa6f54e0e167c859e42c1508fa9c01482179763d5ea6fa0f564290381e83d6214805f4100dea6e407f447b7228f9c0f4317c4b1e8a0b44d5045ea97514ccca678898f02a101f88a6a004a243f821da8825a07c169b0215508d7c04a942e9025da97b417b915ae9272435821ac50d648d6644e501a000d040d07068501b280d4c06a206d551ad82b202aec0abc0c5f025121da80fe8c0f00254a259ca67a35bb68cd231ac1a0e530946a701ac8135742820b9cb3dea6720ef642ea5336a99183bdd4a7604cc81510aeb02bb114e831f018780c40530d2995a1da11d9cd25d0ea907f0699224cd10d348d0706cb81f88983d4c89a4ba1df20bdc87e0077ba17d90ba826a8026601b290d98bfd603e021a001a1404a1453f8154809a8410406ab83558090260e6131e054203b501f880bdc85f643652365d0d988d9a43400341c1a14068606950355c0d6006d606dd81a681aac0d0b055552f5993740c8856ba2adc157604a249f8829180952a83b033b2835880ee1932080085ee44cd81338133c080e078da3c79a55c525d0773215085f28b7af431f031e8a5a68680034601aa00a228512455d846c868b0352c0a0885546ba9040042f7218702106872247232391d1c9486e003710371c0dcc06ea06ef8399c1bd40e5f06e584824a556899b02670267826e851ca03c134ab813deaf94053d83b990f0c85d45fb106a1434101a992c7c12890cc8d261293294a31152e054c054d83afc12960fa747d523bbd5f40d1ca04c781508147c0f4e4edfa49c90f6486b04359227280d000d07090ca33fc0d4409aa3815076a294383bdd1deca53ba4c5098f02a15284a3630c7f89ba14728a4fc85ce03fa349883f8546691a0e069a03590363c0da807ac6936b49ad15540ad7455b01289157604a945dd14656357c3e59a4cc526807efaff6c7b5d0179147c3dba155503ca1f7c87e042e902c5e0764175180bd46cd17ae92f8260f040142ea01330a340d19f59370ff588e0088c7038821281121608ef43700216cf8a4279c0a920c4f07f9149110a4219cd02e9056e09f6d3f920a42522345bf148dc0ff407f8074b81f580fc40790a0c90e6b077d03bbe8e7c28dc147405d203d62d6d09fa015b8282182ced1636058e0c052477c358489fe42e402e3c0b9206fc437015a283eb14760a3f607fa290401748a4288f1e478db485ca41c51fea39b0a36051b91e4a90341748a41651fe28e6b48359fe08630501307e003a55064851b028dc8f25481216fe05c01fbf0f076900878283d623db96b6948024b0e1eff48bdd1ca9b010d6d02b71472a0944866445d581758175c079207fd03fa90fe28b7f02e9147b5131e13cc1df505ec4363236390d9086800341034280d800d7b06d51475c1eb4cfd0059f2167915f6058602d3216d918b60c6a6b5f4feea3a50a370318041b5546650336b5f05d2058b93ed82cf43bc81dcd42ae0f500e7703c150ab89ba40228200a2f79212a10cd0415236fd0dc006fc03880ff19209a84fe42cf230da36dc10051c8c8e4a437101b980e3c0dcb10a38b9684c79466925e02f5e099005c211de05eca36c85f683652365d1b348680068381a181a36069a0685a49d9aadaf80c9f4cb0ec2fb4fbd80b3c906ba11f09ab03170a0a854726288683359884e5031ac25d71ac208e30d32177e2f5e46228470046f04b0875ea8c860dd40ddf081722b98250414820ac5041235e426d80aac0a5b4ebe09fea8c084cd51b1eb7df27a70400425124cd50d8c8d8e46c7a1a000d040d07067f81a601a74069c034b145b1122c092a0425812a5a10c88b78efb04004251224dd105c09060206212a510951dfaa2b28fd742e094504a2b49f2f472521b981b961d7a0ef94f960ef95145426401708a29c3f5e3f68a68446f5247a8f97c8ad03e5e15b8814751412881a1da8a28c477303be21eb1147ef07a0b289e22a280d14242e08fd787eba2e7e881c1484a276077c42660f07c3d6410010944d0f845a3817000c60280928828ecc8a226d103688ba187042548b2603b501b291b2e8d9a43400341c0d0c0d7a034d035dc1a1605a102d322d3d0bb8045c0254a103112ec0424278c877c8a0501df10998076a8ed1077a476581330233204a142503442c8de93fce0802861c027f227f910be04212b7305ce129db3c550c38212a43652365d0d000d0706a581ac00d8c069a9f2950ca45bf943910c3813310a050fe84a1d69f2f4723a371c1bd41374a1cf0ecb23c304cd0748140369e2a85ce1d92077ca867343741dec84cc05d3856e058273e56a1b650d19e2b212a43652365d0d000d0706a581ac00d8c069a27ca217380ef884cc8125077a43f5213304a77024aa17850bf6860a17049e2a85ce03be27cbd09988ad20fd4ba3e1fad50ae42e0942be78ac1870a15c85c1109521b291b2e868006838352c0d6006c6034d13e510b9d3c820ef487ea659b0fd682c89419116fc0b7f02e01427122b2b5930723a371c1bd5427a15ae8a1e0a09052109ba46ed82908226c0fe0d0910fe906fc46fda1b801b8e0dbf06f38375e7efc1005a0f62f7a17bc858c058d02fe9a10012e90e4506aa06ad01488535c100108188cff43400343c1a5483ae08028bde4583016088edc1738ae0cdc286b9e2fcf283a213f9160c05822489040145ef2dc286b9e2fcf04ff341a81674858c058d157b83892b9851b8e099706ebc00482e915c1862793e809fe08b47281b21738a05c285d282b01da80ef8b9801bd10829c3fa418c018b65038432c06e01183407ac67ef056e0147e5043059da163823be359104ff248240dfc9593814d503c04ff2f82d136e04dc03912ff90585c2f790df886fe681b9ba583b54f97860b3a83a80721da8a05b40c20bdc85fe05ff85a6929e01df1089d3f9a266a86c646c721b2179d406800341034281aec06ca068b835ec0dbc0daa280ca2edc18bc1dba42d0a16c5d0ac17b9176e0c5e1519817d917fe0bfe0c1fa16a574c80aab1177076a8ddd0400425124cc49fe6932e526da36991b4e8dab434001a080d0c0d47036501a980d204ff54457820bc08e8846a0234814004b3e12a62810943f315b47485fec2259e3a0d3f49089c05d49fcd0ddf437921b801b940dbf039101bf8fe34d6d915d53e660a420b8a1937041ac3726137480bd0bde466521c411c4ccfb643700372815d607220397039684c72331e730205d29f4507104713a1b800dcc0dbf7c1b06c646c721b219f7e06800341034280d3006d1068b8347c783631be094486c6436421a001a140698068f812a508d2662a17bc871047132389d0dc00dca037301bb81c6c0e3b039101cb81cb40dfe02e304824198e89fe427f29a9933ac56e07c5c1fc21316098f044d93e6c3be4317909a494ec6b6c8aeb115a40bf9f21877c85d39f13915a40a3825133dd9131604c604c70263c0990056827b933ddc9e2c840042512227c08a00452039a039bc0e840e9b0f7a839ad4ea2052126b4a282d174e063020490748a7ba04a285edb3dbc5ed43a281d8e12a60944873a03ac04a985db83a5c177404a244a3233299e2e894e02f08e9047430853c129c93d1d09640a9e054f83a1c0ec4078a03e881f681f74079c43ea21de11f56a795026602e1c0a42261a07bd229e80f8c8492181d242f50e1486e02101040144a323f189e7e882604af83b780ee53c921fec040145ef33ccd09a0073903ca01e051dce8f1f43c729e56081433299e4e8cde03a803b781fcc8f4643fb21df94f2a04cc0290cb1d87f901d309e40875965ab096f94a306faa0ef887a053ca89a100fe087f44290c066934208ad23acc12890ed412a69d08856902b502b28159c0e9703b5019919d9006662772a1f580cc8cee349988502827922fd705eda2f697fb823d64251217b91b4c8da7436a21a000d040d0703460351c0d5006ca05db81a981ad406b902fb2bf68969e8b2a430a11e250c2205004513a12fa01b53b8062c84b1e5d9413a285edc502827920bdb5299210010bdc866446d32369d0da8868003410341c0d940bb70353035a80d7205f665a7a2cbd10740836033a05068251217b90cc88bdf27588c0a8225c0bdb6745a18b89d008642454d8369d0da8a4da03410341c176e0d17035301ae49d2a2cbe9d22862e0321236991b4e86d446d521a000d040d070685033fc0d3006b6068b81a980d7206c817eb844b817b687d60251217b97fb80bb717ee02ca90c080aff0283225b822f53a251b548d0a0364044b817b687d605dbcb1e8c1d4e86853d829fe36a41fe00fad2c7a0cc8cb06033301f5a73cc17b90c5c064248bca1b510c080d0755ed05ee658e21468146c0a37028e028e815ac0acb0567936a517be0bfb07d701e819c9e854a2732ce5a85ef32d406654100517bc84d00268813480e720eaf03ca03c190f08844c9079040144a32113009984d534413811f811fc095f076f01dca599539149c8e4e4926f203bcc1d55390a0e680e8a9c8508f70763ce42873781d589bc83b9e9c70877c4200212891d2e4e39423e023e8176e84922e292fee0a92094666fb138500efc0eff0775a3ba90e6c0ef65d060be9408c84df3539ba1120972a8dbf46e3216c40dc00dc726be238681c3e0e2b0715033f80ab20c66057722d180ac40b0a04b322eec2d8538481d2f3792080084a242f7223e81cd4076e03b8010180eb4c8a25d06034a90d2c8d2e66f9a1a001a0e0d0a043301ad80da806ba0597a2cb947168601058b22da863f43a6c0ed84de41df7094666f501df81dfe0eeb477523bd95f4a35b49b894de743a901dc26f2536f09bc8876e9bb14bfb66ea81a000d8c0da605eda1991199648b36645a1b49446cbeaa0eb4afa51ada4dc782512e96897f68680062d035bc0d8c0c7e45eda2f6916d40bba02f084021e1ac25191d6e8ece4c7a3370511be90b20802894642370237c9b5c259a08028946474f839e91cee874842320be946b6808ee42370237c12cc855826d5a26dc23d72dee78104d84648b040144a3219911996067125f8935a1113e0734073781d081d140e9b074f81d481cf48e77439d32d2d0e9085491d060be9408c805b126be09cdc6b6808ee42370237c1054896644db81560781005084515828a813ee8dfb52bb2371c0cfc070e484d0bde4665217981b7e8dc646e5a1b801b8e06e6037e01c081c340e2b071f81ca41cac0e2a072f8392a652411325add32590b624d0e26a6212500a940fae03d0213300802894666a9a2098104e047e047f0257c1dbc0772049da94e5d9943f180e98079107fb03fc80f588ff3783f04a244a3217b90cc8cd1b269101df81df60ef3077f83bad1dd48ee7077b21d501d540774439b015245f4a35b41d2d063d1119608df04b32259c9a508680036302f6d17b4867402f0831f9992e12a60bdc8d76036001b280b4047710bed0400425121991997c8876265d1345a5fdc1d800ef0ccac65fda21d85f5486800685ae8250d680d6f03430366a4f0c21989a12879c4226132f83bc42f791994ccdc079d83d180f480e7603d101d640f020f3e6379a1e6508c84cdd42a502e9c4e4a84cc0adc236fd0dc28dc6437001b881b8e0dee0381038681c3e0e2b0393039581c160dea07150397c168c12090338232a8484c066143031909a65f07748226132c8997c077e077d83bcc1dd48ee7075501cd80a922fa5139bae8301b7e8dc646e5a1b801b8e06e6037e01c081c340e2b071f81ca41cac0e2a072f8392a65841001094486646656211f011f448a252cea84910d2c8c6a033a478483b8132b077fd32b41dec84649953076a02f732499992ee7be17bc8cca42f301df81dd6920905a3019c13e5e0caa05630d7f40cc08aee464f215600c640c1625e70c6a49214c7c4433132400eb04bc7424a4c7f82261320499160eaa039b4b9582002128998fe88fa04a712289471685e2469521a0036241d800ef0c92665fdad7f9146c332998ca0f4603d201e880f380f3e6379a1e651e7e8b870232011c408f086ea437001cb81ccc1209033822b180c740bc64185040165dc13151104c0827076f01dc81d9e8eb643ae21da50a920b870232011c47afaa57808f14c4b43c501f440fb40fba03ea23d3d1ecccb551f57040145ef330ec985684d0026901e501e0c878e43c223c7d97e684640238815c463a4142208028bde457b815f01f960fbf43d4a1ed10fc2cba245c38119008e20997023c24801787c1524128ccc0b42650265c9822096646f3a1b800dd44c1d03fb03d5d1fdee83298328fe747afb2c247bb530581fcc2fa51ead0b8725fba11907418b2b608f107fc07ff03d6d1fd687f265aa07b8a60221ff01ffc0f5b47f5a1fc996701ee20fe8cbfd07f383f981ed68f5657d2cb9688a723fda5fc433fc0d302faa924d4bf603d74b9785ef2332991aed6d20802cbab17bd04004251217b9176e1826462f02f6d0d8c8d8e46c7a1a000d040d07067f81aa81ab406ca068b81a780d580d7b06d701b780d7205f64eda819d90c220c6a030801848165c8b2a4980a2bf80c9888bb42520721508188a4644258a6e879d839d80eb20781079f21dd18de68799479fa9c9508c804cc023882e1c65b436fe08028946420881048114e0454045581d401d4e0749439e23a590a932d4609a004d1026901e501e0c878e43c223c7d08e3043219948fcb07e701fa41f7e87b443f0b2c9d808c863a124006eaa59a8f4a8238cb87822603bdd1dec877e077d83bcc1dfe0eeb477523b9c4e6e854906dfae8318ddc25196b6835b504772259908c2056225bda1bf14aec86e0031d3c0d8200a7bfd3e5e8624031303929741486e604ed26528200a1db00edc0770075ba1d696c38a2301ada07cbd0c4806260391239290dc006e606e7037b80df8071906e58d8182ad4e82a1d360e9f03a90f07c73bc11303d04113075541524170e04640238bc4085c3bd5d8314cb378200210310b0205881655089f039a039bc0e840e8a074d83a7c0ea40e7a473ba1ce90e90874a42a4811c4966aba0c11d9a44ed39bcd6d20234f0583d74133258ecdc285f9e35cf7661093b45d3bb3284c784cd11d54869a42a50341c1b2e34600a18bc018200a2f7915ee057c07dfa1ea50f6887e1451dc76f9f21cb0e85d3c06683322332c0ed40664658aa13181d2e90429626bb28266b0e971f2189070961c93c917b73c171ebe23bcc1dce0eaa7ac5047105c38119023c410010944ca84256821140114c08062576832ed0db48db646dba1b710d0006820683834280d940d6a036a01ae80c848641462f0316a4f0d2b611b4c8da7436a21a000d040d070365035a81af606b906db819790bdc86644339033980c9205a802fb216063bfc17b90cc886424320a18400ce40c5a0953065ea552032ed0cbcc7012389a12890cc884c604c7015a0954e84a82561019c8321419911b4c8da7436a236a90d0006820683834280d8806ca06b501ae40d900ccb02f72199119cc0672032482f590bec8c2602f122cb91654a13d5fb507d60c3d8ea84321412890cc886da46db236dd0db8868003410341c1a140698035b01b281ad40d8f036a01ae80c8486416389b2a35175605d617ad07d60200217b918bc13344a188201c93c28bdf9299051a051b028dc0a380a3a056b02b2c159e0569248a127c094ba4a58447b81cd00ec20eda03b321d65922cc9eb0340032ed19fe069806dba36e91a0e068606c7834bc17b68bda5aeb864a892700bb7075521131e00c227c1cd40e8603a71259c747d28d194908e9a076b83c9c1f940f5a43d0a44b90fd8c9e94363211300d000efa467fca4783eb4a3e86c72363d0d040d0706b501a580d720db7249f865ea51e03a5e4f5c1d581d8e075843ad327a5089849dd139748a28200a2f79197686da46dba1b711b7486800683834280d0c0cff034c01b441b1e06d4035d034bc225c0bdb45ed23f18941684d00268813481cde075603c481e501e348f0643c2264a8176e35d7078fa1e391dce84710266410c83eb127cd94000e8e07ed03b2c1ed487aa64c6221986dee55c61d2e05ee4332219d018fcc9f4443301130462c0b2e4c9501846459d27a43d641ce80eb049650f3d0a9603a101d800fb049671f4d49dd24c8865e83eb03a5c93a08d2f4343036e81976c9dd0cbd05ee42fb216040c222caa0bdc866464e8a1b190d908680068501b281b54067203248d67063f526e8332410010944c992423e023e811f6076c0403810181d968eb76451224dc0a9004cc24d0326c80cbc866464dca1a000d8c0ce617b70d5a032503ae9136c11d744e3013b0fd2c19910db48db7436e21a001a0e0d0a03688363c0da8068a035d02f6d17b4887e246722cb916d4da22197686da46db21a000d040d5a0356029ac0ebc84ec08eba269c136c0a4e1d7549681faf06da46dba1a001a0e06d1928705ee4332232ed0db48db646dba1a000d040d070355035680da2069e03560363c0da80bdb45ed264a8176e0fd643f52bf3c92e08ce62459a2f7c915322aa0a440f7e42a3026d813ee89c60276029a83e441fe0922c868002f7219910d9406d124a4832ed1b6c8db7436e21a081a0e0d0a06b50363c0da806ba05eda64a8176e06742459a31f917be061120228b2e830082ca95fb82cbe0bdcc9434683836dc0cbcc8248feb0d8f036a02f6d3255233a0800afaa1e1aa24e95f520b2f420e40608200215200a8c0a8a248b21a0019fe069806ad01b449248afaa049d21271924c8f9743e12245e48acd8a46c90e7be1df4156f43bb3245d1b6e8d0706c781b5017b68bda4c9512338915322ce0c94197a921e1992120e10320cc885912485a1b290d0006c6036d02f6d19cc197a8e024870436d236d91b6e8dba434001a081a0e0686067f834f80d540d5a036881a780d580d8f036a034bc17b68bda647981e464764219850b4889a118b0226c1e6e073a6def07a0646503eb80fac0fc603d623fd80ed448d623ee02edc91ba8734074d83a7e3c642f791994992a076b03fc88fe886297637056e02b883b580e980cca6467a337a3d543fca3d5c17b90cc8867423c0c8b38573815200a8c0a8a2451122e9917e8f9f07db83d3991141eca0bdc8664433a031f90c2122d6913a05ee6438922bd17be0e970c95019911996067406378c7e82f7217d991568e9791530f774523359d8251217b90cc89429433a025e8754a31fa080084a2423e023e8126e1d52080084a242f72199115340741075f81ef11f168eef4535229ad122e040c42752241c17be0a4e5115093a83322327c0cf40cce02f721991176e0674063f218d00c200c6f42fb22fec90e69276437521b800e440ff305ef22fe922b2e9720e900ece32550ce60cc9094642f7233291976865e464f8192090948a9e054f81e280fa207da07dd01e711ecc8f4f444d921650a8c0a8a07bd2e96c3e3417b9905c0f7a464b017d90ca007c64276014e50e148e16437001b880df80e468f05040145ef320bd09a004d1026901ce41d5e0794078321e050f08889b241a027dd0df88dfa437001b88829a8e0602ac324582f72151815140f0b5d2d8f0e876b4825939aa26d81c1e8708437001b880e440dfa08ac92eca41187a0a3cb85ee87f902f791994c806464781d481d4e077007db83d7d1eec889b032503e290a8c09b602ab014b91c1e8708437001b881bce0dd609ba049d024ec0fef63be0fe787e311f148fb847ef07f98226c0fac47f7473bb1e140e90864902f7217d90c20609a0bdcc7f3032485f6a3c287f082f721840304c478b8f2d0546054511f7c8fce47e442f721ef174b63e2e0bdc873e5d2d8e7fa3cb217b90c2005f6464b07c182f723ae974b61d7a0802894644538115011540750039e239ed113608ee4375237590dc006e2070501c881c0c11590d24a2b6815be0a2e427d05088200a25190adc0571057391eb1113e04540455039a81d0c0750073da226c8f2c85ee431a018400a3085f64705a32580dc4268e47231159a3d547999b01137485ef233290c540c5703d721ee51136137446f3a1bd131e686e0037101c081c16101744fb0a2f844d91e489ba418400cc88ce60339060e063f4379d1bd4b60203700371c6be43d2a8f0a1d220eb4c7851d9d0400441781058503c53fc2004be5cce64341c0da831fa22b275ee0c2031fa0a381e82184c2caa0bc225fe0bb812e2266aba5a03632363d0d000d070365036dc74c261e249b6940a5faf0c6a05870b6f823882e1c81f505620b3893e616b70bc6065505ca82a508ad08ec207a042908ec915f4a1eb2080086301f5431d4012ec040c421201e81080285211d991002c3e5e118c0250acb19084227fa15fc045c7d6b0eba42a9407784330226c50be1d623a761a5a0ef4873603aa03aa81dce0ef31f72c04184cb401893b20664a39ea18843d0410010bdc8664638091c4d15940ace0543829f8150c0541039d01d600ee8c6ee1e0ba4fdc17b6a54e43400351c0d500daf09972369d0da88682068381a780d4c0db70665833980ce82560032e21400194e8a0b48bca2f7c083413660cc8c70705edb1c2d0d000da6036d0dc2c321419910d940ce6098f256e836321b210d000d0a0365036a92b741998332410050942940046efa1bc9160c06e006e5036fc1c4c082a458d059ea3789334851b814703cc41a610d000da682af05c04ac5040144a32be4c22b28fdf43912391d1c9486e006e381b980dd40dea06e5811e911ec88de023812208200a47b45ef426ac0c5c09ef463fa286c28243a681dae112e43632363d0d928680068381a1819fe06ae06b38d7cd2db44fa5aae417b918d60a1f050f017d913560504494089ef834c21a0235842adc138e46b04340033fc0d540d5a02911052d0d448d0703593ed683583ed68665219c418be0670463fa32ac0c6833ee4a76c2260b9cc22614be469e42e0101087c863ee5129e101047ebd15348cc2468d47ebb1a2516fc0b7f07efa3fbc0ba432a5505fb17011b7ec365037001baa280d1a198cee8fef45bf8f90c7dca253b807104a243d523f598b2a8b7f0997215707c863ee509988e9690952877a42e70259dfec518a88cd4253b2020a2df816fe0fdf5937114f511ecc00402ea01189fe7cf90d16fc0b7f07efa3d5d8528c10404b38174a16b416c48c8e0fe703f5217108ca40f56608203dad08e2462a023d21ba90dc00722806f04a24503119241decbe4361b2911fd12ec09478937089a02ea330c85c383fd88bb0be4361b2918848c5807aa61ff813500aa44104214a260641ed48967048311479881c86ea49f8a1b8019fe91704340027180d4027be8c5444f1229d0866193321a810d42868003410351c0d4c45bc0f5904a245030119088fe897604a381570122c46026307a2198417eb2666118236fd119606e0037523b384a32be80229cbf3019620420c1bac89664371015600df40e06224ec54284a3317c110cc114e596201ba91bac86ec44b321b800dc40dca02ac037fc0e5c0def037d0381a2edcc999846086a244658341c4766b1d2035901ba91bac86ec456ba1b800dc40dca02a88379c1bfe072e06f781be80e640e1e0904c569a2dc2219864cc86a04350a1a000d040d470353116f08b74c5c003bd29c95110e088f06dfa37190dc00dc70375037cc0e0407006bdd20bf444d036fd240114f609a841047fbb0eea444d07aa97d0045396b9e06ea46eb2375d0dd886e003710371c1b940de7037c037d81bfe0e0a0397039981bb60def037d038180e6406f10389038782412457c02809164c15dc8ab622ca83ba96b9a1eaa0aa441453f4f0bde42b61163121063267603c11528775410051994877a43d5304101ed4981921a6214615712881a031d0217c0ce0893b42ad048884a32332908c8403703bd315a50ad8055902ac019c112cc847005e508a8c8ad623cd431d239f831c01951e0ac2bb9765c8ab604d3915841ed489c70992ba6c8200a2519199485620563025990ce08bbb0633019e109748c9a75c30ae602ba02b6815be0a8f0545815288a381df20b8235f351efa8c6a08203bad3086434c428c22c680c7222931675040145ef228590a10863282eb453503bd217046bc6b5f344330f844229c3bde0b220b8a229283ba924ecbee5444501124417e8b7f06dfa3bdd0dc044e306f981c09af74135082080eeb628f03bdd16fe3fe3265d102e6089b5e49f21b03d416fc0b7f02e003fcc87e8c4f003f083f7d1fde07c043e523f5986ca44f52280814051bfe870043700371c0ba4071006e30391c417ec99e09448a060232049d988fe847944330251c0ab808cb2118110b84f9c1ba90dc00dbf105f817499375119d89d60f8f03e71139c3e4d13701f1407be07bfb138c0a048501624ca73686ffa1c010dc00dc7037503718417e40ba86ca44c60280a37fd0e0086e006e381ba81b8c44ce105f840b824e841e11ead07a961122135082084294493a2241810cd0f6a080284a245ef2281888fe897604a381570122c449d457b015f00fd2041002fd03efd08c844ae023ca23d96bc808cb0433111143da42519199486ea46eb21b800dc40de706ff81cb80e2c09664281216b908e20bbb11cfa18e8338512201fce4493224721ba90dc00dbf0391082fc2106e07a118c185c42308cafd1114cb1a08f288f65af20232c10cc44451ed74484081729cd86aec82fe888893f1467fa1a000d60e9b6094484a9448302a9888dc440e426b026b8253c09f2435021a850d0006820a148345c0d38c73227e2843a067fa1a001a2c0d37045f4450825123f780fd48f7e43e421f7886ca43ff450301190889e93f1421d033fd0d000d16069b81ac0117c3a6d0254a2418154c0bba097104a262152259c0952855c048b1111008f288cb0c0cb08c20acc1ba90dc00dff028122868885c09f3435021a891a8cc23043400341c1a14068c06ad01ac81a5c08da456ba12691396a13209ac09ae094f02a9c93941289128c8bde466530554880686ea43700379c1bfe07220397025990a0489760254a2418154c440e44d3814310c640c6605fd219c10c720bca032a248784f9a1a850d448d4643410341c1a1406ac0359034b85638293a128c8479539b011c08bac14050f548dff426a10410852886e0048301ba887b48866205d42b121dc03f780fd48fd647bf21f210fbc43d503d5213508208429447b52241887b4886609f8a40b919fe86ea434001b800d40414d44e32f948200227cd822286a061990d468200a2f7908c8415660aa828590c140c6621e321078639684e1446f01be967b08ece128c8cca48172cb100dd489664370011c01c14072e2102819c11ed4863a0a31434261d201f841fbe8fef03e021f2908c843ae02e93278844501124417eb2c646dfa1b80840a06ea03db2237c23cc2f79873cc37b07c501ef887343dfe17bc8f8f03e701f2508c8415660aa828590c58060a21c7a22280892418a2082b2c684a322f795cc232c417d00c9e182b08966484182fe90b9c06ea4238016306b7686e0059d218d01c5e0b5616f5040145ef30d745cc24372457b02bdc0b388cbf1675094659620259908e04205023d21ba90dc00dbf06fb038ec0e4405d2858d0698434d21a001a0e06a006830702927e2c9960802888a022490d2c658c882a4238036fd0dc286e0037101ba81bee0e0b11d990d30840a3dae85ecae26128c8bde42fc03efd82ac84e160c5037cd82a48ece0800c2f44433022280892432b43d4a1ef91f1ec15c608210a510d408d466088a24180d000d0a045b033fc1a5c040c448b849a8200a1289658c882a44bb036fd0dc286e0037101ba81bee0e0b217eb05710d4086a14351235190d0006820683834280d30069c035601ac81a5c04a9541d8155015aec30503e021f2909a809060527214c424d411c085ee0479422b012e1120c0f77607907b083d323d2d1eae8470217b908147a54e61d0a30863909e5040145ef23e5985d68af6057b81f855cc205d20b3942e402e910ad185280f5647af90a907abd0b701eac8f5f07abab9845f4035cf02e9326782aa103c80ba442cf07efa3fbc0f6cb26e047b211e908c408df023732c6973090b290dc006ea08173d3c86df837d81c760722215f8cb3964ce058c058d03dad09e5054208028bde466521918191c0bf307bb3054109e48431042f85cc87c503dfd85481f02128c84aa04b38b08083e0420d6110909a885460f8f03e701f290f92b26e205d4279047b21ba91bae86e006e3836fc0e440712214ab0a500f520f5647afb26783df427b82002154809a84104214290571822286a04350b08c10d00068203460345c2344236a27e2843a067fa34190d000d07068b0352c0d48045e26110f8a19338f7f8200a231c08c00fe707ab23dfd1fbe8fbf208203dad08e21274596aa1ba916344fea10cc088a2130a1158118e0f5643e4a3dfd8209044684ae07e103e523d5d417ec15c46dfb08c10dc008cb65b304a2612103e3c1eee87a6505fa154882b88dbf435021a890dc00680068381ba80d3006b21af2012a515ae8abb0f630bde611ba1ba90dc00dbf06fb03828417e85fa2112213ca08a411e56bc808cb21181057013e489c71e9504a24350235190d000d0a034c034e81a5c04a960c622458179e12720f5287be608207b48200a2f79648ac15e438123819111406e00371036fc0ddc0e3b0388882fd124e0af6057b82be8166e8cbe0b990fde03f523f591efc87c843ef0231c84088aa781e50bde466523da9303235e44375237590dc006e2070501c880e5c0732028c218e40c740bfa4338232681776c58e080289a720e0907a80fd4c1720f5541d620f01001008f48f5643e4a3dfd1fbe847120820f6b85ef237591bae86e206e381be80e2404e046258183059f4100509448866020f027cd137e86a04351237cd0d000d07037001a600d640dbf0254a82fd0f5287be47c7a1570fd3c1289118c0fd760ce906c510cc09f34350235190d000d0a034c034b80952849c44bd40d98200a2f7911ec86ea46eb2375d0dc006e206e381c880df40e06038904bb50c1404e1440f02118167c8ff621070bcf20cd106043fa4100509448866020f027cd0d408680034c034e80952c18a023ca232c1f2c855c048b097f85ef21ba91bac86e00371036fc0df420bf42fc04e18200a2f7911ec8dd6437101be81c0c12ed430501385108c0b177e5304e145fd22119ae243f591efc87c84463904101ed498191af221ba91bac86e00371037d81c1406fa208a21461137e8639040d04f28463047a447b427c913e684d464a309c713e50b8724eb05c03a73411544a321c0963a486e002381fbe851f10535240049d2128c8de72417040044f9288900a68a3fc0425bf08835821ac50d64868003410341c19fe0d47035501a980d5806a202002135013dea21d04f9a1031105c0416203ba281d148c89c70a0104004332213500aa40ad7435821ac50d64868003410341c19fe06a6035601a8813e6a21d0206220b8082c052a4339050682e085029af9c1190284411c55c4c219808ac04d402a9027cd0d40930c0d430946423209cd90dd491e94370012a88b8411c11d9c2adc138e4ca209980b870290be678983a15086e0c8d9a494b93f19feb8b7a9d9d8bda9d01a35bd4398d8a60b82043e6cc935e41ed509c7055b9272834d2c0011a0e0d0627e309464391239191c8ec03557d021b800dc40dc7046f02ba80e20071806f5023bd0b3888c705ab8b1d44b34128981a084bc0254a1a696b968d070495034198075032d6b36066443590363d3f5c19910d6006c64fd70946591d89c5112cc93740370100111cac0aeb4ca90bde46652ebad66968ddf46f327b99163606e0037302fe90e5c0e5b064d191ca054215d83f688de7437b21b800dcc0e5603983ee885ef29910665433293496bee7374b040145ef2bfbc764884a142502379d0de89b93424881b800dc40bee041521bf01bee0421260b0fae115a046648102861c204103fd81fe60fd7431101e8180163b245d99027f97dfe6e4e17144f2a080084a2603e2114008a501760f2013310a0501daa03b4420cce6c135052744cd080e68ff680e33fc044b3c0189af983fcc080287a060058ecc83e5e04a14250227f90842fada128c8b8708a72fe6d095408c7802505ee4603058197c2840189972369d0d0406a6062f82aa8505c1fc1809a8b8704a321eb11f5c04640817300490954fe6e0f5887f447d70f8446be63b250f413e110fe90b8724e72fda165504a244bf14a392609d3984a3216448076403842560ff6877dc251912ae3fda0ef1402d0ef910836f753a34080104014391239290dc006e603880372c26ac1672128c84cc1feca12a812ce40182010815288046401b0f590b8a0fe105207c4d1f0002a5100650fec87ae42e201480118d004a7e0afb52094493310254af7d80f22054a800708f646eba371c0de204a1425021245d7ac10050a423b320f9781285094095b8655d08c730a50fd75ffea7c001fe60fc61f6d07f487f98ffc40fe088c705c503fd81f8c3ff207b7228f864dc23da1576fb5a0fe088c705c503fd81f8c326e1feb023d909428521024301e8114fe1f060dc0387e1b4c8da7434001a081a8e06a602803a0b8ce484a2851f127483a603b581fe4ff02240038be1bbe86f24370037281b7e0722071332678200a251928283fc9041524591933c36fd60d606e006ed0377c091012861b7e907b437031fe87d701005128c8bde42660fe8d15ec0af7057d01f797f4e059c438821c497e5086e006e382b981bce0e3b06eb811e912cc8987048f8b9685c5017101f7e9f000fc33f045fca0fd78687a1a250d000d07036501b50a18c25190dd48dd743700371c1bce06f1282d0ff31f848fe3c1fec3ed50f4109e71aae2fd5516360599058b816380b303f6c02a50100517bca2b41f9402fe9181e0c0b0a0f2100110563f084425010980fe0baed4231040e85efa08f6451f0fdbd14fefa7a0f6087c046371426820023f9d1fdebf594415811887e10884a02a50fca0284c8c6e07bb228f811eca32146ebaebd51b8e647a0802beb604152fc286dfc1005128c8bde46652fcc50a7822b41f940fcc91714059c460702c187d6c04a046efa1bc50dc00dc706df81ba01bce0df6071d8375c10548966484d2236c147c0432461702fe909e08c8e69ab0fe760293f217daf0710438921b801b8e0dbf06f38375df134eb8c47b425190e208e264370037281bce06f2282d040045ef233290c8c0c8e07f3a2e287e18882b05830fc210b38b3870213038991ebe8dca1f4f01bc81f14854a4ca33eb6195aa152891947c01f82c10010818919e10ff3ee40fe90ff307fb0152845683efd1faf04a0426f3eb69f7301fc117bc8b8a1f7b041ac3332167a128c8710438923899282886e006e38372828060de706eb81bc811de93c512cd2ffb19951ad6198f1f007d8f3ec976850fc603c881005128cbeda423f023f80ee407665112849e87eba3fd8162e054a66970aaa15af05485fed3ec71faf040144152cb190dc2847005e399f28200a2f790b200b1f23b708661aae25d09f3a8fb0d10cc355c50b507910200a25197d7088a7022a01cd91d2c84cc02e20d874477c3eb81fecfaca0922ea020c84a4ae4af78da683be213307d380fc60200afa580fe885c412620e9ed5ee412892662106d4318012a51b4c85dc045d01a00643692be643204d413df040144a3211f811fc07695f25049e8573014807c98040043d021fd10f58b55c4a05041b50c600da646d3a1a000d040d7606bd816846c0a040c42120100557b88b1703882389959ec86e006e5036fc0de4082a448584a18ab883eb808028bde5f2ea13400e720eaf0773a3c7d0a90052102660171025d886fc46fda1bf90dc00dc706e50379c1bae06f220e9040144a32f94d08a80736474b21484099805c41b0e847a829083f180ef8854802660f9305fbc1fd20ed29bea49ff2bdc85ef22fdc0ee40eff47f7a1485d31c12507bea85ce05cf8f81d13ce0ff61f13aeba41fe6079107f903f5d1f5c0549062783f1859ba2d2a43a6056e008028521076b02e285a522c131695ae609d1cbe2384a3223d95eea5d521fe6079102a48f8757bc60c4f7c37074c1f0d03e99f0ac3f1858280fae076b01485b4d4e7601f8c0ed61d1f8fd7867fa342d0d0006867747072206ff0100517bc84fe56b089fe9f0107a09e1084a284bb8a0dc45fc740867fce9390a843a6b5d1e21a001a0e0d0b4363036980d340d8b034328bb89e40d6692b10f6952792133105eda2f6928143dab1ed603fcc7b503d2744f383b580a423de25ef18313deedcbdf8747c1d3074723ddb444d8f7650f1407d17b9507de078d3dca8200a2f790f223dca457b02bdc1f7e87e145c382ce90e24ae6146e38265c118e468674723dbf47dd03ead1f4c8549044d8313c71daabdb1ed887c69ed803f780fd48fd642a48dc283e5e3db544330d5c9d9c4d73c5f9e2bba03e4214f920e4226c189e373516103a5889f124db97d5094c97a1af26a094485e11e9904a99eb08f6707b3a3d26073b01e610eb207817a9f05217b23040145ef22bd815ee057c03a303b280fa20fcb07dfaf5b83d4c1eb108028bde5ebf2134009a204d203c723c6936d00c4f02a48119013f69af646fda15c41b8e0dd724ed0ed67af71a494d1f3c171dd5040145ef2f58915ec0af702be01d181e2c07d107e583efd7adc3c171de704941eb081f790a40046405c50f58d2b840c4f059d2af31df6cf49879dc1d31ea7cf5795f54bba019ff3d0d79530bde423c21ba91bae86e006e3838bc0e440dfb0f97813f931da8619061b0b7a82903d4d9e763bb682f72f0800f203ce845ef8f4ec3be42f7919948c8b032303f9d1fde8f764c0a045395f9e113c2c9b12741ed73d395d2d24719e9103fcc1f5c3d111e93a279c1fe4f4ba0944894704b38be59cc0491c53070ac201cff8e8e86d42853c483907a05d2721a000d8c3a4b17b706645e86abea919fe86814685ae8250d000682034301b181b4c06d206cd02f690c84b460476d08661aae0d5c87a0cb02a18bb82f6d17b4a5325ab024f4836a43fcc78640f3f43cf21e901e7c87a2105fa222808920dbf46e32372d0dc00dc7037301ba81be6070206f501c001c9413741af72420c151e996678460bdb436328731d12c17b977723cb812a721a0019fe06ca02fb2f2e879a80efb077f81df81dec877458c2aef4010cc077a529e32a59d1e01e901e7c8f4603d103cfd170e3cbe1d1eaf2f110cc20bf5cf7a36fd1b8c8c6b03700371c0f3286ea06f504dd139b4f2685f54934a747a85d2754507785d1e079c84f38f2350fb40fba03bc21f510a92046417d28f2b01f568b87794d0866044d83e997934307848cfa54e82f72d6d008f08471046f03d99791ebc9a0320a94c818d635ac17b7040046d321b512d28868006838100810ec06ca035c84559cf7c3e99189e61d678bc0bdb45ed22ed8784a3c701299236990da886800683833fc0d30241c434b014f078f48efb5d1dba399e3ba1df17476f0ca7876ba3b077f83bd91deeb5b41d06114e85ef233290c520c56066f03f990fec846405c382d7d1c568716437001b881b7e0de706eb09cdd2a5417b90d8c8d8f43642eba40d000d070685033fc0d9406b906d5017d90c828611063583fcc787e8ffe077da1fc91fd687b856d08f0d408c80b87023883f69113635b408f13c315e1a01524786a07f047fb0d6d074182fa508a7185797d50b2e84330934811363f5e1dfe0ef6477ba3bad0a923a0c1b8509cd93e5e35b452daa21985974199174b48f5a0944bbb444a3aff783c83c1791183c1c911807ed0174eec92094484a942343b6382ea30769aaf3bf582663b1b84a3233290ad8055802ac825990ce08bca19f7040146df83828105489da0a330702470321b800dc4072206fd07cbc4ff41005128c847e047f03b3d1d6c876943ae213300a402736518e893b876b01d31df94133080943eb81fe4efba0998052068a70fc677c908f646eb21b880e2c0b5e42d7218b0176c18380c8507911de68ef2817bcbbd342a4014841fec07ac43e0a3fcc136c04cc08cc84bb113ee8c2e3e210ff603d02ef150cc8b5f35d130cff9ddc8ef280a94ef260898eb8277848a7f1de183fd81faebaed0fe123df47ed0ff603d023fcc0a4207ac43f821fd1099835b4229d06645d748e9691f04ee7d774a04a24332219d00c848da746d5236ad30f68682068501a181a2e06c803480bf75db1c1289128eee861b4c0d9a286314294340254e85eda60e00d8c8d8e46c7a1b210d92bae90321219050d0006820683834280d0c0cff034601a600d540d5a06af01b280da20d17034901a700d3c06ac035101ab81a3e0d671a300ed3c4adc04004251217b90cc88ccb062d019c819d40c6f4309018404afa3b620254aed8d08cc097b04bb8103115aebb54453d029180a52882f4af33b450801040042512251c097088ae02062136076a63b56056ba14a8282a2afa15943b5102911dd382002212d449c9e3d14f4291a080084a25da481031090884b428410400420101064768011d208e8b5b011d50520654b08661aae285982002103111b4882e020c88eb8320a50c546647cbcdbd49cdd1b9686e6072507cbcae0cec307afc377d6b64bfd23e5e7f1a75d4190a19948508428622bb90a048c6631cb06c84685036a8e9cc88c05fea2ff402502128508028946448f812442b708a9617bc8cca462b83f990fec87b942320453908e206ea58e901b80142c8e0a02b632ca85ef233291916064607f3a3dd91fde9a454232011c44e6cb1d203752375d0dc00dc7070501cb00cc28ade02b90146513ec143208028946447b241ec0dd4882a43700242cfdf42e281fe6ea8e2b7098da68c019060d8c86c84340034280d940daa28630dd74842059c821084e18433022680f40b55b5b3203f780c38a1561316056a099a21a610d348680068381a800d8c0da606830365c7540861c0320a19092862132e031a0d180757688661d4583cf91e7e879843cca2e1c08c837124e4b3aaa079f23f981fbe8f6b5d45a28f808e223fc03f5249d10dd486e0038a038bc0b440b172e2f3aa703d02ea207ebc2e281fe6ea920c2429ba1fec07ac429032789b8586649d4301e81260e0641432124cb868c03a8b443308ff00fe0840147b723f5d0fe887ac451f02e284954a4c41ae7935682f7227cd48d64e9647f6a3fc4909193b2863069a51c613078370037281cb4c142123ecb1a15160a8f03e4ae9d87bfc1c410e24ae6143700371db73ce9390d0006b01d35a341c0d3435b80251212a50ab80aa715af0d0606cbba4c826a0154815ae8ab7062f931c855525a082a4013317ef417b90cc8867203248456c63f4276ced8c32588f0436a925e2626a0f40852103c883b581f8c07f043fa2dc281714d70e27e04c1e19fe06ca0983ba3c82a10dc19483893f1494c130782a104c1d0d9486800358283985cfba1b82e735729bd107f49b851f2f83cf24fc5aadcbea9ab04dcd47ef41e501f9607a247ed21485b95c212823642aa818be3a28126d0a14949b6aa33034726e010d0406de307f13e2424ca2218340254d83632363d0d90868006838342819fe0696068f84f89c6b4d905425492985f5504a2433222ee924b42d1d090c1c091c0c86e00371036fc0e440dfa139bad6597d29374851ba58f890189f78332233fd0d0006c606d30da205edc10010bdc857802bc8b2a958802f79189e0624031303f6c0ecc07de07ef03c681f4c0e8f07eb21fa917f485216e1538ad429e015a4159405420543815000a7c397c05eda2f6973a0861c0320a36990da8989a03400341c0d6c06b91ceb81e81189e3f5e080085ee45972d98472fa880e05f38b1687f98e7303d042c5c170cb02e7384899a03c503c5c0f280f2f1cbe83c690ba41b685601074c07d701484734a39a8076b0e6e41fbc0fda736539b51cd921e581f9ee5f61e4c07e41cbe8fda87ebae6b82b702737735707e203c80d905ab9456e05826269d50b90aef078b0e5f43ef41644113639971ccfa3f2c0fd2e3aa733487ce47c52ae900ba4b22a1fe4397f42e92c138200a2519104e08fe047f8257c0ee40ebe475da2f790ba40caf1a008692c34bc251d14ed06e146e321b881b8e0e0b0380357382e928589cbf04a297eb285c84a3b0039b20a53182f721b191b1e86c843400341c1a1406980354035d80d8006ca035c81b401b5406414320218700bfc396645f30d984623410010bdcb93444cd01338133c0738075701e201e2c0f26079501e580f0087864785214441e0e8abf0276014787282a73746dfa37190dc00dc7037e038681bd40e5f027e24dd024120aee4557014b17e4c33296af8b586037e237ed26e806e006e381c280e5c070e09048bed9ac6c10050bdc8bde5b20817d918340c1e060f8e2cc71a08ff31c89a13400e720eaf03c501e500f029b68078fa4bb10a4205c4037e237ed0dc00dc706f38375c26e81274023d24df03c241005128cb8e61c82223f80900075943b4a55dc1d7c85d2065782c5c57b89fbf0b9938f503ce01e901e7607a203cd23cd91e7e85d206578a15857b8ab0207132564d826c1484113637351c7621f440f8c8fab55ed817495ee4e3a51f9605d25787372b1bd10bf583e041005128c8412045381150096004b10753839d91d2c874042908226c0b8805d20ceb8478820021289503e28524475aa068254c1f781fbc0fdb078d03e980ecc0fda074789d011efc87c847eb21484195e0bde5c5aa9cdd1b7e8dc646e5a1b801b8e06e6072b0397c1c94120949df2fd40ab687ea82512e2bd0bc23003095305b64bc685a09af08da1c6dee37a907ebae2511334078a078b81e501e560f2f1b830de7d0f029b681be6a363d1a0e0696024e2df7c0ba405490627ab009c28a18700c828c7e428d028d80a380a3a1c4121ce01d5c0788078b03c981e5407961bd7abe5dc024e1d470fe37cd6f3f0aef074581d900fa007e403f303f3c1e74af97099a8fbe8200217b90d8c8d8f43400341c0d180d76036001a580938b7bd1c2ca2bbc0af2057a074581d900fa007e403f303f3c1e748f675ac982dbc22b2b75b0fc104005bcfa31780b400b6f42dc210a80bc2dc72708a87e21c260df340f20de7e0d8c8680036501e402272379f5b7a8c7e84a32332970468a9e054f83a1c0ec4078803e801f440fb40fba1b830de7d0f38b7cd444d815241b1e8d07034b01271091237df03e3232bc0a74870a470b21b800dc406fc0370839195dd4df3d13ce0521044d81f89c0ec1711bdd417b970068738075703c581e4c0f2a03cb017c417ce2da21c078df346f443c7a1b1e8d070368031180c828c7e451b81e09322a13740ce60317878dcde7d0b6237cd43632363d0d000d07067f81a600d2c093a424e21224584037df07f903f180a9237ef07f9b7e184a322f79199485e60323032380cd82c8a55ca23959095406e0071d81c80d2641d301dacdf76122c09176e3915b8134e8b0740800b7d4424502458081889071eef04a25b8e212a5122e09061eef37af1bdd87a085eda2f690bc214294340034a80938b55d434ca34d96d2e06820685034680d8206bc6dbd04004427b66383f137068200a2c5c0ba42bdc596a0cb390e2089970370093106dbe23da080085ee44cd813380f00851c13dd06a04351235190d000d07068501a61b12c15240a42089b5f67040145ef2dc186ec6378f4268013440f029b68078fa1524189e05d202908af713c4a27de0bdc8bde5bb123a1c0ec407d103ed03ee80f388fab42a48313c0ba40521044d8171057b8871047132389d57b606e006e501b981b7e0df60391039681bfc2d6504ff213f93f8c0f4f451b84cb90c8085fe0dc02306813cc8bfa52622305cb18cdc443324dd810a421e821f8c372b076b01e81189edd520e448e4743700371c0dd40dea09ba12748200a2519113637351ba3a229c08a80750074b217100ba40b17196a047885ef233296e5886290315031580fec85c402e902c5c26e613d9560e23f9908e20bbf03dca60885ed42f7919948c8b032303fbd0a9205d203312665d5ee41525b4d42519199485d802ed03a781db607fc07ff033681fd687a256d08ac400ba4089b5aa10400425121b191b1e86800683833fc0d30069609bf840c889db5e49b8221b190d0006ca089c831f90ce4197a1c94afa043730372d39bcdb896de0972a17b68bda45df8db506dfa355d4c3c8d2a833221a69451a8d07033d0365db71c1b694398d88e0cc88d8f4683836dc0ce461e20a3836e249eb81b291b2e86800683834a80d34d5761b7e0dd704152118047b444e465dc279c0a3813076ab704603e290400433224cd40b40067405b7a1901109e0a36051d08d78251219915f5a097a02f0812710d2c8d0703590363c17b68bb70675819d015ae8c7e428d028d8146e051c051d018706d322c20076b03fc80e980ff61b56a1e280fa2079c47a7a3d991f568fa6444d8152408e2653608028bde43c88da8915ec0af7079da57080fbc8fbf576e87a996d00b3740f40b69a07eb21fa90f548b874b012fb30fe90fdb42e92c1c8200217b90cc88698434ca1a000d040d2a0363035b809388bdb421501629183c067418fd04005b33a1a610d348680068381a441a540d5706b781b181a0c093a424e2d98417b6942d1b380d904165e8b2e420e010a8206410010bdc899b04cf810100cc8890a467583398527cd8a46cc207906cbb051c6bc504a244bb88d78200217b90af00579165705ee43322d904165e8b2e463f2180427f284004363236391b1e868003410341c19fe0d6a034b024e95f52041c0b0305ee5b2082cbd165cb63f430882da9b19c30fc18769f2a0bdc86644597a2cb90c223633467b031bd0da28680069501b19aaec10010bdc8bda52e508e2d0d8c85f6421501a0015fe4b020d7286ba4683834281b1e0d2e6bb10db746dd2341c0d0c0d8f0697b5d88842abdc8200a961c322a1eff437e237e91bf686e003710371c1b7e0dcf06f781c686c0c082a42370276811dc9a3c08eba28388b8426dd1d8c1001082c0418169f0dea4c8aa371c1c8e45660d00c01a128c855604db02bb909f88562028a0c9144b3482fd4634a15a47f8d78e0df80dc6072384564fe348ecd08c82736023801408658c92ed42ac0c9150c641386147cc91a0b8206226ab90da6436a236a90d000d07068501a600d2c06c81aae8bda97d5355d831108ff1809c27ac0874045e141504fe57f009fe86dfabe786e34420c0ba8d70e0d30869a43400341c1a540d0609f8893a82c60b3a99370453926e8899706f52b9841b8e0dc6338d0c7f46d32d66c36a41289128ec0564d08bfca08e268f20dd4991a437001c88f97c105845fc17b91f8e112e497c05f682512346c0d8c9ff2094486ca46cba1a001a0e0d1b035801a6850a48ad744bd84a991140400830805f683400341c19fe13f1601d1dbf5aada1ac144988ff222b291d93f77040145ef21cb92b02397e1994aaf1464d819c10ac20aee452b05398200a2f791bce8dea43700371c0df80dc607238aed84ff42f7913fc84fe49e1226ec13bc476a0a048dc646e3870082808a2e9aaf01fe00ba40fd752a72c5dc0d0006ca183c21b511b5498384683834280d2c06c805ed21df16aba85404a6304944a732732094509e718c2a17380fac079003fc0c90c1fe4079119eb214f00a840a7f053d8d3393e00077c47d70d4ec7cb424f90942891f024889c95111e32c646dfa1b91155c06e006e50383c1c1c768e0e983517076b03f180f82b52042bb015b83f688de7437a21b800dc40726072b0385817bc8c770249032bc14eeb0484663230b80c9c18a217bc8bf347590ff60249032bc0fe88ff31160024f9090c321663f90ed60200a2f7969bab4e71a7ba2bdc15f40fce03f48251909240caf1a6aa38ed0e3c8e3e437001b880dcc0ddf072b01bd01cbc0e17049f24824090c066144b32295c0ac0c0ea195e34eb1a07ad17d0b8c8e36471d21b801b940ddf037204eec93c42f7919948c8e1a2f8fef82bb015b83f688de7437a21b800dc40e56070b01c79a6d41ef81f140f876813040145ef2d34d15ee0afa0249032bc2e641248195e303a58bfa295c330c128968e893c90998812a512ec077c47d701d301dac04cc1a4e03f180f82b42b1a5c81f250fd48fe61a4f8c2243fa43e5969440fdb0249032bc6112301f025023f591bbe86f04ea3217840dc006e2064d817b163d28def05db0231c155c04860975349f03fa23fcd844c17840bd88c5f67f9089a1a45a1005128c8bde457b02bdc1f7e87be45c5016710e208e264370037281bce06f244ff0bde46652d1dd1916064607f3a1f391f1492e345c508a18092004a046efa37990dc006e606f38396c63fa426a1fe6303c19178f7782512199168aa04a9434c21a650d34868003410341c0d8c0da606c50365c0c8286424a188a330a3cc9cd96374146227dc17ba09240b1702e6238ed0e3c86e003710377c0dc213bb4ca3097607d73451893b22e2993743b580ef8874c1a1003f18685607ac45ef23329099805201a1da18a418ae0fe647c3a11900aac342d050b2994527b8381a0f828cca42ab0d0b44c6a12090338819c14ca286f146e381c381f2c856115dd301f42490f9685ef233291916064605f981f391f14b13a182401248603e9946681c04cc044d0d0581fe63419181e0f4b82900c0f0654a3dfe1fce8f5f47c52119017140520114308f683fb34098200a2f7915ec0af719eb87a9981e01f011eee8caf058b8cd400924322e6697070a470b21b800dc40e56646505ee4332219091b4c8da7436a21a000d040d070673033fc1aec06c003650366c0d4406b902d00cf980bec8c6a058705b68200217b967be860404d781659161e1032080084f8460522bfc0b24040c42140b6e83710dd699c38fbf8200212890bdc866449eb84fec649404a944bb01eb1674033a919c28332c66a205ec44bf0178445c28d07068301a880d720d8706cb81b641b6e09f344f928bd50c2809ce04e5013980818883a026b041a41efc877a474781d981f4c07c8454731c88ecb08b710800a4704340033fc1aec05a119a8b3738200a2f7966708af6057b81d181d9407d119c5293183b2c07e159b48c9640a4005c40779a1ed10998089a0238893082ce43efd670a0ef342900226976ec1001094485ee59a8817b112f4097e19298c93845c289f344f9212691a0e08370683034981b2e8d620bd8b187462f0341c495e86a204f9a27c9083409ce081933510200212890bd8897a04bf08b71649c0c5e1170a91c109348642468381a001b4e86a206bb01a0813e685a1068b820dc117692be669e19920a947eb20ce80ceb180c8483832142f79456810830adc098d91bbe86f246f327b990dc00dca037301cb81c4c0e5b090482ced198c8c163335040144a3233290a4032b045a38cc41153c0550074381d880fb40fba1988a16c40b88325907b3211c4662e8e0a4705a1b800dc406ea038801b841c8c20bf023c2118410548b1a4775051855c4a18d0138c0641499589f28fe70fab998003fcc1fec0ed6661504cc02a5224083a60cc11132e330142e202c5d9674cc050b880b1765b11fce0fe90bde46652226811140449076b01d30417eb2c646dfa23180ab006e0038103fd865dc8629062b8a1682f3082fd658c8dbf46e5a265c118c0558037001b981bb40dee071f839282106285645478243c097486710bbd06e00375047999672231865a823da08f486ea46eba1b801b8e0722038923ba97308b9ac2cf4322c0c8c198617bc8cca43150315ca1541005204c251a1bceb2bf4370011840dd423da08028de746f521b801b8e06ea06e3011e911bc20aa08e21ee608028dbf071d820a9092217321dac0ff6655b090b428f0ff303a632a998282296824443eb86548889a03f822e2993c41fc108c80b8a04a32c9e111140449105fa36fd0dc28dc643722372d0dc006e206e3837280dcc0dda06f7037780e3c0dea072f838e81c94137404b3217182106055806652a159151e0a8b04878249c09748bb605dd817b10ce08bbf06550b979937049d926e88de746f521b801b8e071006e30391d933c1ba91bae86e006e3836fc0e440712084199c684f9a27c9135c04d6253d0471023d21ba91bae86e006e381c880e24108357b90abb1170a8b711a0e09ca035109f2992686a2931b8cc687bba26ac13544a7a0d2c8d0745c304d4190c89f3834c21a001b4c318c0c85047108f305200463050882512251c12ce31b9429e0150814fe0a7b644d0de746f521bd90dc00dc70373039581c8e073064610e46072f0420d32bcc05113f415b83f6886f446f521b881b8e0e160383226d87f901e441dac077c47d703fd8642c0fc607f981d3064343e5a1aec1686195ec7f20d448d07036a132e83a603f181fe607c147cb2326c195e049202660c80863d286e006ef824f94ca28a571392ac0e90dc286e21c2d09464665215800ac283061cac0aeb0cc330480ea30c7d10dc00e560330a15c80924c79e0802894646df8379c0e142fd844b321580123c0a7751d1b1d384a32c088665410053a8c3048025028e8c63ac86e0072b0198515bc0aeb0904a62041cbe8a7746e382169121410051b7e2e7b442d082a8381238190dc006e206f383759662422f825c410051054aaea113d07ea43d523f5947720f6a43ef02e1c08e204cc11d9a8c450dd4913a4e4b12004e6d11690dd513d703322c6491a0e0d0603510365c13e689f258d0819091b4c8da746d521a000d040d0a034c035780d380d6605dd0332c155690c2080085ee4332218080bec861204e70190508188da7420d020dc0d04069c033a193a86c581b500c82864258c621a018c4c199148e00ccb488f06ca0a18a8ce8251225f9170c10010bdcb17144cd81338616613e21bce8dea43700371c1bbe0dc609dd893f82b0098a834c21a690d000d0706d30365d83c4c15c62d6853c02a50c16862c8c1761dac316245d38c16862c8305d42a125398667066483188678989a2c56d17540f2703ec03f281ff6c3560fac305d453f829ec1fe4040145ef231dc627884140268826980f140f2b079782fc817ec0f0b47872c498195e0492053b21c291c2c86e0037101c981cac0e5e0314265787fb03eb986b41bc91bcc8dca0373039381cb68eb260b4312918958c4b461ac8fb718938eff83c48c49c773c2a58624e1de21f5e0efb42a1305d84a32332962268baa02ec017641d3c079407d781ff01ffc305d453d81f31195e049205cba38ed61be1c7a1fec040145ef2c3c109a209a6039c81e240f140f2707958c17514fe0a7b0785a3c39195e0492053b21c291c2c8e17437001b880dcc0ddf072b01bd01c6e0e5e071f07ed04cae84a042cd22b584a32332961aa8a96054f02a7c1d0e07d803ed0c17514f607c64657812486074870a470b21b800dc40ddf072b01b841c8c13bb08418571c25043f1860d28494185da1d381fee112e43632363d0d9093d743400341c1a140a7f053d81b280d4406b906d501f091f2e8641583b01fb1165eb087165d07d6182ea29fc14f630ae47f981d3060781f060cc886a246838363c0da88f820944b08046d321b511b5486800683834280d3006b90364012a517b4989a04bb02efc605e8b2e42c303fcc0e98308c11d8232bc092404cc05cd238ed0e3c86e003710377c0dc2272509410f9643fa21330195e049260f5040042f7245590c22085602fb2181027c419910c84b079436521a000d8c4fe6603ec05a1faeb05c12990bdb983584eec4d50908343912391d0dc00dc706ef837a83f68bf621b969fa94cb3305a182fa3bbd0a841dbf435821ac90d000d07067fb00e982ea15083be44f5d399c17b96054c0c21df4912e42a113d79811a14f00a840a7f076b094e460941df20e44072e084192218330a198919fc852e1fe40ff6608b05760fda26044330c17b90f220fae07e303fcc0f82874c181e0c0e07ebc7eb048429aa2195e04920a752972436321b2160540680068501b281b5424d20bed0ff207cb23f5d50ea04cc3b9f05ee46c7a1b211a0e0d0a035c836a928fc4f5d4b94379c0e5c26a73b0327254443836fd454206e006ef893e82b208e2529947ed115a48b01328c259d7cd48ad0841c1a880d7209f344f929000200410010d2c06a2049d2127113e689f2441ba21e8251234a80d8c4f1212ce2b1a04b3ae46834c21a000d4009f351cd09f28663a3319195415a337270967563522b422b322b43e5f0ddf48e02fef915a056e04c6c8bde46efa1bc91bcc9ee64370037280dcc072e037f0396c241209fe427f2938866341005248c2f7a0b884f2a097c2f6a0800884e162d0400420c0581918404019264840082e90996534ec2f795f402fcf09762937427f41bf11bf686e006e38379c1bae612e128c8cca46dfa37191b9686e006e381b981c340e5606f50397c1c94096649ba048243e5e0560033022bb919560aaf0ce105d202e202c5c2b702bdc55edae608251225f809788e2e243810020800849c4597a10a90e2c37a91b8e0dc6072389cdd115c1c891c8e86e006e381ba81bd4612e5c8c861c03fd2f9685c52f9387eba1e417c1c15084f7c10050a42089b08aca1c891c8e8e4a43700371c0dcc06ea06f50372c26e808f6484d2e92966d8b0805ef2854254c90c4f0eb30c4f1ced06ea49aaa1b800e282d1a189e0c4706258bdbc3d0410050a4008f6423d2118411b620aa565a13f109eb84ff05dc02f66076b03fc80e98bd46128c8bde4665215380aa0078a03e881f681f740f4f43ea22fe90a400464039121b800e040508450b2269c0c584cb608028bde577422e285e922ed5457b02bdd79241005128c8bde444501124166c059a17920bbf909a004d2079583c190a4004641794a1c091c0c8704437001b880dcc0de7038a037581c5c137404b3211e508e00b4617840f1f828424ced0aa2062c161586428200a2f790af80afa03d4a11905e1c07e15787a1b801c5605ae45af22ed80c5805ec432123699588806801604a235963c894684a32b2481f1e8caf17842ac1c715c16b916bc8bb60316017b10c8485e006d321a001556b0c20802894645ef23329105486e146e32372d0dc40dc7037301c781bd40e4a04b32bba90c8c0c8e02e5226182e642f791fe62fea17bc8fbf07f383f980f1c2ed545fd2476505fcb9c9266a9d033a710b8a02ce21c410e2486e006e38379c1bae614e5cf42e8f1748a2e285d8c8a3e029003d291eae8c6e1649019051b4c86801241abf09761a3fbd5924babe0802894645ef23fcc17f487224723a39295d4286e006e381b980b300b06037501c401bd40dcb118ca42584154251917bc8cca464581918191e0f5f43e722a2c561806ea072b049d90aec1986080287224723a39290dc00dc7037301ba80e200dea06e58167126e8058e047b2118841541fc13b2cb9ca08028bde42680134409a40f1f47832b2480a400f0e45458b9ed0dc006ea03810b9f849581e3a08c8127642b8850895d1094682e202c5c0f222e75429007ac973083fd81fe6b9ae0bb82c7402f62b0240bc4a2dc565f06c484a32420d0e448e4743700371c0dd40dea118ca11c04b34b34c4a34100517bc859e438821c491c4c8e2743700371c1b9406e606f3837d80e44072e06eb839681bfc13740fe30482408f484fe4663210b80c34279a5ad0853c057302b9c15b42dea4433019600a920a8f05458b0800f40840042f7219915c408bea064381910191407c447cda2418154c052846aba1ab10d000682067f8349c1ab40d2b035081ac43f7a284f15af2d9e09eb8acb45c2007de07ed03a3c0ecc0fde142a81f2159202c440320a1909598650ea1114044907f90100517bc8f9643a603f180f828ed603c883fcc1fec2c920553020a90fe8ac3a06dfa1b850dc88dcb458b817100fe086e00371037280dcc071006ef01c781c740e4a059ba17180b04199a4e572de856102dbe84a321fb81e3407de07ed03a3c0ecc0fa603c60b36c0a920a8f054581e791efc87c8559682418154c13f109eb8b24858740fd643f5245390dd486e006f382599178e0470157aa122409348d2a469721a001a1406ca06a304c1cc4c410010bdcada442e80b6d9133604ce15e9adb583fd2cdb8200217b91336099f0202020380f008546078522418154c0a4e435621a080d100d2b06c72bd483fd0b67d6d0415243c0415243d1415243d04b609080085ee44cd81338133e0be7054782a2c1e14878645530834d1aae86ac434001a081ab40daf035081ac41b1c09ee456ba2ae82852065105eda125829b4acb427e213d716ba03fc81fe60fae07fb03b580e980a8b07cb2b24859ee1fd208028bde457b81f441f960a8f054581ef91f1e8aa616490b0e96434b0cd0a7c07fa5abf040145ef24bb109fc84dc04db924496100b32c0f200ff307e30b5495aaa0f1a07ed03e9966ec226c0f44079c583f0fae07f92d3e85ef231dc0b882bdc458b81c411c4e86e00373036fc1c5e07220394037f816ee9fc6027f2186463b41e4459f6040143fa23fd81dac074c03d023f5d0a4215b8134e81f05120c0aa6168a8b4a45a548b8a4e2f2715167d1d960fe10bde4388238991c4e86e006e501b980ddc0e36071d81c880e5c0e5a06ff01718241212ec427f29a984cea331e080086644363236391b1e86c84364a1a000d040d07068501a180d38069e035601b780d2c0daa06b3850a40970983f0f01aa6490ce40416563f0ff6076b01d301fae8b1704a322f7919948c7702e20af710e20871243700371c1bce0e36071d81ca0597a8dd704b324dd00b8c0bc702380172908f48c2f033e2c94960a0b07c3cf41740579686c64340050a430f606ca0ad7a56e838821c490dc00dc706f38375c12cc9374493f0790159684fc427ae2c9316490b2dc7ebc4dd11d9c199151988cf603622911d0d0091c2128c8de7071782599178e047016f70946463b83fc80f220fc607fb03b581fe6074c03fa23eb80b882856058b8af710e20871243700371c1bce0e2f071b038ec0e500dd704b324dd00b8c0bc702380172916f6847a465501958147c31da0ba0af7a59209d9659172c440321219050c6c0c6a488f062058e70bde46652322c0c8c198a0802894645ef22bd80af80746076503efd0fc28b3b45c501c410dc00de707178259908e00bc70b792c443a730400425124c1d0c3c06ca46cb2365d0d98868003410341c1a140d160695034dc1a7606a006ab81ac00dac0dbb068d01a500d520d5f06b701b040d480d7706ab0168050de049a448b8103158902c4d44b7a874856ba2adc33b28bba031e0676832622aac09ac285115af0400436a2341c0d4409f24e05213981396230244d7840c8332217700bd8ac3443400332d61843179614cb0801fe40fae579506c4036501789260e143146d528e24906c36981b76183f03212a8cc0c8093074f6b84811466417487ebc1e901e8cb03e195eb04617bc8cca4315031581e8c87f6444d817109e8c55dcae0c32bc2b701a5e0d25abba83c083cec0eb20e7650ad27144974059e8200212890cc88cf7067b0afc10d000d2a069d81a800d600da6056ba190512d40aa602aa04c1d0c40049a46cb2a7310d040402034a091b8200212891a4e06ca0983819050da88daa4683834280d2c06a206b3027c915ae896a024d210a448dc1884565c9cbe0b889c8a0e208e27437001b981b7e072206ff2bba8220142d8310827bd0d4086a243400341c1b1e8f9627c61c420ba0a5ca572807fa07f981e445766abc303a62bc18200aae805ef456e01f2c8caf0d25869781dac15c10200a2f790a4212ec427f2277809dc55ee572e2ba847eba1d305754854215c5a3ab857021e1a1e6c875957032ba603c82b8b82a1015003cd439594b26396a1bce070a443f0af6057b81f791f1e95c2059da32bc0e2098b81c4d0f16079da15095c5c251917bc8cca464581918191e0ea703b90ac383e74ad4c0f22ae22147c28ba1fae87c147e301d301dac0ff307cb232bc128cab7003312995d5604864e072f2397d16361b9303710371c12cc871e038e0249915ac251919948e56439621b801b8e0de706fb01c281c6c0e3b03970acc90e1c096642e304824098005e40262024983f9285cc433822c6c0b1c0aaf0278a28f8577429280f220fd745ef21e811dac074c07e303fcc1f2c95b80657882fc0ce20bba159684fc427ae05ec45df8acc90dc007100394839580cc48c9e460b041ac167687f0458b87edc3fa425191bce1d814493096689f8a33fd0d028d064685a1a000d040d07034301b181b4c0d8a034d03668260ea2ea120c0aa60294212690a622b5e0cc8a9d1429e02b28159c0a8702a1014f80a800ccb55f50fda462787a28331239590dc00de70385025990ac0602e0dc00de7071d82599124c173217bc864e49c9040145ef2134009a20f0e4ebe89fb83c88ab69173e087a55d106b9165f094646f381be01314259a0df886fe4370037280e5c0e5a0904866086dfa1b80374c128955c60bdb5570025b8475c10015460880e50110d1b468fa1a001a1406c80a148bdb87d7010010bdcaa2942f902f9c18340bba155aa1b191b1c86c8551821a000d040d0a02e70126419fe069c068f836a85050a8525519a1158115c04590465818b0081888ce1551218700c8286341532254985eda17b10b9c049905df8aa7d0d0006c403650178918d42aa111390aa890c3806414a1a07c95115c23ae1fecaa3e18be24da0c810d1b06d3023ad50a4845604570116408b408cb1519a18b054e20641430e03fd854ee07a04ab98a9780e980ff30200a25191faeaa82423f023fc12be25171d6d0ff2153f299643f76a8d650b887b0455f813b0195e15b8140b2a358200211a8119c05e24206288d86c5410010c680c6b0635095250bc48d8a434101a040818842415322a63862787a4862787a083d0255cc54bc074c076b2a5387e583f380fd207a943df23e3d0f6889b60657813b0349613f217bc8cca551f23fd83f768dbf46e32372d0dc00dc70373039581cbe0e4a1520a315c0f5c954a0f730bde45fd23fc8973c563c1fe6094646652a8d5175e05d902ed0a4343f9456e04d3a1f060bdc8640460d8642836321b210d000d0a067f8347c27c4a07e0ff405ee54f1217c4543686c646c721b210d0006820685050a40dbc0daa307f297242512126454022a1444b704ce0a14c17b13344064146d32369d0da88dab434001a081a0e0686067f81a600d88069c034481a400bc4995450a504a242f72a7b10c780bfe14faa1a001a360d9e06dd823ad12dc51120d88142902f6219d90bc486de4a1d81a080d1ca14a53c68680036201b28285205ec42f1250d0287662d21b4c91c60bdc879002fb26e000d948d9646cd22ee80d000682034301b181b140d0b02f624f884468178a0f2029c814e201fe853843f5e0800840c426d010a44f741b19511c8680067f93e285cf821e943e417b952de93e2421e021bc19fe8681468321a111a16868003410341c1a140686068d834ec1a960d57035801ad01af406c606d3036ec1ab60d5f06c501a680d480d7706ab0366852e228ba54bb819010bfc05f642c00307c0c1c299214c6211680bb80b4e4ec505a1833222418154c0672062f813602954148809b22983422c815504b3e8474456ba143828041991177419cb42f62125819960aab029b0178915ae8abe4235199882f72306c37008bba0555983f85dd0bdb82e8044e52b741001080284a245ef2a23850fa85ce02e80a3690c382904467fa1a051a0c8d0b434001a081a0e0686068d834a81a760d570358036981b76069406c501a681b3408eb542924c1c08ac08ae022c812d0096c096e046581269505a0ad742f621224109e05e245df8246d307e046a0cc4814c409b006404527018b052522919457b82be81e7687be43d4a2e592ae609b602ab038ed4740143208028bde42680134409a40739075781e280f280781478321e1126769573038121b808b841d30521607a043d623db91dac0ff207fb03eb81fe605490ab9998387ada66f83dc43b581fec07a047f903eb81fe6054950bb04004251217b90cc8a8b114652346d0d1c8d1e468fa1a410d0006820683834280d0c0d470354035780d6c0d76036001b100d94069c06b5035ec0dbc06d006b3036ac260e142902f62a3700934896a024102b5d5172103212560aab514528c614588a3291a368690434001a180d8806ca06d5850c40c82a8cc0a1485ec8332233d82f14128911d6a893025a049a867fa1a051a0c8d0b434001a081a0e068606d3036280d340d9a123f8642867b81789307e08cf06232160018361d8a29c704a24332234a90d2c8680068381a600d880d1e0359023ad50a484b604b7050fd3c3c2b5d08008664425c217b1115c0459022d033dc081889ff02d001789109e0917504d04004475aa149115c084f08190400425121b191b1e86c843400341c1a140cff034b0347c11d6a8524457012d00818884f09352825025122f6d285a896e034b223ad1a0e347a11341df215560676456ba12e15096a112080084a24332225ac120c096a0241083580bd88ad74206233dc3e2409ee433b2317c26d41d510a848c5a2b707eee0a7c05401eef089a0ab887748adc07eec3d0456e105fc9d8c507086221faf05c211d509ee49f68a4e918e0103109ac27ba149614d20800849a425c2213c0818a31c020d09ee8200218f018be0c5e04ff822f90b40189c020119d98251217a4a15c9fa833249fed3cec10010cc88419024d21a591a0e06b206c782b5d19d617b20800849a456ba213c1574246e159c04980971189c157d06c6436421a001a140cff068f8128911d488eb529c225b9091c25dc08cc24ea126d2594425504014d25813f1083c082a4216029dd0e148e16437001b881cac0e5e247305b1443904a243632363d0d9086800683834281a4e0696068f823ad0968837a49d62f6a4fec8f2e03ee03ffc4f223d1e4fe28e6f03a103a7c4f221cea4fd8899a03c403ca84f221e024fd23f5e17ae8ceb15af05c1061f830ec173e278c13ed21d580ec0076e03ac296750a780540139ba996475d49f254f968a9603c483e780fb2212a539ba15240d94a659034001ef10d6005403b7f07e213e3212a879b83ce84e8086ca46cb2365d4b94868003410341c0d220d2a035a035bc0d8c069406b701a6817b68400425129ea5128e05dc04b5850b5126c853e048da100808540581165704004251212a512f405e1024e224d90a80090a420101070162c2cae4f2a079c07a301dd10f02054a0adc272582260ef2822603b9c0efc0778139ba1524adc41289096804b60a530fc703f6244b925f084aa18769e120bd88ad7467b85e28251219912976a12a4365236591b2e8d9a434001a081a0e0686068d81b181b4c0d8a036901a681a1608eb4ca709da5097c046802f628e6c476e1902094486644254a25b80bd88ccb0bc504c604c70263c4e7c274913ada3bf908983d1e0944a754079b81e840e74075809f8274093a889d4108981d52089839ae4e8e8d97468381a6808980eef077d133483c021130773410014e809571509522028101e11291de5079e479d212a8310018780c4407ee074701e301d96924e41b0100608e28ece0aac09b60a5d241c17b7049c4a16825e8254c1471288c34bd0cbc86861b750401458b817290b988bc702160927909484018fda262885c302c5c2cf410054e12077a43bc03bd92b700b8a138a21b800e200b3e42cf22c189fc42f790e44072e0904899351cb48dca071302cf90b3c85823333264707f982f791994a6fd07bf23e181ef415b80266098d945689906128c8cca536e217600bb207f247ed2133017bca6e843700377c0e2025fb483581b851b9686e2037301c781c949b7e17bc8dbf071d81c884bf686f246e50389820d60bfa432b02c6c2e5425191994a6a844ad0336c0fa88fa6426602f794d8a86e006df838d81c7607200391097ed0b8c06f246e5038984d5c106b17f50bde46ef81c401cac04a052fda1b850dc88dcb4371037280dcc071e0390838e81c9405c6135702fe90b04064e059da1724331417980cac0b1b02e521679170c2f2e4ce82f7a36f619c2128c8bde432b0277c186c09de02e521731130c249e08028bde53498995124128cfe0397264c40dc006fc4b9d040145ef239594bfe396a08e211e2080289464453822a81cec8e7e439e228fc136c055635ed0bde42bb02ba83f688de746f521b801b8e06fc072b0391c13fc84fe466329388663c305c5fd499a50aec1fb446f3a37a90dec86e006e381b981cac0e474c3726350904898884c580bde46ef839584c508cc746f521bd90c9c0c9b06e381b981c8e899a1b8c92964c4512094c990cc74c089fb48663a938d326c372c415412810942891f0248a2a193040bde866523319198e8caa064d867084a32257812be96fa456815b8131b2377d1bcc9ee6437001b980e5c0e5b090483319195406562b4922920803072e472fa1cc10dc00dc703730377c1b8c06f64c5106e006f381c884b98040144a3212810942890e024313e485ef236fd1b9686e00373039581c94251a198f0bde5302a2bac4c1e25fb46dfa372d0dc006e6072b0392930442f791bbe8de6437001b980e440e5b06632331d0cac89ee08028bde52fd097ed1bbe86f24370037280e4406fe4b9d214a08030bde46dfa372d0dc006e606ef81bf01cac0e4a0250a27f913760a5a05fd219583314100517bc8e8703b101f440fb40fba03ea23e990f3885d4029081330171410950866820a91b7e8dcb437001b980df807100725013f920d624c70b3d1571044d079e84ff2491827f437990dcc94720d948d9743400341c0d8c069a30770ea703b903f9d0f488fde429099cd876f03aed37d48ddf46f321b800dcc07224a39054415af0ee7077f81df81de60efb03bd21dd11d540778039b03bd91dd6889b02a48148417149632080085ee44cd826780808467218be19da0aa80459140f04004251217b908140816023e023e80bec89374bcb86ca8370037281b7e06fe27850c5f291305d41cd705d40ea92587023d223d911be046e258506ea46eba1b801b8e0dbf0391037ecfe34645432341374205d040049f48440109f0841a11d711c13e5f1bde32a50cca437e237ed0dc00dc7039701c38241289ea0bdc86644321219050ce80c5a033902f6d0bec8d8f43080341d2a5c31783078190a094485ee433221b511b5498384c3da341c1a140ce606db81b200cb88bda4653a12f818d60c27144f06644363036991f0436dc32e44dd047b41ea91ed487c847bf21e7947720abf027601558136c0519428628e8070547ecc3be42e9c0ba41dea174e1df2080084a24457012d00818884f126d23d60cc904004251219910ce80bba03212369d0da8987b43410341c12f40692034b01ae4126c8b2f420e090a8597a1804321493744ff42f793dcc8c9b03272266853d24ed82a0015081d76875942ab0313d28844f5d26442f790a7c054002a103af91d76875944db0296d1c1e87084384a1b800dc40dc706ff81c880e5c0dfa070d8395c1c0e12090976213f113bc04ec05fd214080c9c05084330211d927642fe90c9c1982453e3afa0a702bba097c23aa083210320ed28b86037922c5c1b9489f217f48c9b32630c1737290866043d86fa9444a1d9a137609de17f5132e4200212891b4c8dab434001a1819fe0698274905ee4332219090c8286110597219d00d7292f017b70439295b23e817b70c3617f523b512479d39858d02378843c421423d410010bdc8da6436a21a001a0e0cff036501a880d7223fc04f9291e00bec89ce030a0103115fc41a63e04190a0c849e19169f0f1f497ba49e84a322cf9217e87104389223180dc00dc706f38375c12cc847008f51d961e3f04004251264f83dc088eb4fd68116897d412a519d6097e15af05ee47dd8436527de17da1b4c86d443400341c19fe06a204f9a8ca84f9433290e5c0e6636df247048cd056447130b1705c3059c83701db6833224cd028620ccb033a090bd170c8e7034c436990da886800683833fc0d4406b9485d0c5a0c8505ee43500369813e486120c8305ee499a260390d308612475d0664466583338488e064246d32369d0da8868003410341c19fe0698069f01aa81abc0d76036001b281b5e069c034f01a880d720d8706db84cd013e689f2517aa15911a8c17b90cc88c5a0675019d00bec86ca46cb2365d1b34868003410341c0d0c0d37035001ac01abe069a0685827cd13e4933411998ad7920885ec8e15290ac4f9415604b3410010bdc89af030204ca42064251911be0ac604b3215605774420d1c8ea2b446e3837a8fda412890cc886740675819091b54987b4685035980d9022c115af2303094513344c3d81a610d32869a432121a000d040d07033a01b181b140d9705eb250c42f1465046eb42cbd165c8856041d040c9120840082f721a881ad606b911ee9c2a833222f6d17b48cce02512199147d28680033a033ac2852864244bf120e91eb8664833228f950d008f5e0944866445eda2f6947aa50a627f2190a27ae887747a3060202fb218480c22222402c08b2a86d3019d0321425f819cc22e1497a065e820021b1927ae8680477b040145ef21ba91bac86e00371036fc1bfe07220703020a90a040bfa4465026f80c644cee10dc4b020d8ca3a527af10830b3d0f6a451d87aa86658c6f867b0c6f868da467c9d8c2e1c08c811e6111e46da14fe0a7b1eef0680035009f285ef2332918ee0c8b032302fbc0c50198a0d000cff27d304014250220ec49f41b80381437d81c1404f20a3306800d4106740cc90400434c21a650d34868003410341c1a54069406af834183e24040c441ba31c86838d97824e284885ed410010bdc8da646d3a1b511b54868003410341c1a140cff034c034f80d540d5e06bb01b000d940daf034901a700d3c0696035101ae41b0e0db70364027cd13e4912e04cd870ac1d2e2355118b08ccd0ff404004251217b928528bba04bf012f017b4a34f424d220dc1214840c44d71387824a08c990ff4076a1199a2f38080084a242f7219912728142945dd03398176e0abb02ae025ec0b400a46116408ce517be060404eba215816dc0596460b05ee42fb288e00c280c2702cb1dbb8200212890bd8897e0254a7c4808188837020d04b88200223ad11d4841a44cb04a245ed22f6d12fc076a28530b8a044d0128511ec9eac0de3049a4533091b8fd48dcb823d2167925924dd2080084a2423e023e809341d520802907b023d21ba91bae86e006e38379c0de204a049440124041542af945c48b0e12fc178a080085ee46d321b510d000d07036501a880bec899b13e70df3038101384286410010bdc866442fb23168135e060406038190908188daa44e5821581a14106906b302b5d19d618384c4105d1833221ac80da80ad74675064282f724f5c225c1d0302fb2316c0c848da646d3a1b510d0006820683835d81af606a202d0827cd176e06040b4d0400434901ab112c413500aa4293e0944a26404bf0bda85ef2377d453e9d464370018181c6c0e3b039102fe9163e05c60b99040144a321c891c8e8e4a43700371c0dcc0ddf06f50372c094284a0448f81244451c259a13ac1442091c0472131504014949894685ef2377d1bcc86e0037301c880e5c0e5b09048331925580cae17f5058217f504a142502124444f0890b10550698434ca1a000d0406c606c5017885ed425190dd48dd743700371c1bce06f109e309668249032bc952c38982cf419385fd42bb90ab219c208028946448f8124412cca26c10550c6e0235023a91a368680302f0a470a750de7437b26e4d0dc006e605839eb28fd80bfa8214040c83632363d0d9086800683834280da206a206d5027c90c828a1f18df0a4f4294220dc2424100109449fad0475212f808cc05ec420621b190d0033fe09448d6646b3a34280d0c0d1f0364823a9097c17b21b8c20aa10dc709a0a4005c409e62420d188e1198446f12ba858d082a8200220e826d41a08340c1b102f14346c1b4c08ea45b5864186f52371c1b8c0e470ebd07cbcc8ac1001105e1362149e8528441b84d888b590838200227c9105e27be15ae931219ff1fc912cd0429081912ef0801212744c581318131c098f0264015980ad0056a10fd819091b4c8680034c088310ea277420800a2074204010241d3e872e44068eab078781e4899a4100143fa8ec607cf02028101e4016439e87d9439707d60200217b943ba881704cd826781cdc0eab03c9010100be21334434c21a001a2c0d4b035a035e80d8c0da602820190111760bb702d4216a516cc0bd64593058082002874d0e880ec604050203c200a868006bd02edcee1c87411d3e0751439707fa10e5a1db81fee84d20d001a62438c875203b803edc1ff684d20fac871215fc1032094485ee4332285150b9c05ea02f40854517540bae074d01d381dae0eda079381f601f940ccf077d285a80c848640430e031b818d40f6f451f085cc0a94219c0983884a80bec87a143f622fec0898121d027f2276c91c410010bdc86ca46cb2365d0d988d9a434001a081a0e0d0a0343034581a960d7a06cf0356c0db006a406ab0342c3b7405a842d321400081888bb45ff82c980a088424062321fb109e804d4044d014880f8486510f03829a87cbc44e5173c0c3e0365277c00d001dba02d321ad02c0417b91b4c8da7434001a081a8e06c003650345c0d4c0d7b0edd016a10b4c9005445da854c0a0005044302017d918d405893f6d0c6e046b05b890a3019091b4e868206bd876d509ac7cb8841c12850940890e0248882a909e2135909ea12890bdc866445d581758175c20af17ad0e97426b05ee4edaa35f93be08d0a05ff036f833b41da8094484a9434c21a693a7e86800683836981b760d972c1319430bdd088f0443882a8fdc21fe80ed48486126e8bdb497806968200212890bdca0bc44a382528129604a602ee0833d102e099a04cd82678133e0738075701e201e2c0f26079501e580808080e02f882f9c3b2c86c646c72363d0d90868003410341c1a140aab069381a700d4c06ac06d701b780d2c06d006d5055b50a0806764321231b80f04861c0783a28ed0754110049d4196041a620d503c0231190b220b9f106b012e108ac20db4433024d91274853e1237191a0c8a84dd0f7f41120088820aa120c19320a8406223b27053c054783c29120c293a41701d965065a187097bc17b93b2c9f040f01a4bdd17fe0bfe031002aacefe432a867dc259934b219c2080284490445082a901e882dd1f3c0fc70ff39fb78251217b90cc8a0a945d582eb80f24112e497ba36393c06868205ff835ec2d341e400fac04004251217b90cc8a0460f82076590d8c8d8e46c7a780d25ee868003410341c17be0bfb030002ffc17fc061c061f0188019960bb7034c034e81a7c0d470355035680d940daf068b81a981af606de034b077f12ada84a942d3216a50aa20ace02b202aa80c680c6e0d120528812ec05b4022b027fc1176897f420b01064122c093a4328817380f40894642908813940a02059102d0815912bc095f03b9055dc0eb89ba53af71b683c470bde46652315ca9ec2f79199495c10dee219181d4e69160fbc95c23c5d0f0e07c783e680f9c07cc075f01ec52b826f32080084a24228022983f6e85ee4f01a2f7c176e57b60800853c1019210200812203602a4873a85db876d51af69da63be1200e100787f350d000698069d034f81ab406ca06d78808840428f0f07c5a7f4015143cde15163e5e094484a942f0876590d908d0a06d5019090c808c6e031b031a840268a8b0f0d11390983819480a926e2615163e3a080084a242a482a3c3ff88817078781e481e149fcd4ecb21a000d928698034302a9c09528d673dcf1ff20fe6a7f8d0d00061c067f81b283fa407a1079b9f00820023e781014080f0ff382edc3b8685ec46bd217840d0040161b1c868205db835ecee1c17b93f9a8680067f81b283fa407a1079b81e693b2c9f040f01a4bdd176e0aa7064b82ffcefe44fc43f9c9dbf4983924289eb9fca835801b183b7e112e3b2d0caf02b00249853bc100517bc851e04ff213f913b609da2af719a70e210de712cd09cb048b85368200a225c111c20aa176e7e921d2e7eca0c80948a0b6d13df128d05d41faf07e203b51d9686652396c0e60662208b023ae27768dcb4adc21b981c94420e14f4055215af05340ebd1efd4fce87e7d0fa007e43f3705ee4fcc1f638f7481528fb1417b93f2c85f405f501d44fa2412890bdc9f624fb1a2bbc17d60744074583b180ec80f1707cf03f1c0fcc0fcf0ee1a35e91af68d7e46bfa1a000d040d0a034301a601a8e0d8e06d3836f81a9e05ec45eda19090c8085e102e7018880b280c6e0254a3ce93eb8050007b3a19c415561edf028f019d90f5086483e8307903e950ee603aa039ac1dde0efa07791f048200217b915de057802bc83a2c0ec80f170ee1a35ed0d0406b80595a41a40b2c85ce079d21870f89c100109449f444228076d53e1077c20ff407d603b51f1c85ef233293e5c1f2f0f9aa1b800e5c12090338232a83496192731cd0bde437e0395813fc8662426e199a882e8bde866521c891c8e86e006e3839581cbe12090f8486708200236991b5686800343033fc0d20040c446788ea8f8ba36a91a1406c808971f048aac8642868fa4bc42f6436fc415456e0ebd4272c09c82afa08028bde4833a27f91034062608cc0bfa865506618c1d215f81b4e93020b531f010f019d968f0c85a8861f84bdcecb444f0aecc639047741e403bcc861c0f0d07ba13dec854a1de51ef13de70e6b42a4073a82a5015243ba418803dd21e030897015280ea80e6b07779c0982a50efe83fd1edd82ae0ad786efa37990dc006e603970396c910c4fa4475415501174282e3d808c3a0310830f83da21e0302f7277c00bec9da24365277c4edd410010bdc857803a203b181f3c0fc70ee1a35e91af686800341036381b4e0bdb432021968cf7479a4225c05ec45eda2efc0bc005e102e707a9d3d569dc346bda1a081b0c17460e200e56039802ced241205c9198d0dc71baf1307436521a000d8417460bdc9e990f49276fd0d628d664341034281af60daa03202762518d40bff370105ee42f802f983b868c4646bda1a086cfc7a293d109e8c0ecb239ad089c1cea0ea8844e0eb10e8e07659c0983b5010010bdc9d96439a03a281d3607520405839ad3b6a8d7a46bda35f93be0868003410342817be0bff0ec40349c1ab40daf06d3836f80ca20e7f4246076802ab660fe0bdc86c646c72363d0d9086c9434001a081a0e0d0a03430349c0d300d3a069f01aa81ab40daf068b835ec0dbc0689068f836a81ace1db50ee1819013b7e1e034637018d818d4062005ff816990b528b3f02da02d98307e8564055582a9c15541e360200222ed344888ea42030441820021289080408070275012a50a441e1c12ff040145ef22bd815ee0f3b43da23e3d16769d7b4713a1b986ff4100517bc84d0026901e051e0c957335ed06510535091a85671e1889810da78f05a1a081af60d96036f0770c0ff405ee4b02017b90bec9e030ed60bdb86c30363817b68cb70ba304014adc0779d121c20aa0bdc86c6436421a001a1406ca06d51de98efb016991af6868206c7044b8dfcc2cfc38128d8e434101b7833b41a00b0d417b91af48d7b434001a080d940da702fb231a832041248ebf419091b4e86d446d521a081a0e0d0a06bd81b781b0e0db706b301b20225c0bdb4eda8770c3b948ace3ba50a6f0a8905d1465b0676876f90dd8249049e1195e0ddf43701d818edf817b90cc885d14edba321c0c8832ea080085ee42bc015e82d3412890cc88a9702a60ad7865d05d1820021699106c16a20ed475da0e5c19c2080084a24228022982d442f790e440e4b05fd22c6c61bc31a81874064042e8a1b511a0e361e0c40068206d3864282920a5e82f724680ecd419013b128c6e06bd213a90d0034fa0d680d7a06d301600ec4c4cd53aec8790381304a24356035a81af60dae036f016000cec9d3e0b530c5e0a8686408249032bc3b0286e006ef839582b8e49e21c6c0e3b02e30b978948093f86579a4b8ebb8dfa828f1bdd8200a1128111620aa0dc41c223a061d3c0e9f875c40f2074e2080084a242f722b380f20127e09640732922b88a8602a1029fc1b4e86d443410341c0d380d6a06bd836b80dbc06b906c383178176e05ec433b2178409529c2e02062752d13d409ce042b017d9180c10690ba305ee432621745180e086e09f10ddf46f321b800dcc072e072d84824330c740834c412d0149c19320d448d07036a0317832141001094485ee493f04b203994915c46d32369d0da8868003410341c0d30069c06b5035ec0dbc06a206c3874303a2a05f64a52012a50bb80c5e0555819d9385c040c44e7027c927e2086e0ba304a2462d852950bdc85dc0e0a22aac38548c070ced0b9e0e82a316c3a0c85dc032498a28a5284a282f7274002fb41b290d000c5e23e104a242f7231a80c828da646d3a1b511b54868003410341c1a14069806af01b000d9c0d6a06bd81b780d440db706b30736c24cc84e6061382728197494a5425121991128e05dc02f621780157c0ce715af0400425121008139c058902c0030a913e486590425016e518bc0bb702f0816a50cec84b6095304004251217b938560c5e05db819090bd88da646d3a1b511b5485e1034001a081a0e0d0a068701a601a7c0d47035401aa81abc06c0036501b381b5e069c034f01ab01ad40d7b06d701b780d2c06ae035c8361c1acc04a94555819d9385c040c4e30a2b2838fc8bdf0635016243924865906152273c09d02afa390284e806152299c0a641c82032621745390a05a942d422c9c16ce215e094488ba025a12068e12864c865302af9139e30aa080084a242f7217d9192e06490603014880ca205a94a8681699117404b402d902d9c13fe1c6602cb017450934891702148144855f41001109604260289014d855f410010bdc8ad7465b071140bec8651064b830180a4405a94a8681699117405b205b3827fc144c1c4902a2217450b2c884b02130a6f824c814f8125c04e910af05ee45ef831a80b121c370e1e030a9194c8a7a0c9904004213016580c9885400ba304004326229e80a4c0ca6025c230a90b48042816df08b702d4a2bf8c50c332c3324100113e689ef4213021dc20641001094485e105e7012a5154e0906056ba4d20097088b70206213600b1204e80527214c8615412890bdc8bb702f62178409528aab033b2301c0ba293f113e70400430e0556437f29307431001b290d0006b406bd067690c780bb70b0d054352ab816a20bdc9b794635018f037ca8400489ca1b290d000d7a05db8548d2c34150d441b15ce8200a251908fc08fe049f8eaa8dc022ffc17fc19ee4340035e8176e543613b613fa09d813fa128c8bde466526f3d0bb005d907ed21ee10f9899ad027602fe92c3613fa37980f66073d9bc38de386e94378684fe4276074084a3233290aa014fd0f8d040144a3256e03726137404b326e9413fc84fe44e306ebc3768082a427706e5c3d8c26dc13740f4a43d82154828242f7913b61ba045fd214580e4499314370033f80ab4662e17bc86fc4d25a1b800cac55da08028bde44ed0276c10548bfa423001c89240023ba0ab8053e048b0a6e830d0bfa85ef2379d1bd486f643700371c0dcc0e56072381cc0cf8410010a780a8b079b21570122c0a6e44bfa10a0275417b90bec8c46436521a006cf417904b341524ae342edc0bd88bdb45df817840b9c1a700ced01e810a426dba19f619c20a921b674abb8570836d00ff32b83089b1e351b6343ca03cac1e5e6d6617bc8cca47f986d6917ee0646075381dc833d869161fe4040145ef23329368084d0026903c190f141a5644ff232a80df88dfa437f21b800dc40dca0397038181cb40670490481564198e8cee0a13094642f723329363e854e02a803a1c0ec407d107a7a3e9934749b2d460d017d90bfc0bfe0320249fcd6a410053646842e02c70216c09fc86fc4370038d81c766226080291df0d7b2410cce741005128c8bde466526aed35ee8af6057b82be80e8c0eca03ef210400bf40b3b438821c491c4e86e006e381b981bce0df6071d81cb81bae070e06ff04dd00b949209027f232bc195409e643382156415dc851602b11a5783a61af484ff24f6c28443b58322a1aef3475071a46e38dfb8200a17b919949ac24d6722068136e09fe437e21bf90dc00dca03970396824120cc7432406b510d000da60320217f80bec8c1a0b0fa3268195419c2094486980a7ca12a518bc04b6333f04a244a3231780c808da6434001a600952896704b32100511b656e608029a4b091f827f909fc89b70217082a8200a17b917bc87a9039e03ad82b701a82446586a6c349609fe427f22718085c082a426f06a8d0d000da60320217f80bec8c1a34bf0bde46a381aa013fe0512033883d293262459608008401425122f79199486560655052450d000cff034c053e5095288b70338810310ce09931021201cb917f4882a4370013780df827fa34e88caa0a49033290ce214f94338211580e5c8730437001b980dd406f62ae91a4b091f827f934d013fa094486300320236990d0006980254a22e8a7cc100517bc99da0cf603d2913b609da04152137817f487224c98a1b8019fc0e56198d0730437306f68d1e09668200a2f7909a004d103c501e501e560f2f04fd21524d25c2f2c5cbc1bf131701bfa1bae98ed46e38276c9e6c2f7919948c8b0ac7a3dd90cc489da072d2411027f44dd0118c23ba080084a242f725e350b9c14914340033fc0d300bb702f62178429f284a9425b022dc3344040c42fb21090183416422c3f04004251217b918d4063c0d01a1b191b1c86c8434001a081a140cff034c034e80d940d7b036f0347c1b5405f64a5622edc08b0143f022d060fd081888ea4254a52880ac8084b12ff05ee4cfc817d917fe0bfe0cf721a001af40da605db98d783652365d0d000d07034d0662431a0528e0dc40df213150bfa490498ef8a8582edca91c12890bdc8bb70ceea1a000d300d470354012a513fe156905558144933440c1f0bed0d7a06d303178c6bc52483654235c0b142dbe17bc86ea46eba1b801b8e0722039701cb025582fea08c220aa17144f32323449da0d8c199c17b70bda45eda1784a13c100517bc906b059f2167917f48b06058f082a8200a66b432a4863202c10137013fc904306fd237f90dc406e6038b0389c0b608b3b446513f884ed81958163604fe42e521bf10dc038ee0c6404dc04ff24f6c284c17b90bfc0bfe0320219d931a2369e0cc88da6327f065617f50b1b17f51975328115931c4d13074c9f01b291b2e8d9a43400341c0d0c0d1b034d0342cc9e438685774537c23a46614251419c124120654198d04690a1d84a982f721991199486c606d3019010bfc067402fb219c417b68c1a02e7064e4ca9412890bdc86644365236591b2e8d9a434001a081a0e068606878346c1a6e06c606cf036980d82069a06bb8342c0c8085a002ff019d019d40c4642f622f6d183c05e105b7a12a5119e143f2a850bde45fd2587d31e21c8a2a9e52ee128c8cca454f015400f38991a0c07a276809fc9439145d0c3f061d85f68371071686d318c8833a06408983a4a609f4c642847544c1c3d042aac25c4137013fc86fc437f21b801b94072e072d191d866521c891c8e86e006e3839581cbe647617b48bdb42f094298200a3319247e0e5a46e501bf813fc84fe44db9243837892478904819c11954331a1bae98ed4b26a371c13be4f3617bc8de746f5261290dc00dc7037e0391c13fc84fe426e115a8a1f88eb8200a251917bc8cca463b818a118560c2e030b014650cc2856c0563015880ce089664633033bc097485b04c77050c8232157486f3a61290dc009da22f90656198d042116150bde43752375d0dc00dc70391037ec31062fea158c19c2128c8c7702f30237c08dc09664b2685765118c08f646fda2e2d1b8e1c6a0bdc961a03202169918d40bff0bed06820dbd0d1b06bd01b1808e8845a0a4ba31a80c78528a080084a2468b0346c0d8406c606cf036ec11d48474420b022fd096c148844b7031a8a3241b801b94072e072d123982002132011d48474420b062a028628da646d521a001a1406c828c504a248ae24bdc08b40da6434014a6855586768200217b9097085a9460314e48200262202f742f690bc261ee0bdc853c02a50152415160a8f03bd21e790f908f7e49f8827c913e684e604d705f682e30b9686370144916de8614042b058a826e09fe86538cba8385238590dc006e2070d0397890d436993070868028531139032f215a4a18c615d08e0184e42e20617011ec89970c2ea619c30a2158f02cf241ac0b18587e080287104388a1b800dc40dbf06ff83818105489b730431859128d09464232023180fe407d412cd0feb07d583f7d1fac937424ed0b8a11ed184f02e90fd682e901fa91fb40fa609ba114e8200a379d1bd486e006e381bf01b8c560a303285d40775a11c477bc17b918b416040c850bb73071133417b50c5b30210a46149d0da646d521a001a140698036404cd05edc4cd50bdc86c6436421a001a1406ca06d5017d9187e0c5b18fd0bb7062f02f6d25e431fa146c55b6128c8cca42388171011ec857102842154028143f5908e23daa1a8e06a804ff8a2682bb04dd10cc095751bcf0c3f0c850ff630150ad6099a25e58320c249829d4100517bc96eb0af20580d105485ce06dfa1b851b8c86e4437001b881b8e0dca037e038680e320729072b01c300e30071e06f5038a81cbe0e3a04ff213f92bb211df44db01370138c061904ef030680c340c360bdf05f6d16fc05c0023c211e908c807d426e909464be405f542f5a87d00be907e084a321f701fdc920909ba023b908c808c605078168812cc8aee426205be82d881fe818ee05e60bd6a1f4026e808ee423d21190bd74251918ee05e603c40482426e808ee423d21190118c0a0f02d10259915dc84c402df017485c5c33292f4c84640477215d826e895f10cc109464665216882e94179543350335c0ab20cfe09ba02bb9158e85c60262013085cdc1a00695449fc34c45e0d0b62178547b321f51146c0c6e0bc6055b499ac31dc0bcc098b04c7811e90ef085d417171209064f066084a3233292eba177d43a105d643a541f582ebc05ee4ba885d9c2ed405f64bb722de90b880c5a0320231f9146c0c3f1ed507b647efa28d818b619020d948680036316f482f722b58266886404320a1a690bfc0d0706cb85f68ba9971284a3233290ec00768433824dd02c8c88ee45e5023184b345d4418b45cfe1b4c8daa4340034280d3006c8099a16f4825121991175605d605d701f600fe28bd649ba057b508ac23ba2e2487d60b9aa3add0ed08a3605bd217100c848c3f1d9705ee4b93a262c15ac13344477219090d308456061f82ffc0d00171746bd14a782f725bd10d8c8d8e434001a081aec06d106bd816842dde8a360321230fc17fe149807efa1fa90b882dea0d0006c6266b05ee42fb21b291b2c8d97434001a081a0e06c6068d01aa40da4069a035201f5813fe16fd463703adc1ed69334266b04004b77a28d82de884c602b304cd10a20840608d90bda45eda2efc176e16301fbf0cca47b3031bd0cf219c20802894645ef233290bb005d902ed0337c1d36076c079303ebc0fc807fe04ad833582ce686fc46fd237ed0dfc9616437001b881b8e0dca0316036fc0ddc0dff070501c281c5e0e3b06e7838180e54071a072d020a91056046104db811e111dc8b7e04c5815d80adc05710266014211df685024b43058912cf08bfb0b21218200c1205c402e701981108e8fda424085a502d48863405c705be8200217b90c808c7e42b4830ec0bec86ca46cd21a000d0c0d2a0685824dd1274884b0819040042f7236990da886800683833fc0d9406b90206217d9086c0c3b02c40b2e85ef218c816b4161f4423a276c0a328c2f030c01981193c8a5705cda14e4493c31dc0bcc162445c5a1748b214100517bc89fe427f2576423be89b704e3027780c320c36030d01ee1105487cc451b02adc0dc286e206ef01c600e3c05be07f5a2dfc18dc1650423201fc918bc064046d321a001a8e06a82be108ee42660249c5cdc10050dd48dd743700371c1b7e0dfb2b050bde4b12058c10c3213fa08028bde45f701370208609fe4415237ed0dfc961642308371c1b94060806eb8396811dc8576198f040145ef2587d2c4809fe427f226dc186c082a42df21b850dc41c6218ee0dfa4b0b21b881c9e319e17bc91df05fd227f922f41c8a0d8c0da602f622d98320410050df88dfa46fda1b800dc40dc706df838181bae082a4230826dcabcc17b90c808c6a05db817d917fc19da08028bde46652579010548dbf437001bf00e520e5604ff213f923be89b6026e01868247e8662466b8c9e84ff851182d0a1a006bb417b90d8c8d8e434001a080d940d7b02fb2316c2d4425191994846104db827f91bf495d64371015380aa00e060a1109fe427f2276c8efc10050df88dfb43700371c1b7e0de706eb9592889ca30f80d948680035a035e80b00169a0aec331a1b8c8dcb46e381b98ad8c226c3ef410050888089b022403e981fb40fde0747820a91b7e8dc646e5a1b801b8e06e6072b0397c1c9456ae227285d00365249305edc2f791994923f49048195819540cc745fd2326833842f7919948e3b039101cb8172e8bfa4904832a809b8067044ff232680dfc8cc746e50e5a841524dd008c223ba08028bde46652322c0c8c0f5f4331239591cb486e006e5036fc0dfc1339105506e006e381bf01b8c0e4704ff220a909bc2fea0a18857111dd089b0ecd072217f506e01cad137411dd051e051f8f4a844d811303bd4152015143bba0d908d0a06d5149084ed082a8200217b90bd88b67062f019011b4e868206b5035ec0b4c85a845ff820d82c042b380ac829ba0bdc8c3b061f817d90d9486800363036982920863c2a2d04004467850fc0818843911d70dbf4370a1b800dc407020705828590ad81462080088eb425c224bc105c1106080085ee4637031a80c6c063c0a5621ee50bec8c3f05ff02edc0cec8fdb45670159015560aaa05538226c117685220a7e810081f3484ea23e305ec42f082d980b508d7a46bda35f90d000682068501a601b3e0dbe28d105ee461f817d90d94868006bd02edc17b68b2602f622d982d3412890d300bb702f62178416cc04a942d3212d81afc867646850dbe844321008221413b0157e04fe4a1c8a2f8200212890bdc8698062f019011b4e8682034e035a81af60bb702f622f6d0b5285e1059302ffc09528aab025c210702c0435d80d8006ca02d014638200212890bdc86c646c72363d0d90868003410341c1a140cff034c035d80d8006ca036f01b401a3e0daa02d0044e411d49463420b031a80c78040c46232213817fc0b6e42f0812a5285204b60ced040042f7230ec187e05f64365236690d000686068d8342c08e888ea420b021a8206417b918d4063c02fb22ffc176e16a60d3004a942f082edc2f6412890bdc85e105b3012a50d348d0706cb817d917fe0bb70b4d04a24a47a17840952869843400369818bc19020bd88b4b05a5019010b70941f1b4d0aaa0a0905ee4320217f80bec8c1e0a3fa4f890d02946c1a0d06644a3b21b050d0406990a3c019d02f6412890bc251ba09448b6f42dca16810bc206bc4685034d80952896e26230682068381b041aee4c36094484a94a1482aac28882f6e287017ba080084a242f7233fc0d300d76036004f88081885a00a18a213816dc8da7436a22dbd0bc206820683831a8285204a9436f0361c0bec8bdb4555831680cec86490ba305ee431e019d90cb40bfe188d040042512233c08d24ef616d60bba0bd9117a1c150b6f4320230780bfc17da0d20868606d5817b90c8286424635112a825122f6d12d624ea0a301ee60944869805dd04a982ce22cf90b0c061c0320a4c406d345024475c1a003604251910548dbf46e321b801b8e0ddf06f504a002504148829b41005128c8710471321b801b940dbf06f381bc822bc20aa266033fe109411d208008cff020624cb910944fb208028b06041f02cf909428e2646e506f282a104cc09ca444e8415419d05edc163841541b190d908680068501b281b544f7624d01002095290061b2f0c6b22550530148d047446d5a1a183484100108680438081907164371071188ae882a88b313748200221bc10ce10320992099612cd1139265d06e20de10e0643710dfa82cf24f385bd41b190d0006ca098393b8824e2341c34b42c5c16ee859e49740e2f86fd84fe82ea01330212a4d2e0d908d0a06d5132e824304a1826084a0824e225e85ed4100513fc84fe44dd013b8415412a5115c1032080288960223082a82f72363d0d908d07068501a881b544eaa0bdc8d1e43482341c0d0c06a206d5827c913e686424320a18480c0417da0d204e62080084a243652365d1b348680068381a181a36069a0685823a911d688af022c92fa8200217b919fe06ca099721b511a0e06a204f9a27c9135409ab0206227382fb41b190d908680068501b281b541307265d04a94241093a858d0b7a825122519119604700513a25991576096709531367128d094649b2a237816340b7a4717a1c610dc006e2037501bd0205c84ca04cb89668200a251926aa102e42650265c2584096646f3a37a90dc00dc707158371816bc8b06105504014375237590dc006e206df81c5810548b0602310b5e8200a41ec219a20aa09448da646d3a1a000d040698034e04cd0095288ba09710401441f01084142e85700a1509b713fd0680068d88eb8238851885db8bdb825121318131c12a60d30868006d30317c3214190913e686d4468386a2842b106982a90135015ae86b0435921a001a0e06ca035104c1c4f7c197925e81b5209448d4b03580141115ae850042ae0352909528d0a1a6d06800d6105d117b7068006bb01b000b402dbe0d00068206a381a980a00281e0bdc861e252309fe44fda14784f341a086bdc1b191b1c86800341035d81af605a10b5104a94233040c892606ca83632492c36442ab825d4341c6dbc2ef82d8436a91a141b221a0e363e13de842613e70558142d052113fd068003540a27859f21b8038844ab024120cc743270f778200a251917bc8cca464581918191e0f8a43e724b5c094092940943040146efa1bc11bcc86e0037101b981b7e0708072d820a90cc2890e02b90a5e89029083867fa342d0d00068606d3036688ae410052050251a19fe1032092204a042192377d0dc01ba208028bde4840211e90dc00dd743910371c17f486f1038903038094084300b390cca49048331d198c8c9a0655867088d006da82502377d1bcc86e0037301cb81cb648e6080085ee42730272c0bec840c46cd21a18685c371c1cbe4826123c048604871026831005f686efa37990dc006e603970396c24120caf198d0946425021285123c090b12cd09ef4503a47bc350c247c4b341a006d3435691ab686800341036981b2c457209240ba609410b8a023208f682e2011c423d41001131e0ad7435821ac90d000d07067f81a8813e4886b021d040c892f027bd0d4086a243400341c0d9406d422b90400492a845710d948d9a434001a180d400d0b249d040046d321b510d000d07067f81a880818882f13e506800d8d0680068501b281b544572123e1282137609ba05fd2277c415435990c848d0a1b550dbf46e321b801b8e0e56072f848246634100517bc923145fd2217c0e44916a0941040145ef248740ba809fe48cc02fe909bc0c170415236fd1b8c86e006e3839581cbe1209198f082a423009668230850882ea1199821b021d820644824577417b90d6086b1434001a080d940d170353017d908bc062e14170daa456ba34286b34259911be45c219948cfe033f0670826c0a4e88118e4788f70d8a85ef22fe9238247fe0dc01baa128c8bde45fd2477d1c8c8e47423701b881b8e08ee4705837a8118c0a0e22db065114d50da60c8506820d4d06821b2d09ba04dd91db88bd882a86e38e4784a321ba91bac86e003710379c1c0c096642ac0508832805f68200a2f79136e04dc041522fe91b9686e61c95040144a3231dc0bcc09f7437e237e91bf686e003710371c1b7e06e806f3838281b9e0def06eb81c68236c082a423711bf837521b80391423b908f491a744630119012cc8b8b4247016e821941005128c8c7702f301184226c88ee447b2108808e208df05c5a25990b58055809750946447721465118c056212cd040208bd0dd711ed05f6434006ca867fa1a00687c281d0a08863008bd11682319040144a321c891c8e8e4a43700371c0dcc06ea06ef837a81b96460208028946437e237ed0dfc86e006e3837281b7e0de706eb81bc8105484a04250a20f88b8c1bf027f436fd0dc01bf20a088642435321a086d3c25990a048deb46e507018485913084a32379c1c14096642b10a2e839121b806efc1b8070541bf120b686e01bcf09db17f507224723a1b801b8e0ddf06f501281091c259a228017ba18d417da13be2fea17bc8c4e06250bfa8200217b9165e8b2e48a68184408188aff0bed0b87205d05ee467fa342d0d00068606b7836981b340b2e4320a19090c2206010bed06414321231a818b617da13b413fa0dd486e01b7f05ee461d030f82fb4251908c2084744772242c11be259a12cc84c111dd04a2433222eac0bac17b218b417da080085ee422602268201c851c086b043e808188cff4340a34191a16868003410341c0d0c0d3b0350035bc1b4c0d3f06b701a681b3410d9486e817040c44064143212440117be06010301041a513e684f8453d82c5918dc275e0bdc85f64309013e113e48a7f09b5040042f7211301134100e486b0103119fe8d064685a1a001a0e0686035a035bc1b4c069a06cd043650b8206220320a190920da062e086e817d90c22058120d304a24332219a00cd212a6094487ec03e904a98200217b90af0057907cf03eed200a906943400d6f8200a4308094286f143792371c1b940dd70713023d908402cfa0802883e0211023d9210a2cfa0802894645ef2179809408ddf4378a1bc91bcc86e006e3837280dcc0dbf071d81c800e440dd7037f0396c105489fe427f220fc09bc08f6447722fe90c340c3605cd23319130e0b76033f0bcb84a3223d908f488c7046d89668200a4228094086f143792371c1b940dd70713011e910bc167a0802885b0218011e90b3c8dd746e3871285ef2312c188e2fea080286ea06ef811e910b612821b7e8dc643700371c0dd40ddf06f50128109428946447b211e9097204c112cd05c00318064285c50160859f417040c44165a08028bde4826a1b801b7e0de70391020a920b609fe4313018905fd41005128c8dfb437f2371c1b940dd70379012810942885b0247023b90972259a08028ddf037e0128113fc89f743120217c208620aa1b941bfa17bc8dbf46e5a1b800dcc06fc0725027f90c4c2fea08c4090e0250a2f791bbe86f0437001b880e440dcf05fd21610423c1005128c847a447b2237808e004620463820a912cc8dc646e38dea85ef21ba91bae86e006e381c881bf609fe44fba30b8189c2fea17bc8cca43148315c0a121eba080289464453811504774100109448f37079d01e84081884a946832341c34d4100109448cff034c010311f8e12a6

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20627 24722 == neg 32 ||| pos 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| pos 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 106 ||| neg 107 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20627 24722 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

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
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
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
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b62 : CertH5.Sinz.extAssign p w 62 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (61, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 61 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b42 b43 b48 b53 b56 b62 b64 b72 b96 b106 b107 b124
