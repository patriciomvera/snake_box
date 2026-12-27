import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 10939834499) (leaf 13087318147)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))))) (.fork (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 37934023614467) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171)))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 39035280089091) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 117877573070759544562450567)))) (.fork (.fork (leaf 1122313) (leaf 22541129293831)) (.fork (leaf 40133315338247) (.fork (leaf 40133852209159) (leaf 40134925950983)))))) (.fork (.fork (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40133852274697)))) (.fork (.fork (leaf 40134926016521) (leaf 92919001325703)) (.fork (leaf 110512261111943) (.fork (leaf 92919001325701) (leaf 110512261111941))))) (.fork (.fork (.fork (leaf 92919001391241) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 42332338626565) (.fork (leaf 42333143965709) (leaf 81000834017453136196747268)))) (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669))))) (.fork (.fork (.fork (leaf 112711552868493) (leaf 95118293049477)) (.fork (leaf 112710479093893) (.fork (leaf 112711552835717) (leaf 112711552966797)))) (.fork (.fork (leaf 119691183116071077963448452) (leaf 1171471)) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727)))))) (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 25840603750407) (leaf 81605370723245044522893318)))) (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175))))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 96217938911367)) (.fork (leaf 113810124955783) (.fork (leaf 113811198697607) (leaf 113811198828687)))) (.fork (.fork (leaf 120294539230241169366663302) (leaf 1187857)) (.fork (leaf 9346855575561) (.fork (leaf 18143082831881) (leaf 18143082815497))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))))) (.fork (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 1220629) (leaf 46732801187861)) (.fork (leaf 46732801122309) (.fork (leaf 83417800140907063963435012) (leaf 86321931657349)))))) (.fork (.fork (.fork (.fork (leaf 117108525703317) (leaf 117108257235077)) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 47832447049751)))) (.fork (.fork (leaf 47832446984199) (leaf 84022336846697872777953286)) (.fork (leaf 84023517438318590189256710) (.fork (leaf 87421443301511) (leaf 100615985504407))))) (.fork (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 122713866717090412655427718)))) (.fork (.fork (leaf 1253401) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210760))) (.fork (leaf 119307280507029) (.fork (leaf 119307280507017) (leaf 119309428007063))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307280490633) (leaf 119309428007061)) (.fork (leaf 119307817394313) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 2080612379))))) (.fork (.fork (.fork (leaf 1946378259) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 2080595987) (leaf 2080595979)))) (.fork (.fork (leaf 3959676955) (leaf 1812094987)) (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)))))) (.fork (.fork (.fork (.fork (leaf 10671595675) (leaf 10671579275)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467)))) (.fork (.fork (leaf 14698111115) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))))) (.fork (.fork (.fork (leaf 33537051025421) (leaf 51129237069837)) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805)))) (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52229017165851) (leaf 17044242358287)) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343)))) (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))))) (.fork (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))) (.fork (.fork (leaf 35736342749201) (leaf 35736342732817)) (.fork (leaf 35736342700049) (.fork (leaf 106113677910169) (leaf 123708011454623)))))) (.fork (.fork (.fork (.fork (leaf 106113677893785) (leaf 123708011454621)) (.fork (leaf 123708011454617) (.fork (leaf 1335331) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29139809902597) (leaf 55528894308389)))) (.fork (.fork (leaf 55528894275589) (.fork (leaf 88255274378863047984037892) (leaf 88255274414894044026257412))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 125905424130181)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125905692565637) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (.fork (leaf 30239321546759) (leaf 56627600613383)))) (.fork (.fork (leaf 30239724199943) (leaf 56628540203047)) (.fork (leaf 56628540137479) (.fork (leaf 88858040197222780681601030) (leaf 88859811084653856798556166))))) (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 127005338427527) (.fork (leaf 127005875298439) (leaf 127550160291368085226799238)))))) (.fork (.fork (.fork (.fork (leaf 1384489) (leaf 22542605918217)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 92919941079177) (leaf 128152926073696271925018760)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056))))) (.fork (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 103915460059301)))) (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1433647) (leaf 61027123585039)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))) (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 105015105904783) (.fork (leaf 131404458746027) (leaf 131404458746023))))) (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 129968307114531869905174670) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446953) (leaf 62126769446929)))))) (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 106114751783081)) (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 106114751733905)))) (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 33538661834789) (leaf 64325524299827))))) (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)))) (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 1499191) (leaf 65425170161715))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (.fork (leaf 135802505322647) (leaf 135801968320663)))) (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))))) (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558569) (.fork (leaf 66524816023607) (leaf 35737953542185)))) (.fork (.fork (leaf 66524816023605) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719513) (leaf 106115288604825)))))) (.fork (.fork (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 1548349) (leaf 35738221977629))))) (.fork (.fork (.fork (leaf 68723839311925) (leaf 68723839311901)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)))) (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))))) (.fork (.fork (.fork (leaf 134804600693310393056346270) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592289) (leaf 8657575999)))) (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153)))))) (.fork (.fork (.fork (.fork (leaf 4362543137) (leaf 8657575993)) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))))) (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559201)) (.fork (leaf 17248559293) (.fork (leaf 12953526433) (leaf 17248559289)))) (.fork (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (leaf 1613893)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))))) (.fork (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 55530236715013) (.fork (leaf 55531042086981) (leaf 112713432342661)))) (.fork (.fork (leaf 125907840311429) (leaf 136617030286623793684693124)) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 47834058006599)))))) (.fork (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175)))) (.fork (.fork (leaf 98531217821735768159698950) (leaf 127007486189767)) (.fork (leaf 127007083520135) (.fork (leaf 127007486173319) (leaf 137221566992414602499211398))))) (.fork (.fork (.fork (leaf 1646665) (leaf 57729259987013)) (.fork (leaf 40136939708425) (.fork (leaf 57729259986953) (leaf 57729259970569)))) (.fork (.fork (leaf 57730333745161) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 137825513366366805143617672)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)) (.fork (leaf 1679437) (.fork (leaf 59928551710789) (leaf 51132727140421))))) (.fork (.fork (.fork (leaf 59929625468997) (leaf 59928551661581)) (.fork (leaf 59929625468941) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)))) (.fork (.fork (leaf 100344827885064449117683724) (leaf 130306155323533)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)))))) (.fork (.fork (.fork (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)) (.fork (leaf 1695823) (.fork (leaf 61028197523471) (leaf 100949364644900102929465414)))) (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 114912858267791) (.fork (leaf 131406606508239) (leaf 122609573945487))))) (.fork (.fork (.fork (leaf 131405666967695) (leaf 131405532717255)) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)))) (.fork (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158))) (.fork (leaf 1712209) (.fork (leaf 62127843434569) (leaf 62127843434513))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62127843418185) (leaf 62127843418129)) (.fork (leaf 62127843385361) (.fork (leaf 123709085573325) (leaf 123709085573321)))) (.fork (.fork (leaf 123709085573265) (leaf 123709085556937)) (.fork (leaf 123709085556881) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))))) (.fork (.fork (.fork (leaf 1744981) (leaf 64327672045651)) (.fork (leaf 46734814781461) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))) (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 134705007206611)))))) (.fork (.fork (.fork (.fork (leaf 134704738771093) (leaf 121510330671253)) (.fork (leaf 134705007206549) (.fork (leaf 1761367) (leaf 65426781003847)))) (.fork (.fork (leaf 47834326425623) (leaf 103367511432038939215151174)) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))))) (.fork (.fork (.fork (leaf 103367511432038939215052822) (leaf 103367511432038389123694614)) (.fork (leaf 135804250415303) (.fork (leaf 135804653068439) (leaf 135804116066455)))) (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860602721072089448598) (leaf 1777753))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48934106603593) (leaf 66526426882133)) (.fork (leaf 66526426882121) (.fork (leaf 66526426865737) (leaf 48933972287513)))) (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043033) (.fork (leaf 136904298930389) (leaf 123709622493337))))) (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))) (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718556701)))))) (.fork (.fork (.fork (.fork (leaf 105181121531399715726917660) (leaf 123709890928845)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701)))) (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 139103053652125) (.fork (leaf 143871470688569400049107100) (leaf 1826911))))) (.fork (.fork (.fork (leaf 69825364418591) (leaf 105785658228184424664186958)) (.fork (leaf 105784551419033653416149022) (.fork (leaf 105785658228184424664186910) (leaf 105785658228184424664121374)))) (.fork (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 144476007398866557538582686) (leaf 123710025212121)) (.fork (leaf 141302345490649) (.fork (leaf 141302345474265) (leaf 141302345441489)))) (.fork (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968))))) (.fork (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939)))) (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067)))))) (.fork (.fork (.fork (.fork (leaf 6913024035) (leaf 7718396003)) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (leaf 6644326435)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))))) (.fork (.fork (.fork (leaf 16309330147) (leaf 15369789635)) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363)))) (.fork (.fork (leaf 16309379299) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))))) (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093)))) (.fork (.fork (leaf 130307497681061) (leaf 134705544192197)) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 1892455)))))) (.fork (.fork (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227))))) (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 1908841))) (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 62129454243881))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 62129454227497) (.fork (leaf 66528037642313) (leaf 62129453998121)))) (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 147498100659037338362216648))))) (.fork (.fork (.fork (leaf 1925227) (leaf 61030211084387)) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755)))) (.fork (.fork (leaf 67627146567723) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728683) (leaf 1941613)))))) (.fork (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 68727060930637) (.fork (leaf 110016824868412175078228012) (leaf 139104127590573)))) (.fork (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103))))) (.fork (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 110621361574202983892762670)))) (.fork (.fork (leaf 140203773452495) (leaf 131407143362735)) (.fork (leaf 140203773255855) (.fork (leaf 149311710749391465442230446) (leaf 1974385))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129856946281) (leaf 62129856946257)) (.fork (leaf 70926084186217) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))) (.fork (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771))))) (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))))) (.fork (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (leaf 68727329169461) (leaf 64328208916533)) (.fork (leaf 112434676557187077582389300) (.fork (leaf 139104933028069) (leaf 139104933028053))))) (.fork (.fork (.fork (leaf 136905641205973) (leaf 151124878140404171691163828)) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975162455)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826975162423) (leaf 69826975031351)) (.fork (leaf 65427854778423) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014)))) (.fork (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))))) (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310323415) (.fork (leaf 140204310323383) (leaf 140204310192311)))) (.fork (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790)) (.fork (leaf 151729341059218685667492022) (.fork (leaf 151729562420147570182111414) (leaf 2039929)))))) (.fork (.fork (.fork (.fork (leaf 66528440393785) (leaf 113643749955258445950943320)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 136905775554793) (leaf 152334099125940578825207992)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))))) (.fork (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615731) (.fork (leaf 8389615675) (leaf 8523833459)))) (.fork (.fork (leaf 8523833403) (leaf 8255332459)) (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17114833147) (leaf 16980599019)) (.fork (leaf 17114816747) (.fork (leaf 16846315739) (leaf 16846315707)))) (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))) (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261)))) (.fork (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757)))))) (.fork (.fork (.fork (.fork (leaf 139105067180253) (leaf 139105067180221)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423))))) (.fork (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889525313) (leaf 70926621089857)) (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809)))) (.fork (.fork (leaf 141304224555201) (leaf 141303956119745)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))) (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (leaf 4227333)) (.fork (leaf 4243717) (.fork (leaf 4227341) (leaf 4243725)))))) (.fork (.fork (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4292879) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4243733) (leaf 4210967))))) (.fork (.fork (.fork (leaf 4227353) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4210975) (leaf 4292895))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4276519)))) (.fork (.fork (leaf 4227369) (leaf 4276521)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907))))) (.fork (.fork (.fork (leaf 4309291) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4276531)))) (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4276533) (.fork (leaf 4358453) (leaf 4210999)))))) (.fork (.fork (.fork (.fork (leaf 4260151) (leaf 4276535)) (.fork (leaf 4358455) (.fork (leaf 4227389) (leaf 4243773)))) (.fork (.fork (leaf 4211007) (leaf 4260159)) (.fork (leaf 4227393) (.fork (leaf 4292929) (leaf 4325697))))) (.fork (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4211027)))) (.fork (.fork (leaf 4276563) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4342101))))) (.fork (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4342103) (.fork (leaf 4227421) (leaf 4243805)))) (.fork (.fork (leaf 4292957) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811)))))) (.fork (.fork (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227437)))) (.fork (.fork (leaf 4243821) (leaf 4292973)) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4292975))))) (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513)))) (.fork (.fork (leaf 4243829) (leaf 4260215)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325753) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755)))) (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223))))) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))))) (.fork (.fork (.fork (.fork (leaf 4407687) (leaf 4424077)) (.fork (leaf 4489613) (.fork (leaf 4407695) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4473237))))) (.fork (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857)))) (.fork (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629)))) (.fork (.fork (leaf 4538781) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4473253))))) (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4473255) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))))) (.fork (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879)))) (.fork (.fork (leaf 4489647) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4407735))))) (.fork (.fork (.fork (leaf 4456887) (leaf 4473271)) (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4407743)))) (.fork (.fork (leaf 4456895) (leaf 4489663)) (.fork (leaf 4522431) (.fork (leaf 4424129) (leaf 4456897))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4473285)))) (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4407755))))) (.fork (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4407759)))) (.fork (.fork (leaf 4456911) (leaf 4489679)) (.fork (leaf 4407763) (.fork (leaf 4522451) (leaf 4407767)))))) (.fork (.fork (.fork (.fork (leaf 4456919) (leaf 4473303)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693)))) (.fork (.fork (leaf 4456927) (leaf 4489695)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))) (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4424169) (leaf 4440557))) (.fork (leaf 4489709) (.fork (leaf 4407791) (leaf 4424181)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335)))) (.fork (.fork (leaf 4424185) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))))) (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (leaf 4489725)) (.fork (leaf 4555261) (.fork (leaf 4407807) (leaf 4456959)))))) (.fork (.fork (.fork (.fork (leaf 4489727) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11543085067) (.fork (leaf 11677319179) (leaf 11678081070))))) (.fork (.fork (.fork (leaf 12080021515) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915)))) (.fork (.fork (leaf 1138747) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 13690830859))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13691347020) (leaf 14362001419)) (.fork (leaf 14362435670) (.fork (leaf 1794059) (leaf 1794187)))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))))) (.fork (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))))) (.fork (.fork (.fork (.fork (leaf 1335443) (leaf 11543085075)) (.fork (leaf 11677319187) (.fork (leaf 12080021523) (leaf 12214255635)))) (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 548883) (leaf 1597459))))) (.fork (.fork (.fork (leaf 1204291) (leaf 13690830867)) (.fork (leaf 13691412556) (.fork (leaf 14362001427) (leaf 14362501206)))) (.fork (.fork (leaf 1794067) (.fork (leaf 1794195) (leaf 15033171987))) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 11543085091) (leaf 11544059948))))) (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))) (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))))) (.fork (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14362001443)))) (.fork (.fork (leaf 14362632278) (leaf 1794083)) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))))) (.fork (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115)))) (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95669054717996) (leaf 98967589650476)) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516)))) (.fork (.fork (leaf 13087637548) (leaf 112161729380396)) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108))))) (.fork (.fork (.fork (leaf 11543666732) (leaf 16308863020)) (.fork (leaf 136350985551916) (.fork (leaf 98967723868206) (leaf 12550783022)))) (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 112161863598126) (.fork (leaf 117659421818926) (leaf 14698266670)))))) (.fork (.fork (.fork (.fork (leaf 123156980039726) (leaf 11677818926)) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406)))) (.fork (.fork (leaf 136351119769646) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))))) (.fork (.fork (.fork (leaf 13087703092) (leaf 112162266251316)) (.fork (leaf 117659824472116) (.fork (leaf 14698315828) (leaf 123157382692916)))) (.fork (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 12080537652))) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 112162400469046) (.fork (leaf 117659958689846) (leaf 14698332214)))) (.fork (.fork (leaf 123157516910646) (leaf 12214689846)) (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950))))) (.fork (.fork (.fork (leaf 136351656640566) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107)))))) (.fork (.fork (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))) (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371))))) (.fork (.fork (.fork (leaf 16644530296) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 14362001475) (leaf 14362894422)))) (.fork (.fork (leaf 1794115) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 117661435084876))))) (.fork (.fork (.fork (leaf 14698512460) (leaf 123158993305676)) (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 13691150412)))) (.fork (.fork (leaf 16309125196) (leaf 136353133035596)) (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362173526)))))) (.fork (.fork (.fork (.fork (leaf 15772336214) (leaf 14362239062)) (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 15034179680)))) (.fork (.fork (leaf 1794155) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x800d5b0420601e3683b41001121c8fff2ace2205c119c048e03a903b780eea0eef03be03bed1dfe0f062a64a13b409dc09de2ab0877287ff956350a24075c03bb01f241f3e07d047d301f500faa4cd807d7a1a140b5349b2aa908b3f2ac4a3a9ea9343ffcab0a8ebe297e876587ff955fd0ef0077e666c016a43c343ffcaaf287dc07f3b33600b523fba1ffe557669850fbe82e4a3ffcaaa6556945d38313c0fac07f96a64a13b409dc09de2ab08f6687ff955881fde07fa03b201f440fbd5442aa0b557e0ab04cd8a093555847d383eb80b5205a803ec2301a9aa416a40b504cd807ff14b6ea64c17291ffe05dc030401f800ff807f842d414d510b520c061ff705ca432c23ffca9d6552a42ee817780c100664033281da00f0207e003fe01fe10964045d04ef950ed99b0058209c703feda0be4a2903d921a141facc15e0278c687aa93a1e5813bf5362aa48879103ced4d987ff954650924077803bf21e001e0e0784266c01e1913bf53461ffe550707f781fe40ff4076503e881f781f7c09df2a1da301c0ab04cd802c104e388fb084f1a09354f42a8223f1ea7ac17290cb0d4f546278315c0c580cc707fb933600b04505f297921fb10a200b06944f09dfa9930401441303af81dac0ed704ef933600b0454d30edb040047ff8102808720751075383adc0ebc0ec603b223b380ed454c94276813b81d5c8558287c510883cd52d387ff83b1c1df40fe743fb54c9aa522249e97a412c80b525259437e21bb00b0446942934ca48832c352c50b540b56076301df00f2a07dc03ee81fd00fea543b666c03fb90d0a051002c1012c80b5205c64737a1bb07710938ea5db0400683b81725a9488ba703eb01f9099b007fe4342812c80b520511a4b104006a48a10281d6e075e03b3150ed99b0060109c42301c0ed88d9e4687014401a4c42252a2f012ca8eb41725a90c85d207d3812c899b00ffa4342816a40a224426a433547943ba83e581f2e04b2266c01f61143e068502d481608271e531e1eaf05582a261515ca876ccd809c4236790da086d1450f834380d14068c069301a701a2e546147e721a140b5204b2290d21608271f09aaa5d286852a2e215f80b534bc2096405a9291ea13c409e51b9214fc54444259030180fcc8a1f0342816a4a47aca6102c1525d8777943d80f0a868502881089009643a1aa47b544103f331fd69cc41a140b520582025901444a51148f608028fff29cb81174a84a88ce046b0235c0924092603a883b7c0efc878103c2133600b044677293481e190ef48511a6af507602e5219611ffe540742ee017740cc80665076703bfc0ff0855829aa22cfc99b0058208ea119dc97fc52f243d923f590d0a4a2b47a7a1bb0096404f006ebc68787ff94fac0ff40764077d81f441f7c0fe729c9213800ab05240666c0160814ae0a5e02988299826aa945a0370a37191a1c068a035201a24a5ae52d5a093065869eba16a816ac05ac076301df00fba07f629efa2cfc0ab14d5299b00582233b83fb90fd0868505830144651f42439a792848d03ba83bbc1e0c53cf287b0785864f81a14844805822979a12ca92fc17290cb0d39d25710156099b0539e434294ee918ae062c0663816088cee4c00a6bb535469d421608271e467707aba3d190f9a84f005830144409643d194391216801bbe0f9e439cc1ed82c104e3ca7480a1fa74107a443d6a13c00a234b52a5e084b2a4d107d8a5d90b3f02ac13360a6a885a91ffd0681a72704014208812500ea94d5695cf33621ffe07b069c6a1e640fc047520800d0770200224390b928caf47ff94d6c23a88a7e053f815000a84077803c883e580fbc8582025914d8908580abe435d235d91aeea440468701a200d14061a069b01b840d8c0694036d032fd260e11394463a42540cd00cd629af091fa3fc048510b5205119083092f0b1d07ec42884a278200a104409280ebea61304b202d4c23583b45309a66c0117413be058223401417c23a852d3299014d151f2e07dd03f114c640965198e0cb0d3394332019941ff6cbfe03d923f590d0a04f10259016a696b41961a64e532d42d502d580b5807e847f721a140a200b0602d4ca3ea9943136d945085100278d1afa98cd31b824a81f611eae8685028814c6409654c7a0868453e92fb04f12540245a1dc45198d14ed4bbe167e5315666c016a47d7c277c99b0531043b30160a209d0890844a52d32985016a40fb14ba60b53438a08028fff0209020980872092703a901d700eca8ed6076b94bed99b005a90edb09df297b215f899b052f30edb4cd803b6b49700a214bc20eda0785a5d90c9fa5dd52e44342d2bf82788f5f87ff03f381ff74b920b04138f03da21ea909e1442209640558296d81608271e505f03da3136c143f3eca09da04ee04ef141243da4520a333d057a343c4752134c12ca913c3ffc0eaa0770078f81e581e5e8f3603cf143c90d0a051002d4943c9193e09df02c104e3c0f1284f1025952198200b4a590872043d021f021f810fe075203aa01d701d7c0ecf0248812c80b94858209c79417c1d5e87606943a13c482ae4167692a27ad40dd80748473b83a1c0e8a0dd608450389c0e3806565dcf10980193cd24a42fd34bf8259111a08cfc52916923108a8a3314a2d0dd80e6f03a4850788acc1bf01c1e0e7787c54683a4bb0a1f293f949e90ea4526e4259013c488d121061d9e04b2291eb11a009e31f6ea0be138f084f909c90dd80e6f03a4949c10ec084b23b574a2a21f7525583a90427e92ac144409643dfea2f1078094eb525f02889498d1d9e4677a4b5466365671478509e2d56e0ea452578cc704f190830ecf282f82c183b052998200d0a4a91ec1444959cd35e2143489e0cb0c1570ed5a7ad41cdc8cce46eb033780cdc0e560ae105ca4f5a813a10bf8327a0e748e77437481bb00e6c0dff77454bf207ff933607fb41725a2368c9f2913a2e9c0ba8076902c1148a4a35e3b886563921050dd834f2038e81c800e92466345fdd1bc860393cf6331d486ca4348a7e03ae83bb80f2207c907df8277c0b04468328fec83b83c6d07a84ef810050b94d1782904a2a18150e054403af03bbc0fc20582282f84e3c97fa07da682f07ad8200a1729a3c2896e04b7812e01d4e0ede03cd147f10afc505f26c104e0a1c3429c437601d040e8a058209c79417c0f128f2660fba1cd91cdcc2614374837581d1e071103a603c3da3ca360d451b8185026ec19610ca81ef223380cce82ac145e4a34a51d563402301c0c02138846cf234381a4c4f97227b51c865638d35c8cc68bfb0603946bc7710c7f4437601c740e400749a37904d028d79470c8cc6cac76ab70bfb1dc421bb00e3a072003a491e7d0cb09d74421a81ba10dd48dde612f81ba41bac0ddf070b01d100e1346ba09c13eba0e7806564657309340a7c8cf702942333919bcb98e0b928766077f02e5c0b9c3b8868bd33d28a2f886ec02701198d08701d74421a81bc81bfe0e1e038901c740e40073e03a4826d817f606e843752377984be13760374837581bbe0e1603a201c240e78424d029f338619adf35cea2f484e08f3f51080f63057e9df3090e4657a2898144e0514075b01dd01e3c07ca03e901228196c512328a032b1c0f9cb4df2331a2fec27109d7446cf2367d0da286e8612f834380d10068c037483dfd0d1a06c506cb01ac01a2e0df6070b01d10195c8656462f031d87ab8040044ffa27f911cc04740261108d9081a84d6423604fe40a9244266772311725319062d090cb4df047301ed908d84d452331a3dfd17f613884284836791b3e8d0e034401ab00d6004fa427c213f918bc04ba0261032b95356135608584a6708842345d0d1834df036884e22331d43d1085850f3288aa1f2499b03ebea20e07e6079f01db00f0a0fce07fd01ff813be40ae02c104e3c0f6884d0a093040068822103266c41725a2028ba799b105c9687f2174a66c54388a1ec50f8266c2277c0b05048e0800840a99b10400440bccd8a878a1e4499b03cfea16850e204ef943900fcc076c03c283fe80ffc0faf02c104e3ca1ae1ed299b0858281930a7ea0e905c9686ba1748174c079a03f083fdca1b04cd81ff50c9fa0e750d343b503c180f394182a1968966075383b780f220582282f91708793410050b94d0ba453f02a18150e054403af03bbc0f200582282f81f69160c41571d7c1416e0fbd42bc790c8bfb285a142c50afd2b860800840c266c0f3ea0649287283ac327ca0f450a802c4142a5160ce6be92fd19be0800840142e4a1729195e84901c2022fec8dd650782838813409b763b1319dc8f2d09b2041fa4243212150cac8cae428f0239856b0aba4463b031b80840042a0667826bd1c2c86e9039d0178117be4faa453f815000a8407c05daf8edcc197e913062e1040042064e158238507282061336270ac1342830d33607e7413427d551a8824341470126c048646fb237dd0df88dfb4374837580dd80ddf074781d001cde0e8e1b1e35fea66c504887e3ca1e84efc694a0fbb079882ae0736473721ba41bac0e8f072b01e910cb0d04f430f0333916cf291e15ee857a445b8e794092c889715bd0a1f07ff93eb80f0a076c03ff03fe81fec845d04ef816088d2807ed423e012c80b10502c429d040190e9286ec06eb875d090c2c250459f82e1c17f645d90f554fb127d8216941fccd02209839405d085811084a07282f869b21a710d3c8d0e034501a300d7406d8034481b400dc85876a0088bfb09c433fb81b3c87c846870291c1a4c08c6626d811340f54cfb242d283f999f6686ec03904fcca331aa15589ac3be41e62a169409003aea626d81ea9118e844d07f321bb008800dff070381c801cde074921138ec667e642fec27108d9e46cfa1b411a1c06880345034781a4c0d66035b01b141b2c0da7036c01ac00d380dc60463a231926aa44db022681ea99f6485a507f333ecd0dd8072003a493f31577f3f1a0a7c9de3451b016f845a688fe265d090e4657a19610a3c0a4e0533a333909304b5406678247d110e8625465fa146911ce13f9433a027bdd764ebaa1285120645742cfc915ccad489034faa4537014e49d692f0e0800890e6760a1a149f2c843a043b01d980ed209df02c111a010c02138846cf234381a4c04616112810b236b41725195ecf4843050305c1dfc0b9704ef816089e94441345fd816a47710cac7248bb11a10b104dbb26c801bb01fbe842c03e2a1959195c8e0703900399c1cde0749063b031789ee44f6f428487bc853304c1d26d450369eb48d0e069301a800d580d7f036c0231d281a8440052f12a5d0acc3b806337b29080b5a363c049f211b009f81ef2121c8d36069f01a881abe0b062337a24b81e9c891f5e89a239c147e0b6f0280b2900252c2cfc958ed3760b928caf6788a18a00c540c5603c10277c0b044f3c459f92b1da79416a47710cac721eb3245d0b1006ec05fd875d188d08e6f03a4936409b7606e84375219591f1c86e906eb037d81c2c06f90743136889786c3b8052701498193cc69804cb012111ef6c110026b211b01fae84ba02a3027d90b1ab9bf1abd0400448733be908d00469020313bf08448466345fd84e219b204dbb06cfa19591dce8688063b035180d60145c53fd0b3f2563b4d784efcef89f97c29c82c111a509de28b3f248bb11a1958f298a9dd49108468ba1a300da2138802d4c663a77122998260e869c434501a240da01388967d05a902c41245d88d0bb886331a1bb017f6138846ff81c801cde074926c8036790cac8cae4687031781a3c0d26036283658118ecec826d1053e832c229380a4c0cce424b2333c125c944a1ffe0fef03fc81d901df609df02c111cf00fd2ceb56080b3ad03a4d3ac50dd80dd70eba489286ff8381c0e28072003a493965145c0534270d83ffc9d1a498742d303f799c8c8fff05fd84e2194328d9e4368a14c01a1c068c06930345c221008c6422681e993bc68f77430f0142413ae84c90f89090e4657a3ffc08581d74671821ba117f6060105ff04e210dd20d9e46cfa1b410da28e16068701a200d14068c069301b601b5c069c06e30345c260e1355237a82319118e844d03d3228d83bc6c24007bba125919ce04d6449f832fd186e04c90855a18950f8890930497819a00a13150e0cb08fff029f2291c149c052603e223339092c892e02db139089c968b3f930f498447ff816981fbcce4425f9265389aac2fec977d286608581d744374237790dd20ddf03a201cf021144e1b2717a1200127c8440271824e211b3cbbb10da144d697e50fff0657231781eeece2809c41135a59ec36790da08d0e0345034781a4c06b60362836580d380dc6098384d5658443ffc167e4ac76add05c947a701ea02eb410010b928fff04b30259c096804b5025b03a980ea8076e076f81e380f200795079721e600f320f3703ce03cf90d0a4ce745fd8144013be13fb02c11377112ae0a56029804c1d1a6c8d37434ea16a477108d0e0344034580dd80d7f035501ac01afc429c66f081e218cd21b1b42b24d0aa6c80195918ec09fe26dd8f17a6c581e2109644dc626de210b00b524d901e5a032b90cacb3b902432121518bc0c76023601e2911cc4d4504fb3336878bd37000b523b88437612f0d148f36fa0a684dba078ba14243c5536cd148e05a926c81097c0cac9d7406470edf5d7d43c5d0b523b8842c401bb01bfe0e070390039bc0e92429c66c8032b90cac8c5e063b136816c780b068cdf0658429f21478149c052604ff23339092c8d5f42da834380f148d2603560231d9b1827da0e8886e90374075d215341102550c13809aae8a2e0259135a40b523b884376037fc1c3c0712039f01d24978689b60787335cd199e1dd34d8d834381a4c40ef1f8a879295ccab978092c85b460f506584330014a109202e6345b3caa28216016a47710bcb41d898cee483f486ec0243212159a8a094e038e82398092cca88446f8cdf5933c3c399a84842c0259016a47710bcb419dc81bb0090c84856698811b011cc078a66a283c5d0a12d9c20802bafa423c9c46a68e812c89a5405a91dc421bb01c3c071204db134c428b44cfd4463afc54146e0440211f0792828f028f897868f17451b0ebe984be75d2195e8d364d8da34380d000d26035601ad80db00a67446321384355e18960a5404b22683a34d91a6e869d4d8da34380d100d1606bf81aa81afc3a8e02b2016a4771086ec214e22c180f24854680b34cfd46678774d1a1c0d261f8a81e49160c05a922344715832c216a40b103b8843760399c1cde0749214e2333999dc86a94687034987e2a4e16121c900c42280247d160c05be04972e5f8259014400b5213fb1dc432b1c0dd80f27614e2168099b6842c99b30b067a2d332253fd4202270b040042e4a3ffc193e06810603132f112cc0967025a012d4096c0ea603aa01db81dbe078d03c701e400f2a0f2e43cc01e641e6e079c0403812c8168d2b920b928caf6656a18a00c52065d032f01da40f0405cc05cf01968196e09df02c14bfca6552277c0b052fd298fa4c80265323b1a651c3ffc98f0076404ef816082906469405a303ffc98f48508050b014301eee8658663c330940b540b56033303b1c1df4079603ee81fd81f0e87e847afa13c4099204b205831320d0b4a4c120fdd48cd6574a10d4880c3ffc1f3e4c780fa10fff03be131e077dc160895a50f8e09644c70428903adc0eea09df02c10a0c24c44277c0802cc5626232233811ac08d703a881dd80f02078402c11316498ba85a2077bb29d40b780a1f25f942396572b29d40a1108d6167e05a526090ef7821c81d480eb80768076b8160898988b3f02d2930483b142d188cee4ae543b022858160d296e98404ae2261d21dd01f4c0582261f0d6ba331c2cfc0b4a07ce5ea6172e820022439985288cf023503bfc0b040b462331a16941deca8891c49b088c818cc20514942a8782c102d18984a4c1298492d9495cb466342d292b950a181eea0b94865845df02efc0c58062e03b503c180faa0582260622cfc0b4a07f24ac3864d42e4e2e524d0ba687c62753005143e10e807b3a75d10dd48dd6038c108001f1e8a1693110a1f90ab4694058307eca34a4a29a34a13789ad7819450dbc8dbf4d03234380d1404318d4705c945d348d187ff847500b04468203d831cf00fd2851025dd21e9909e04bc6429c814e80a680a3607bba14240f8884c925e8275d10dd086ea46ebb097d0dd20dd60376023f81c7c071803a487bac507d224975c03c820376012591c1c0714039001d24116f0ac2977c4b445d75837fc0e4007492080926d429f43ffc148e07c442848f7782e4a32bd0cb08fff259ea2cfc87f404f103d332dd5085825724884210c47904489243432343d0d12a4ee4cff926d40dd80d0e034401a281c0e0749069301ad80d8a0d96034881a701b8c130725c292d310a3c052605270299d092c8cce466b824b80b6c089721dea16c0127c85e205e342068487232bd1ffe0a2e051b0299d092c8f774677824fc197ebaf0448fa419c0cd0092f8a87090e4657a3ffc85a23cd15df2111fc260e44ae4463b11a90b4c0d0e06bb235dd48808fde435a01a200d141935068f81b181b2e06d406b70313996a80a6744a3033bc8adc98e7148d090e42e4a32bd09300cd70443a30990bc44fe696889d74424101ba11bae86e90376038fa59fcf2089124c9b5037601c800e93090688fef346966c8a7b2080a1d250dd80dd70eba4984a599214f0936abf2f1bff0fff027892c1d0a4c0a47052701f111ffe49845dc432b1c08581d74437603f790dd086ea46ff816800dd20dd6024b24fa185a23cd15df201d101d0c092e06bb235dd88fe4699434401a28260e0c5e07bba347c0d8c0d9706b712460463c3ffc958e0fde42d001e991ffe49845dc4210b03ae886ec09f430b4479a2bbe4212f837fc0e401de3435d311fc0f88853e467383438260e0a36024b224fc31cf15ba0b8a8a7b0b890b4602c1394482c143e38d7e0287ced54160a340410058538c665037601bf00e14070c073b909408316848644d7b19aa4c2d1fb81f5f2b428d008c060ed90ffa03ff469ba562a23380eea4ac8437601d265414375e531d2a097e5e1d2694e286ec0390039bc0e924a9643a223a390dd20ddf0374037ec9540caa543a881dd80ef00780078384e211b3c86d04368a34380d14068c069301a701a2e0b0603bd2277e344d298d0a240eb7953b06707089046c127d4680254da14481f2c07d695014a634200a235811ae1212160c1faa94f44a9347cb4a82a548a3ade54152a3d0a252a0a950e908a439e2377c1bbc4a6425404a63a50d0496832b232b90c8c4a8143eb1291a531d29ed1f4e3d1944ef813c4271e3d5e94e619620ea2077603bc01e001e0e09df234a3cd28667233789b0c375c0df80e7703a28100594cc1d74084501959191f04860a251cbe11ac08d7846d07d60eba472f858334e9875f01de00f920fbf02c111a6a341c1005087c087e03ae03b3c0eb485820a4191a501d5e87604278908e91c4c8e274374837580e6c074882cb41670ef506140add06e846ef21ba41bbef31e0800841912f504004212945c82e5217110e6c8e6e4737a1ba41bac06ec072b81ce81cac07450845032b90cac91b502f0244580bda15ba1bff288283750592160c3f5a160c1eba0d0a065543a221d150dd206ec037f039bc837442960b0409df90ab0b072087429f82943b7d87ff81fe00ff4076507df03f9c93668b3f09c421b410d14069c06e304c1c26aa0fff24c301001121c8fff24db01ec184a086ec06ff81c800e9249b5060303fd98202412642d3036791b3e86d04368a3f791a1c0688034501a308d280bfe068f034980d580d66035b01b141b2c0d46035801ad40d9206ce034e037181a2e110804632231d8dea07a664e6214780a5209460ef1b04c119ce0aa6021203ddd3c260a46616c05988200224390cb08fff0533a28b80930053e4855a221d148e0a4e022701284083407c446672263c199e04fe428d227bd28ac13823ec425780960125a1ffe499444ab829ec0a78095e0258012590dfc8dff5d8981ba40dd80ff6470b0375c1cee4250034087ba10c0007b046cf2367d0da08d0e034401a280d6c06aa06a7c99187ff9261c180c3fda1ffe09af6335013080f888f77451f0405825504106168d0f8e0a23261209e41e9a207708ce8fb084e024a5925ed8202874943764892a1fd30b462a041001080285c94657a3ffc09e2489259228c45c67723b131c2001bb0090a848661290125975f408e602360ac081eee853e449f823b80f888fde45170209d0a12041402d005c9c326a194e09aa831390f4c9de34673832fd316c10670334010350bacc2d142a9221f87ff82fec180e060105ff04e211b3c8d9f436821b4509e24892468701a200d14068c0376034980d4006ac06a301ac00d380d1703a484c1c2210410104632c45c6772044d0242a1219854c29cf0473011b01eee8656465721f1118ec0c5e0284924682156844e051fa39285178424cc7450624855c10050b9286586466a1fd00b9c05882468a1a1491a68bfb0603813c47968324519dc9224976260485424330a980dd808e6023601ef10cac8cae470f01c481cce0e6f214e231d818bc0b0603f5319bd55fe04900497024d8126e049a0413b07e969a605c655cca108008f2042a028f02bb80cdc07c55d96a142409b4b17044dfa1a2809740694036d0ec35281a8d0e052f2220a331b1cbda6ec3fe96b5a0681060332f382e4a32bd915c8628031501fd40b1048c303ff2d6be34b41a1409e23cb419dc9224976260485424321bb008d82b02214e2d3c8160c0fd76337a15188e88092e02c6ace91d86c19618d28489142d502d580b5807e84200a2c180b8a87364737239bd0dd20dd6037601ba01cae0e56037e01215090cc8950413a1071040c10050850085615ed04f183eb05882430a1a14911604f12338c3ef85fd84e218dd60d9e436821b451a1c068a0346034781a4c06c506cb01a701a2e130708840231d09e241f55e5a0c914762633b9037601215090cc2a60733839bc195c8c5e238a8100569d22aff2337a209d125c2ba44443a333c9fcd216117f60c0603f6a13c489b6466520b3a1bb2127d198d8ce604f1790d065847ff8313c198c0ff703fd31a500fd8c84407ff21a04180c468205a3097714c32c5212211068510c922c1a33f520ed189e0f0607e383fdc271e3d9e080085c947ff91fd114fe054002a0815081ddc07dc03ef23efc1f8c080f05cf81eb190188bfb060301f990d0a46eb2407a34380d740d7f1a6e015799028480d452b04c1d117c0d37434ea1a201a2c06aa0354116f831011c540fb2c0f6445f856c869b04c1c8e2b03da195ec7f9434291cbc69b8055d435d235d91aeea440468701a200d14061a037081b180db40cbf493c913983f321a04168c394442860f6fa3ec31f6c8fd8c7e843be01e15180c0b468cc707b447af830186ba7198e0b928caf49bb11f7d0ba2060a060b03fe9180c4e4e28f487f503ff31f6a34b41a163e9d19cc8f3ed6be1ffe0fef03fc83bec271e1ec20800890e47ff91e7d119e04680234811a80ef80efb477f01e08100c0406024411f0475c2c72f69af0bfb09c431bac1b3c8d9f43682d35c1a1c0688034501b141b2c0d86036481b380d7c47a042a30163518bc0cae43a221d191d1c86e903770377c0ee286e8039d01c341bf604f269a346ee8dd1040042e4a32bd8e728bfb239391cb58dd646f863b321828182c0c1703060d3740f62854623bb044208efe8d0e069b11a251a4e8694434401a280d800d7702b62157908844fea1a4c06ba06bf842540abc856c5fc482a980884442e121c86864687a1a251a1c06880345035fc0db006aa034e0fe24281a891f452b81140272424390b928caf634a218a00c52062a07b32d3c80a8c474943432343d0d128d0e034401a281a4c06c5036481a70162c930705af0fc55212e8ab60597a12882cad1d1021ac8d36468701b163a0c349d0d1006c602c6a11b00f5084864279311787ff83fbc0ff31a521ffe4734239883fbc0ff2c4a60fe807f508e70f5fa331ad56d8dd6b57821150fff05fd91c901fde07f909c707b083fa01fd4271c3d7e8e38471a468ba1a300da2138843fa91c547ebc1fd08e2a1faa8e0e471503d723f5c8e1a4e22160c41674a33119f873ae06ec037e0383e1f1436790da08d0e0345034980d38435a0cb085aa05ab016b00fd085c6458301cd91cde86e903760395c0e8a412148da865687af21fc41fbe4e3a1b3c86d0468701a281a4c069c0983c68682e4a32bd182e2b1e6ba435781d91bb96877b21dc98dc68a9f7e3b10d60f4104004487232bd1ffe08cf0234011a809100916077b2d35c73bc85592829040044872102408740876021e01d981d9c076902010245c0ed893884342836791b3e8d0e0344034980d4006ac06bf81b240d9c0461423121570156c0ab70297014c0785a3b885e5a0cee4762606ec0242a1219853888e602360ac080eb087615a53a2b5d12f40572027e21625cef41a1a33ac37d91bf686e906ef81ce81d1e0e8e7729469589b74688200d33dc41c10401442788f78603466383c2919dd27108d9e436821b451a1c068a0346034980d380d170884427d9d7587498eba211e84632dab4113f04c20859048e8b1a11088b0d076603b4bc7783a2a3a39432086ec06ef839bc1bf683528aaebcb22211069c0983c2f38342919a1afd42c1a11dc28de11bc37fc0e400e6707378e12424b4edd826c4114a2a0c29ddd8e4aaf985b8269e1baebd4b883145d3467f014e814ee0a7a080321a141a0c06840747a1d210e9286e906eb01bb01bec0e1603960375c0b0405c94657b18dd0c500629032e819780f040b9e065b81ff90ca286de46dfa1b811a1c068a068b01a181a6c06d6034a01b680d78e4c60800890e63142233c08d004690235012381dbc0eef077f02018080c04880eba3ae18657b162413be045d230da3c780f940faf4eba012196ba43d4c0236384fa2f39155c8c06c6051df20f34585a2447f0983912b988d48d0e06bba91011b3c06e1034501b68189cc4da079f9136e240c10058c00172a080285ca62fe22a1c0a8807da4583459ea2f404df40ab011d41df20f34585a2447f0983912b988d48d0e06bba91011b3c06e1034501b68189cc4da8bb904ae8523042c1e811175c10ce055808ea044214ae4c58d2290905880f6887aa626d88d3d09208df21f9c910852b929ce2290c10050b94c3d602c1116d08b18896f025c03b781e3c079a04ef9170508583d02079324750160d061a8aae0f2645831051c23a844d61df20f34585a207894226911fc8b2f0526080285ca454302a1c0a880eef03e501f8413be3d0203ed22c1882ae3af820fba1cd91cdc86e906eb03a3c1cac4594226b0ef9079a2c2d10226911fc15ee9307030b09102235444214ae4a4ee460f818580adcb9e50af542bd0b930caf6267b161d197c09df882709df8a77456a226310ae8080085c9613682319113e04512098115b91a1c06d8031328b79185e06e24372217590d10068c1e6181a440d3d1562080086860348034da2ac410010d000a6609aaac5ac84da06e1437121b911a1c06880346034980d22069e04632227c08a24278081b3cb222a6a299826aa86e14372234380d180d26034f3f1b8657b0b29260e8d36434f2ec601a1c068c036c01b9109041a800d5863a2186c271e0a60050a8959053105331117a26b410018a3a842c0217010c48a40040d434321a251a2e8d0e034501a300db00dc603688287c83d2451a0967093b926aa22de12b93148489af136e4eb69e1a121c848e050fc425a1010a27c8a328b060f9905c94657a475089ac42d11df20f34588fe13072257311a91a1c0d7646bba910179800d9e036b01b840d10068a068f81b181b2e06da050f8313989b044d94eba21ba10dd48dd746ef21ba41bac06ec06ef838f80e64073603a203a180e92073c226d1136d7a0a108a06572195918bc3b8c058301eb90f4abd0d45ef830dd0bac865905e32515858307eda25805c9a26babab85834298858343ef853304d550dc28dc6468701a280d1312ba13be444a421611130892085080298014c4891f13061a4c8696468701a301b6f0a9e0b92c2022168912b91a1c0d9e03709118077c844682235235dd4880868a036d031398902a617122505d6869301aea235410010b92c1511e68aef9088d486ba46bb235dd1af4a440468701a200d14068c0351036780d4206da03530313989248b9605e381349084a13220b929472576f448c4eba303f87c201de688c04467050f911a03ae88dd74efa01bb0853884f120f1121483f6b03f8eba410010b928d36469ba1a710d3c8d0e034401a280d1806ba036c01ae40da006e4055fb0b482812062642f9010982aa4158185ec2afe84c675d214cc0a1f0eba2375d81fc06ec214c429c8eba303fa15041001121c848a21502159888708d0e034310b8d886486a5435321a280d18069406bd0231d08341582195e8cbe88270a1f2211a1f48888a8566854107cc5ceb905910dd806fc070781c300e8a04864236110a488508681884f0d1e069301a900d7408c755c48887820030b8d081a86a5435321a280d18069406bd160a9ea6442797bf10f847d7c13c87a74100187fc243a0800890e62099100587fc43f21e432475009e207b442860f56837425305257686e904a7b5ce82e4a32bd0c140c16077f018910db086da46dba67fd1a1c068a0346010c41a6c0d77034b09ac42b041001121cc3f34467811a008d2046a85ab11ce021a105e4260e3cb3609a105009aad0f997a0411ce21f68f45909e21eba73ae4164437601bf01c1e070c03a2c3e29e4330f8c09e247920d028f5a090c840142e52ec2509e4108a2090a1959175c05fc04d721078260c1725195e86280314818a818ac065d032f01e080f3a07e402e602e780cb40cb704ef90e750a100530029881608875643b7032890eec3ff4369c0db10b66874e9d74612fc39f82848f7b836f236f91b7e8d0e034401a280d0c0d36036a01a500db43f1b85b3042c21d381ff98525031e86ba0fd75d7c02c1882c886ec037e103e01ef685091f1d434f421601608121c84340884210b8086206864687a1a25340c0a1f068701a200d140652069301b141b2c0d460358036180d9206ce034e01af80ffc930721ae83f5d158e436d61ad8118986ee84990497858c87ff816c0162c855a14d12fc7408d80f664243213c5e5a424391ffe3af805831059173ae2a7b0376042280fe286fc1dc9303e016ee84a20252392c82b310a49e8b4117808a4316e47b32263c125c04f1188b8ebe8090a8f8e447329fe82002287c0b044336453304c1d095a04ac069b21a711a1c068a069301ae80db0068902b022afd189cc2fe07eba2a3c0ad2110b42130461820030c150d0c8d0f4344a34380d10068a069301ae81b4e06d8036f01ae40d9206ce06d701a70118e88c642b022afd0ca4042603ff30c301faec318457303098312424391ffe055445831059184c639d70376075d021143b9244a38b7784872fc54110c0569048fa189108a230de85e6868a06bb81581157ec2fe21298fd7820021524081a8aa603f8a2c1882bc1d7454f704004463b09f8463410010d240694034e01b541b5e06da0463243587e360c2603122aaa8186e840d5b56c27882002269d134cc2dc434a21a281aeeee92080088c760bd88c686130c4e8657aaadc0c8232fe100c040602443ae1a11805c983432345d1a1c068c035d01b600da2c29a195ebcb2215fa34381a4c06d81f8da31390d3cbb180309123e869b01b861384345d49dcbcc384651307469b21a710d3c8d0e034501a300db006d00372239e832c2291c3dd6427c4ef1a275d146c067c04ab0496a0be862683a221d190dd206ee039d01c3611ecfc243e650a710dd80dd784ff0720073784565852c2e3e09e4426884d306585f902463919f673ee09e41ea20800890e42c10f34523a83be41cf704f89118e890f0849824bc845c29bf421201035114eb4e01a1f40a78153041a79f113077e370a470507a14f922d238be121c891f42208424d08c08aff114f0e7703a290998657afc6d77ce4e0e15fe045208e588c6827887ad8278c26488908447423963f1b0f4b04f20f410dde4a34141d8a3304d68278c23a83742375d1bbc86e903760377c0e880749039e04228195cb9ba0cad0580799104855c2041f986eb81c301cef08f60b948658432b232b919be39ba06673017d0b948bae02f70267c26b5040429f41350136e13a20c2826fa135ebd1c09b13840735f0a4726a107512100877a85b391b2828884848242305a037e410a84cfc1a30185e503e157ebcb87909040042e4a2bf8798041fe1e620f21455fc16d083f824fa0b521db20b521e160800890e42e4a233c08d0046a048b01e150b4a0ef660f61082d0dbc8dbe468701a200d9006cd06cf01b1873b239de42eb21568977c32bd194e8ca65cdf218c1c84c11b058f41725172c12a32419056683f105807c2104c905238505857f0f3020f7c16d0126c4c3e0a20c91a129c125a0b00fc160b909db282b10dd70386039dc423e908a1e8e09af857f0154455fc169085342bf8831c8afe474b056602c00f1ddf0841c053b648ddf074b1006a0eda10b06bf4418e436f236fd73d61b820802c1c920e3a235811ae0492049301e040f080ef742d0903197a34077a42591059d0dd806fc120f075220c78762a0e22566c6bf5063a83828eef20c78fb7a0dda1e510b4240c65e8d012ca0c3412ca0da419611bfe0e6f0850a16a816ac17128362877520c78f9ea0d723c18831e1fca8356877c20c787eea0c881001121cb5fa20c721b791b7e86e0468701a281a2c068606cf01b680d78062646272c0d9119e04680234811a8100c040602440287dd6bc3bfc0fe085a12e5d0ca74318018c976bc12c8143e1216147e0887480b13f9878f81e581e6c079e079321e2582c88a1f0278a1fd86cf01b8516f41064084a10361a6c869c434f234380d14068c035201b600d1206d0037204d540c4c8c4e42e4a51c128e6aafa0dd80e6f03a484018ed5c1d24200d038a0cb08f1f03cb01e795ed41ba11bae86e9037601cd81bfe429621462e3e1cae872c4374837580e6c07483b5711cb046322439212a089e209805044223b04ca09d4853609d90e264713a1ba41bac073606ff01d21dd9c1b850dc48dc6468701a200d1406a00352035180d1206d00a08bf1286932ef4dde8c4b392126247e0800890e436821b450d14068c034e0345c123e9093081b0fff079701f789c441001820e1726080285ca437e01c280e180e7703a28ec255506848542f0232b909e205ee04d7210a8140e267e3ae88b0681fd0a7a080323a3d0e9286e9037601c9a054429fc0a80054102a10203c173f03de0cb08d0703410cce86eba4aed0dd80dff03a48e7948acc28796c5cfe3607ad03283ecd03a481dc40ea4eba2375d0dd80b0681c51307469b234380d742afa818a1f6617f640de03eca30180fcc9d744583141d86ff839bc0e923bb222b30566206524c1d1a6c8d0e035d01579180c07e64eba2ee210dd08dde437601ba41bbe34dc43a481d100e78ee5a7f1b03160fcc8c061dea3c5e8d0d8c4e82b9102bd167e0caf42d4816940fcc8fb643408301880ba394442aea1ae948808d0e1203a1b200dc20650065fa33b82cad0299160e3f2420538fcb90dd80e4e1e0c1dbba021840182681028508583fa8202bbfc4a04f901783f3432bd622e32451d898c949677206ec038e8399c1cde407e46bfa1b051a1c068a036401b841b1c13552020af379090a848642ae023985604046c07b7a3ed90b1a863402cb2e4c8597c1005195e865847a3af379090a8486557f82fec11cc0f6f4413b016408f22ba4447701f010cc004965daf814243bc6bb75065fa14780a50865646e32138018ec068a62e106450bc10c06783905ae03181016526142c5a0c2405ae15ad05722020a4d550dc286e4468701a300d740d7f034f0fe300abc8abe43110fe2115ac85be02d6817197e5e39be086c086f104f3fa80487232bd7fe2402646932349d0d2a8696468701a201a2c068c069b01b580dc206c006b7836dc197e86120312a15b115ac8c374443019b096842439195e88c64463a2218801e8d0e069b01b580dc23f15048fa30dc197e89460309018950db28db64344034580d800d6f7e3f090e435b01ae81afe06d802af2ffe47e2a091f5fc601eb1128c3f884533a1878149c0a2e029f238f90dd20e9e1e2eb4dc8657a34dd0d3c86880346036b80dc83f2c197f0ce71fe782319118e8440044303d1d7fa28d0e035b01ae81afe06d802af2fe21127e3f8c469ba1a200d2208a74270014880c340a674312a28b8183e3b884376038780e2442a27e5e3f663bc70d264693a1a511a1c06880345034d80d800d771fc60fe202af41f990d020c061ca222af972de8f47435d235dd488085bc0279034380d143c5e4348034d80dac06940eba223197e2a0dd74453a30dd0dd8093f0673bae98298814b07f4407e6460302d19f82c32bd7f0e8d264693a1a511a1c06880345034d80dc206c00373035dc0abcbf8c1fc7832fd0c243ed43cff0ce71fc4213c87a3c2439127e091f44433c839fb3beac84632231d0880088607a3a13c80cb0bb884376037fc1c3c07120390039bc0e923f584673833393bc68a371fb3234380d7406d802af2fda00f5889b6030d026f9183e1896763685bc69b9090e469b01b207e2a091f43d621284128e3b1b4523816f00f808fb6432085998487232bd0cb0bf494687034d80dc23f15048fa32fd0f58893f06678125976fe333a121c8caf46bf81b947e6c0cbf437221a300d3c3f15048fa1eb1127e0496451b014f9148e0f6f428487c0832c2333c0c243ed40336a33390b5ad82a0dd8ee221cde12d47e410caf432c8184815ac86254336030dd09c2299e1bae92bb4376016f8765c463a15ac866c14cf0452061b0574820022439118c88c7422102218a3dc2439212a1136118f09a7420021725118eb8901b110ec0908320b9612f70fff03c681f247c201f42080085c947ff8fa6d14fc0a7f02a0015080baa0ebe077701de00f2207c907cb01f700fbc87e007e381010101e05cd05cf815810d748d7646bba1af11af48d0e034401a281a2c068c0348034d80d440d5f036401b841a5c06a1036301a500db406e0035304d5413befb46195e861203348ad68487232bd25c4a440430903d1d197e8ce7030c833bc20ca0cee033a01eb10b2a04f007db216f0260e08c64463a229d0ad40886049f812847d42098f1f55214207d5c07e64f250143811bc2c5e0d0a05a402590ec51dc44e5100a0207e643e021a140b48051002590f84ddc44fa78134cbb4a0991050a050b81321f08c10010b928fff1f0ba259812ce04b4025a812d80ea8076e076f81e340f1c079003ca83cb90f32079c0403820380ba013fb04ef8287c7c3686851f2a8f8f50a60052a0487212c80b523b884376037fc0e400e67073781d2479bc86e846ef21ba41bbe0744039e01518211405604955a1959195c86ba46bba184818ec39ba068701a2875fc0572078ba1a401abe06940281223190942229e121c8cff053304d550dc286e24372234380d10068c069301ae80db00dae034f0231d118c85604443015a4123e862442288425461bc32bd096405a91dc421bb01bfe07200733839bc0e923cde4374237790dd20ddf03a201cf00a8c108a02b024aad0cac8cae435d291010c240c761cdd034381e2e8d5f0370827f919de32fe1e7c8681025906bf0ed543ffc7c200efb03e83d0283760291cef1c25ec26942439195ebd4a42890289c0a28075c03ba01dd81e3c07ca07cf83e980faa048c032e0277c7bfa84f20f4505c95ef022e580c220a8e02590287c7be2842c08842f73c26101a1a0800bd4d42b0229980d748d77468701a280d0c06d6034a01b68118e88c6431221108555410360b9284b2050f8f72d0858110843432345d1a1c068c035d01b600da205d65ee7818990be4a6f619fc068107d7a16a5e8b417257ae63d98467f01a0414cc0faf42d48ee210dd80dff03900399c1cde07491e6f21ba11bbc86e906ef838580e88073c02a3042280ac08656465721ae91aec8d77463b03178771839ba068701a200d14057203e723dfd0d200d5f06cf01b480d2809fe42eb2f394118c84c5114f05c95eba8f5d10b523b884376037fc0e400e67073781d2479bc86e846ef21ba41bbe0744039e0151821140560432b232b90d748d77463b0e6e81a1c068a07bfa357c1b3c06da04ff2514c2eb41a147ab43ebe7ae286857ab73d5b42d48ee210dd80dff03900399c1cde07491e6f21ba11bbc86e906ef81d100e78108a032b232b973740f7f428487b69ea60faf9e64217250d748d77435e234380d140d1606cf01b680dc005d649250626854712ad828607b689ac90068200224397a0488ce0467811a008d2046a03a903b780eea0eef03be03bfc1e0c080602030122009640a1f04ef8f4b908583d0349aaa1b851a1c06ba799105c95d70a16a40b4a0785477b215180d023d1e02aea15487a4005d654632b0383088d378977cf29514bef39a0802bb610b95061171e30658428a8145829f4ee2167723b1379d506585d8da17190cc00a4e1dbf0b6e832c27bac193c8a4e067b014f90b8c8a36708b0dd749acbcd89e52bcc882002277c796411081e7b8f29479a28560455fa2a3c084c103614cc13554370a1b911a1c068c069301ae80d3c08c7455fa22180884450e648a06ec0733839bde6f4f2602e4c172508e8050142610131809acbb250bad04014eba0f2d070800485557fb9e08374237790dd20ddf03a201cf1e53c2c183bd4f315260e8d36434e234380d1406ba036c01b41853415182b041d100e78f17e77c8231a7982b16b4308257789123cb8835d235dd48808d0e0345036780dc206da45bd040042b022afd0a944d3e0b52c45e7790f2c24aee8612795b05c95ddf0eeb42eb432bd0d12b4f9527721a28185c9b52169c108a772905c94657a1ae91aeea440468701a281b3c06e1036d031390c22061247c706ba46bba1af11a1c068a068b036780dc206da037003299790e85c94657a17c418ee2702188d3ade0bad384073530550207f05500bad0b5e15af05ca437f237fd0dd206ec070b039dc2114211f44d7a25f8b7fc1001121c8fff02040102408140439021d021d810ee091e03a883a9c1d6e075e076301d911d9c076a0201010140912091704efbc5a88453b969c20397185bd029380c8c19fa09a004b21e0a0f15114cc377e26ab3c2d1e2322cfc783605a502d481d850ed8bc481e2489f90cfa468c0d1cc36dd332a686e0ab00a1f1e0d8f0bd200c86850747a1d251d2cb5d203b621ba40dd80ddf03b0a16881bec070116c581d65142c1a390d0d99f49c200f0b1cd3c13c83ab4100567723b1319228ee21622e3840037601215092c8e6707378463911dc082745832aff9c2039a788df2219c168eef920b94ba08460702f78563410b077ac3bda1df2aefcc0ed886850288044f51a4c8696468701a301b3c06e106db844481d5c84f10eba2ee210dd08dde437601ba41bbe074903a201cf021140cae432b2ee31a80432bd0b4407614eba277d1227a8d2649c1a34380dc20b06075fa1848760e32fe227a8d26434a21a5927068d0e034501a301b3c0d7706dba60589aaa1b851a1c0d26227b0b3f02d293f29c20388c868701b849aac34990d288696468701a280d180d9e0352836dca3cc172577840c4e4955a1b690bcc4bae0b928bc605e3853cc2b041725777485f205f3117382e4a1899488006da455fa1a280bea46be0b90b9e5171f0d0e0345034980d38ce7608008d9e4368a34380d1806a4035d0345c134c8abf55c4941585c7a16f816fc3b2e092d05bc05c7a1cd91cde86e9037603a3c0e8a06565dc60cae832b2ee1865741bf00e8a0485432b2239818ec2cba0b94865843230323dcdb4375c3ae8c94a0b948658431c031bc0bc08645199d054615ad0a4e051b053e832c2c9140a7c851c066723a3d76221d26736826be0e88ab8c76e505091edf040142e5219610e888746437481bb81c6e073a074781c34199c89af426c214700a7c8528426502659cd841005090a84864473011b056042b5847db2d370085406410597a26bd0d90870d468701bb80d8a074602c6a317865742439195e8434055f21ae91aec8d7746bd291011a1c0688034501a300ce80d3606af8359c0d280d6e03530247d260e08c64533a269d0942051a44f73aec8ea30658832c21c500e923ae942752333915de05b522b30611025d0bce83a223a390dd20ddf037401bf81bf6ad7a6ba4401a75d285263bc70526092d0d365d7ba34380c2275aa0dd8eba60dfc8dff437481bb01c2c074476110686069b04420260edaa60e180e77621d06964a20a1a30185c0db70c4d0400555f25208328c1322080085c9425a012d4ee9cc45c75c61216160c76ca0b928d36434e234380d1406d80368231d82002231d08c48421114f052013ff06ec06eb9d74832c237fc1cde0749024b24c2c2e3423bc235aa8c613beeb5e148e385270a905c94657a3299194e85e20f04a19d062341725758e8cfe053d01a14200caa9843c2ad748172c0ef6544489b55550c12a314390ca69d4a8eb1075461e1675823aa109aabaa282a30172574342a985c200c45c0d0013554242a1b850dc48dc6468701a200d1406c506cb01ac00d9206d014d12175918bc2a07084f8125911de04780773aa74077b41a047434aa620b9286e14371237191a1c0688034501ae80d6006d002aeaa81c2eb41725172c05e102c10e90d74ca3a6a75190c36022904e59d4421520750c28890f0b05481d0c2a27d0c220c4e436c21b651a1c068806bd81b000ae40564056b216b40ee284f208950e1000b8c8b7e024b21bf91bfe86e90376037d81c2c0dd7073bb4d182160e7890db4868a06bbb9e483408299826aa87854370a371d1a1c0d16068f034980d740d7f0362835f874aa842c209105481d2821bb022ac8c5e0b1b0dff07378a27d0c22057202b202b590b5a077142e3213c816fc3840092d05ca5cfd0e8550dd8070c073b81d140bc0ba2e43408295c0a62135543c2a1b89211406564344031d80c9006b054113a1b42a4032bd742e86c54363234380d1006b80364036780dc20d76036c815750c4c9067116f0a1908354e86509e41dc6621c28790f0b28891ce1878586ff839bc0e92115945c7a16b473ca0779430882a58162e86c549af06c68200a17291bae070c0727039dc0bc094db4302815890aac0bfa0413a20fc4d7410b03ae88dd7495da1bb01bfe074908acae7940a9007795ce512ad834c21a650d348d0e0345034581b3c06da035e30a69ce6865882b022a3944fc31390c22a27e092c88ee104f0caf47ff82cbd0b2c867516ef0c7b02a90b2f832c21ce91cee86e9037601cd81bfe074908aca2e3d0b680b6708b30496834084d550f0a86e14288834380d8a0b1742c6a16b418bc45b60d18363e0b928ca64653a31ec915417290cb0864806470178118dc333a080285ca42660265c577a17824320118e437601bf0090ca240425b388c02c10100572e2078507d781ff81e7c07e61cb92d74872dc3976024b21bf91bfe86e90376037d80e20071a071f01cc80e6c0dd702432121508f40827420e010787300853404ef8196124288a4e066721ea9137e867026c3053e5cbd819610a3a867226c30658451b8e159199c8b7a35b1047805bd8121571b44bd26bf4bbd60d020588725705a21f6d06585abc0d7485550394f46fb237dd0df88dfa4374837580dd806ee037f01c140e100e360390039bc231c870d024b211e016f61a5702e3214f912ac85b206672e12dca74416c200c17294700238542bc011683bee864a02f02267c23b81356080085c94657a29fc0a8007c907df81575488086ba46bba1af11a1c068a068b01b840db406e039c50675197f09df086b068190c4caa9e186f09ff1f1d05c94657ae29c722e8ba702ea018a00c52065e03b48d6bc0ca286de4370234381a2c0686035e0277c49e0681a080085c95c650e42912ce04b4025a812d81d4c078d03cc0201c168c76aa13bee4220c784a96080085c94657ae38871e035fa142aa29fc0a800fbf07db21575343606ba435e231391a1c0d16037081b80194e8ca643341dac83092ed7953da10010b92b8d84374837d8090c846c1c71a29fc0a840f6f45a32fb885a32bab875b01f240fa435ae1c662e34171aa048546fb21ba40dfc07051c5e0496823c012590dfc86e906fb38cd88c721bb00df838cb090d172e6c05046c5efd0a5f02860285835f807b607b78e2b10dd80dff070704639092cb8bc1afd2f8382e5211e016f604855714237d90dd2072e072f81d08161e059d45fb815d812ac910d709506fc0242aa0bd6bf488f60f6b0400448722058102e08cf0234011a8091c0efe03c101018168c3899452fb609943ca14b41dcc8c670653a6d14f3f43bd96bea2a86194d0400555f25208130c50b2160e118e43760375c0df80e470727039dc1d0e04864242ae1fc70eae1720802847110a60209d092c8856037f215850dd205913d930401553d876c8092cad8b04a78253811dc157445c7a209d0e6c8e6e420e020f8236206e906eb054ac0ac2864e072b02b7d23a605793bef040155d8010050b948827442b35f8832c22db8e39c23bc148e4a1a11de04c90ee7049687d7a1f390d0205a15efd0c975a4d05240c9b052605bf014f90b8caaf50cb104015869a1375083a1132195e849004970d86d19fe068003408295c14bc05310299029980b0436375bc601e141f5e07fe07fd03cf80ed807e6065fa1b850dc48dc64372234380d10068a034601ab00d5406b0036e81a241aae06d0034f015604d54b5fa45930d5e06ba435f01c0403df90b9285ca5bf2a31780c6a05d645ef8e0142f0424d8093c049c6d6b0658429f2dfdd1bee8dfa46eb01bb80e98070d1bfc07acc199c8a4e242937e70b95040142e521219090a88df049b811e86b9a082743742375d0dd206ec070b0ae653d668bcf02f604d88200adf1108d808df049b0d7340a7cb7ce0242a11e8104e86e843752375d0dda86e906eb01bb00ddc0e16038481cc01cbcde7e1bec86fc46fd21ba40dd806ee038401cb81cbe070d6f3f040042e4a1961090c8df646fba1bf11bf486e906eb01bb00ddc070803970397c0e980e6f0386871d80a7cb79f423701035675a0cce4292833dc6bb28a4e03e4223980f6884c40280ad7ac190c85f155b905ca432c213e909f884f5425d027e809aa91d8026c21781179e05e80f598333919ee35d94527011e84cfcd8e16d4c36c51bbd8de190ed2dd5a0800890e4657add5908740876048f032fd0dc28d0e06930462820022058102e0782083523b990dc28dc6468701a280d5806d002e4a17293c0a9e7e462f017940bac8bdf02f02dd88090c88df049b329886fb237dd0df88dfb4374837580dd80ddf074781d301cde0e8e6ea736e91ba50c674243417290cb0b3dc032aa17816c7811161ab587acc667424390b9285ca4657a11b011be0937049b0ca600bc08bdf1b7d8dcd10a28078d03e481ed90f9cb4df1b9aa18d4b944d91827d41005195e86585b7d832fd0dc286e246e3234380d10068a035601b601b5c068906ab81b406e16b707462f0455967b886ec03a221c740e40074d15cca1ba40a7c8660067321ba06a168c1f0413a15c80c488479061ba138029441e281ede07ba5a7b994e82002172509f884fa44b38785913f4366802eb212f0081a842069ed05c94657a3ffc0c50062a062b03ded69e404fa4357235790d14068c03660363c0b18858d42a305b082e5219616ba435f01b6da237c126e0936194c01781191e2e8443300d3cda85c1961090c8df6437e237ed0dd206ec06ef837981c9e0e57072f839bc1d1c1c76029f2db190b6a0cce5ab2a11e9a674ceb55ccc1725195e85d205d301828182c0cbe03b303bf80c4886d846dba34380d180686034b36ac8243237dd0df88dd60376038181cde1c76127d110826ef0b0603f524420118e88c64221147f8200a17250cb0873a473b239dd0e78b5780374837580dd80ddf06fb01c401c7c073603a20389c0e380e86070f03778090c848542360237c126e0936024d02398104e85c655cca14f908f2042805b7833ec42bc8c5e033702bb85da884da44dfa12e86cae365b1b380d9c90ba407666cad36601b34364d820021725096804b603c523c5d09fcb32209f1040042e4a29fc0a8007c91a6e03ed967461f02121c8caf448f0ad953b9e32fe1dfc0ee64f3f2773c8354d3c998cc1725195eb64d430503058197c34dd031228e349d2c32bd6c8c04fc03db01ee969ee194e197f06ac4356a34380d1006860370835d826aa87ce5a6f9721832c212780a38133b0b8d2e9664b30fff07f781fe40ec80efb079701f400fbc0ff649aaac46111be0fff1a7b2d89d6af0d892633c8fff023d03f790b40653a0b92b4db555f25208130e09a744bb85d6832c2d7f5126c049e051b01470090c8df6437e21ba40dd80e8f07378d83066741621aff43ffc0f4c85be0b8d040044872233c08d4040607732143143cc3c9c0f9c07f1077b2bab909185ca9a6b2d6a06be605a005a30fe682b1215850bd2153a0f0a85a11ded35d21af80d7a029f41c816b5886ec046f81bf024342439259c88a6123f35e345270d74d09dc0b462429065847ff833396b8c88df024321bf10dd80e6f19d6b5a9832c2198019f62b9942cf22d98587c2d183da43a3d55b686e9023d037d8242c10051d2e874c4374837580dd00df7206106585add012151bec86fc437481bb01d1e0e6f06672ceb41ffed6a608028fff023d0209d0dd086e906fb01cd8090c893709b0b5a985a307fe85a30faf85a30ffa8200a38f920681c82168c3fda080285ca432c2d578699e35661ab7ad5e06b06358a4330019180cac865542f4017815bd205f8029f233ec6b220827423d29fa837521bb555500dd6037701cc01cbc4d8a0b94b3b35abe019590caa85e815ad85e08200a1d111d1c86e906ef81ba01bf640c20b948c8f18a80d5b42f041ce91cee873c437481bb01bbe0df606ff837795af43ffc0b403f7a18dc327d0cab0658437e2aca50dd80cf723010937623105ca432c233dc19f62b29432b217e059f4c9650afc34cf6aad34f21a6f8d3746a0011d469d90658594c0d2d80802b3b342da8d42d67ae09df1a6b8d37069e434df1a6e8d4006a8a85a01e4f040142e52d41d23a80bdf1a762178169e2873a473b239dd160c0420023c810a80dd20dd603760d3a569f08df6070b01cd81d0c0e9f06ff81d2469ee8509024321719193c046c05770be400800b5150206a442008840a8f041ba1a350d1c8d0e0344034d81a4ece760d0c868952bba93b91a1c068a061701ad80d380dc655d905ca4242ace7054fa37da0ae40b061a790d37c69d2b4dd1a7fa16803b0c475069f6b4ec421034f19a7c84421a75c512c2e4c16807c3416803dd41005104eaacc647f33d7080305a00fe304014413aceb10dd08a473bbb05a01ebd04005a74040d82d00fcf8a208110828a28461425604c1d114e8d374344069182d007ce88db8c4e82d00fdf82d00fb6820025208081a8976134f05a01ded310459282277da684c99d0c8aad6e5a221216697688df623105ca432c2198064ce8645067d833e8149c2b99432b216d00bf0056502c20117057dc17290a5084ea42fe1106832c2c9650afc32981a59a198064ce86455d09336245ef8ce7111cc338502002d2410814076603b48101409a0d29a160c3afe0cb0860419b821bb81bf40700038f01c840e8c074a0243214f9647e0656466721478560406480667814a109c00b06660305c94657ad1c10c52062a062b044a80c0833704377037e80e00072103a3012190a7cb23f032b224dc0a3c2b02032403ded0b8c87f147c722dbc0a1209ff459721ac90d181b2a0802b46d423cb3ba8200a24390b928caf59d9a333c0b6a343b42e9032f81dfc0b970979a1f150f7886d8436ca1b691b6e8509068701a200d14068c0343034d80d4206a5034b0247d147e343f03020cdc10ddc071e039081d180a7cb23f032b214a1104e8c760270010818b844c1c576e948204c3143c820022439681488170467811a408d4048e02030aa611dcc8ee742848d07112ee342208ab21bb00e9a0b060f59a1de5183e0a8e021a12ab862f027d91abc854803460363c2c6c181066e086ee06fd01c000e3c072103a3012190a7cb23f028f014a1560404e0077b22c1865441de6121c8caf59fa22898144e051407bfa1ed90a12060419b821bb81bf4074602432cf710cac846c062f031d809f4b32213ff04004200a172567ba8a7f02a0015080f80b3a9423d0209d0dd086e906fb01d100aba848659ee235d908d80c5e034401b182c6c13419edc45482e5410050ae40b0619e9211e80b78082742e3244ac3744ceb10840060419b82cf2d0ddc051e2685112a03020cdc10b8c86ee05b7837e80e3c072103a3012190a7c8cae4236014a118bc04e065b708274374237790dd20ddf070b01d1191d41961626a8cce423803a3d53ee121a0b6a4d8608028827494888f782002172514fe054019d18fb6868706c58657a15753faa86ba5220233b895ac4c1c463c10050cb0848546fb21bf10dd206ec037401bc01c6e0e8f0390039bc104e8cce429f216d40b8c8aae05778215d266004ce0a51040042e4a259c096804b619bea2398622e12160c0833704377037e80e4207460243212150a7c865642360281866d63c5e080286ed03868209d099a26be0e8c06564657231d818bc078a54ff21424661c357e0800840142e4a17290cb085e0589421ce91cec8e77439e2333c0b6a06e906eb01bb01bbe0df60388038f80e6c0744071381c701d0c0dff070f03778090c8485429f217195604082742360126811cc0428023c8147816de215e4577010800a508c5e0337015c8160c2ed4427001369137e84d0025d0cc64664284b4025b03c5d0f14850904fb213f923701ab2080085c959798cc3514fe054003ae83bb997641725195e86290315031581f1c8f7b43f8a2cb90a1206c84d8f89f6848721725660232f142470aa611dcc87794773a3bd9172c0509654504004487210e80878091e075fa1d650eb087614284815186544b06242a9249682e4a1748d24410010b92b2e9453f815000f9207c04fea8fb68487232bd65b68a26028a01ed913ee86ac4356a34380d10068606bb044209f9c172565ae07b9596207ba82e4acb490a1207c259620f8682e4acb1c1f9ea391172921518483c05d648888367925c615760b92b2c103e125c9c656423910bad0caf5957a190865760cbf46172e4582e4a1b850dc48d0e034401b600d92062642f905988657ab949329c8f8a121c85c94657a3ffc654417270ca701759197e854803208c5c10d14c7860b928caf51c6032fd0c823170434501b68189c8611472f05ca45d70c99c62508c6e02da8c9b80a7cb27d032aaaca4550687444242a1bb00dd20dff070f01c500e3a0e6f03a6817193d668aee0613813697684c540222c0ce649b483a5d0e98874d4374837580dd806fe03a1037dc5b163152090d0e3f4390237580dd8074c03a284458f59c19610cc02e57467b833d80a7c8720439121bb01bbe06fc039c81219126e171a5d4e053e576501219126e1159437601c301ceec5a61ffe0fef03fc81d901df60f2e03e801f7813be3240029f238f90e4086e9037601ce98b54147991cc1ba11bbc86e906ef838580e78c43a08028fff188c211b011be0937023803ddd63b4873a473b239dd0e7886e906eb01bb01bbe0df6073f81d101d2e0e27038e01cb00e680e8606ff838780e500dde0242a209d11cc085615810108008f20fde43e2214240b0405ca432c2c81d175c320a467baa7f989aa327818dcc5120b94865858fd231d819ee0c9e589aa17000a508bdf02fd0333c09c0c666121c85c94657a19611ffe0655462f018e90cc00ccf02942138009a01727172926538197e86410617033b862e0a39d02eb21a280a90069c069f81b30123e930702d80c5e0252c19610b04313643300333c62c88bdf18df842280802865643a221d191d1c86e903770377c0dd006f8037f01c341bf608274242a11e456042e47135f040142e523ffc18ec0648064782fdc0bf407c447ef2142463580827437421ba90dd20dd606fb01be576b4108062d486ec070f01c500e3a0728039681cd40e9a052842e0013806332048546fd237ed0ddc0ddf622104014473010a05da884da58c8846c80acac422121c8caf47ff8317809a03170434501a701a7e06cc036a81b681b8c091f498383139197e85b80252a2bed0aca856602d8030990a900b1e4362a1b191a1c06880343051fd1aecbb561a8e06b14725090e434a01a717334c5a0657c1c300e8ac43a0d12a4ee43450186536a417290bc08c6e18a22c540222c0ce649b483a5d0e98874d4374837580dd806fe03a1037dc204a048555810c9e8200a1d111d1c86e906ef81ba00e840dfb0413a121508f40479193d040147ff8aa0d56522b22037601215104e874d023d033991fbc8c1f0c9a8c4e9895817290cb08cce589423a3d0e928bae037481bb01cfe55d61ffe0a4e08e707b08200a1961199c8e8f43a421d250dd20dd60376037d81d0c0dd708128aa0d090aaa84193d048646fb237e91bf686e903770377c0e74070d074701729211429c3032b226bd0bf817820b948c8f02fd0170057dc3ffc600e048646fb237dd0df886e906eb01bb00dd0070e0747838180e22074c0390014f90a3c30e75876214301eeeaeca42bf30eb879f3082828603dec35f80f6f5f1f040042e4a3ffc61ae8967025a012d4096c0ea603b701e341e5c8798079b8201c3b543cfa6104b0cc02c103ffd866c17290cb08c3f04df213710ce052ba60663dde5d94857e04ef810010b92b0c0453f815000a8207c907df83f1983a41725195eb0a74314031580cbc076903c1019683e088ca7460f81b791b7c8dbf468701a200d140686069b0359c0d2807a8582b01469806cc29584fc981462743ad80ee807d218210329d18ce1eda608605c9432c2c2610b6a0cce4673b03582e4a24f95732844006678bb5d172c12a3136aa77b11a1c0d7b184482c180ef2aeae0800890e43088c1890878056451d2920287ff81e141f5e07fe07fb21f985d94857e5deb05ca461f816d4093a30494a5704dc832c2c17c0fb2b06a42da8333919ce1efd460f8c1247a3c24f95732844018312307c19cc8c5e0aab0ca78627215b125521b660b68093e55cca15750ada0ccf0f59a910118bc901e080084015824824f9088004490413a1080260e040d4463a1058105c6d1e0cb085b5024e83339137c8a4e136d0efe575706de46dfa1b811a1c068a068b01a181b3c06da035e031390c4c910847d726d545cb2f7f87ff83fbc0ff20efb03e801f7813be05c9432c23ffc602086de46dfa34380d140d9e036d031390c4cb01645cb018444daa87e943d32339c112e0cce42db093e832c23ffc5dae90eb0667845b83d84329d194c8c665c8506de46dfa34380d140d3606b72d3687ff811b011be09370238012685f860fef03fc81d901df60f2e03e801f781fec8f7742860319c194e86de46df236fd0dc08d0e034401a281a2c068606cf01b840d4206ad03630365c0db406bc02c1017251ffe2fd045cb0bf64189c92a30833818449fa410010b92852d027e217980978120c42aea211c206c10010b9285d657e3227780a5a04fc44bd220b8106c1582189c8626533aa6178200217255df8af9517cc214305f3c2fb517c8a29fc0a840c670653a46ec2c6c1725195e8fff0314018a818ac065a0653a36f91b7e8688034501ab40d8c0d97036d013e90b1a858c4296816c1159e0568189d0c670653a36fd0d1406da04ef92f387bd81ef01edebe46080085c944b3812d8e2a416097c5c12e826ac297c0a1807b607732bab82b90bd85160e2f82452f814300f6c0ee603ac278f97bc0bdf813be2a985757090e4657a28980a2807b646339e7a82e4a2e580800890e44ef84a8c5eda8468023501238080ca1e6121c8caf5417a14501d6c07b64f00a5cb8241884bc0831a7bd4884410050b9486585753853040b909159553d814f9104e8736473721bb05d9406e906eb01be81c8e0e4e073b81d041d0e10250242a1c381c4c0e3707278395c1d1e0711072b01d305c8e0428042b0bc145e5e2f2b42f0817810c7211240294233390c3a04ea457ba13692364159614be0a16144483dfd42acbc9d1d6c07740b9707ce82e52277c5e28aa9805d70bc7c0c9c04da5de905ca4899a1961136c89ce052702bdd199c8565490c0309c2b8c17250b94865842f0218e417be112402eb233391b3c8ccf0f59a34383d200c1f25a305ca432c215850ac4aede42f48153909b4aef6136d078507d781ff81e7c07e602c12ef58527254384efabab9775846390dd8070c09be8bbb02ae82e9457572ea157570490174b0ba9c2982053e576501219126e1159437601c3026fa2ec2575705ca42b0a15890bd205e0489202fb976a490d5543c23dc242c4c1d5a64100508f2042a027505288200a1ba00df00827423c8b938294419611bec86fc4848a1ba40dd80cfb07479d458200a17290cb084864242a237c126e04700413a172122b28479039b21bb00dd206fa03a081d14550686fe0713038dc0cacae5b45f70b9380cc014a20e40872243760377c0df8073941a90401574b04639432006ec06f781bf05ce68486420708900239424d8093c52b20cb0849648c7286400dfc91a50376019550dd206fc039901cd8090c85c8466f016485b74b9e10dd82b99449b82d98090c8df746fda37581bbe074007471ef3837e01d040e8a048656eb06558200a17290cb08dd7037e01d040e8a2a834413a12190caa8bae066fab59848fa4c1c08a2118a0e400e6f029f212a82e342db82e3419610e4007493bb705ca572ba1955175c18ea5506ab29037601219126eae660c4ca4401277093c0cffc1005090c848555810ad615c8e042809d50401421508f78313219e526a61b620b948caf432c23ffc18ec0a1f157a0b63d0bb805de033203b38175e066103fc2ac405b8007c655df0ab781ff68cbf42d481a145bd22e1f5bd5048546fb21ba40dfc072e072f81259161e0b7b0b3d2dff4376037fc1cde2e04024b2b80c090a8df646fba37ed0dd20dd606ef8397c0e800e8e032aa18e95c0e07f0558503f590b628df616f6059e458f85c6851b0f4f82e4a11e00fe086422e51040146eb81bf00e8207450243212150caaab59049b018e9104ea14c023d012590fe086fe558501ba41fac873620af2dd50a7d0401471f238fd0e4086e906eb01bb00dd006fe03a001bf00e8a04864242a195556b2082744770125908e018ea0b92851e16e5817591b3c86d0468701a280d6c069c5b8505c942f8818990db08db64687034581a6c0d6f07bd24c1c80b4172513f42d9316cda327c0d0a2b1b42f8817d00c4c86d84687034d80d522da04376037fc0e402da4029f214780a480a47024b21ec9125c04e5422810ad829a0b49911ec19350fe106fc03a081d14204aab5a090d0ffb55d5a29bc5b2a8c7b169387f09543a14307bd416a41ff6a5dc488426049659229bc0a742cc55b130486568a0485832c23ffc5aec8b5605ab83f9d5868068507f72aef81f0ead78463d81fb911ec048554fc059e9543a14307bb410050b948fff16b3a25bc09720f2f4342840191e7e874855df037580f1887180a0b05c94657ab4385a6086850683040191d1e874843a4a3a590dd20dd603760377c1bec071807430375c0e2c070102432121508d82b02168a0b4d41fcc87c843b60ab780c840cbf42eb236790da08d0e034501ab00d6c06d8034e031390cd00cd707bf2142409f489fb09838a6795df0b4c918f63e1a550e850c599b0fff169083fd9577c07c455e3a3ffc18f60fde447b012151bec86e9038a838bc95e419611a0e0682066723a3d0e9286e90376037d81c2c0dd7073b8b44c242cac2c812c3ffc0f4c8401508fa4229154c17251ffe2d04168481d91620417250d0a05a503b60b0f47f341725193e2bbe1674217c417ce0c7b063b8189948802ce94683040190b4a074843a4a1d841f0c8dd6037602afd4bb8871807430375c0e2c267559990fff586d05c94657a3ffc0bacaa8746cf2367d0a180d0e034401b600dba0626433a01911164c0f774683040190e90874946eb01bb00e300e8606eb81c580f6a8401427b01e853bbe962304cb85338413c17290cb08fff031701fe90d0a0ffe55df03e3d597085a503f92b05c3df4b24118f607f2447b012152606141a0b9285ca4657a19611ffe2c4745df818b4198c076a03fd2ac40586a2c755647017591b3c8d0e036c031390c4c8674065fa18480fd88585164803ff94324874550c821bb00b680e6f0b912a87428607be9640886481ffcabbe063d83e3d0fe488f60242a37d90dd20e5f02de059e8200a1d111d1c86e906ef81ba00dfc0dfb02432121556042c610fe5040153c7a327c4324874443a323a390dd206ee06ef81ba00dfc070d06fd81219090a846c158101fc958be864215e08f8f8200a1725195e85d6558da367955bc0d0e065fa1a800d5806ba036c031390cd00cd715c501ef90a1204fc425d025e909aa8414454f2c2d561a017251ffe2c3503b20b0f01fec85a607ef2afb0b94417251ffe2bc842f8831dc0c4cabc6332705a957570fff07f3a16940b5207ee47f72b05c7bb419611ffe2c1442d502d580f2c0fe742e3239bd0dd806fc03a281215582c0f87447b01fb91eecac1707f72ac6d17beaa0e0a18aa1a577c2b7f1fdd040142e5232bd579c896f025c83a9c08202be803c62aef855bc0cbf46678b004090a8dfa437701c349bec17250cb0abec02eb2aaf51b3c8b26068701b600c4c861609bea38590dd206f8074783a7811ee8cce44a70253c33f417250be22b930cff86268657a196113f42bd0447b01e5157a42b1b463f832fd199e2bd80282a1494199c9edc1d1f0e2f438ca1ba40dd80df615de048695432143078b412152606283a1ffe2baa15d583fd956202bc507ff8aa1d0a183dde0b9285f105f389101595c23bc08f2ac020a123dfa142caaae12fe209e0cb08dff039001d24575e333a0800aabe4a410285c118e84d2420c897b820f1dbb847781494092c89360a7d055850ab0c9f0657aac405686aade15c28cbf8200a10a811dc0496449b824d8573286ec0386039dc211426be0cb08720073781d240a7c916a0b8d040042e4a17c417ce244002aea20bc55fc1ba40e74422a291a4fa20800886602b0220d84d3cadf90dfc8dff437481bb00e882b5b55070400448721725195eab4b421d021d808042b6302eb236791a1c0d26035001ab00db0113d4231231390868052e0298019a012f42b5c4236013f03ac42f7c0c842b22159481d85090cab02090b2b52090d06040cad06554238863a8200a125911ee88df037ca7bd0413c37d91bf686e906ef81ce81d1c441a22108fa20b92ab4702eb25c9d55ec17250be20be71220245d8200a172556368bdf02f882f9c55068626522001bb01bfe2b22159481219090aab300413a11e40eb29176082808df024b223bc0eb267fe1ffe076448bb05ca46fb237ed0dd20ddf039d03a39540417290dd08dde43748377c0e88073c550105c94657a17591b3c8d9f468701a200db006dd0313219d0643c17251a2ea4ee4346017c4a07c23bd566c1725195eaade0321032fd0bac861209840d9e8200a11e9567cab34413c1961090c848542388237c092c894e04a7814f90b8c867216dd05c94370a37191a1c068a036c01b40341e189a121c8caf432c232fd260e0ccf066b8333914ce851e051f819f9123e8b7f28a5064103202abd851f04e58200a3a3d0e928e96437481bb01bbe0df606eb81c04090c84854413a11e011be125a0802874443a323a390dd206ee06ef81ba00e74070d06fd8209d423e841e090d1482134d05c94657a1759555e8d9e433a1dd0848721460202c863404fd828fc09f4846d123f05c942eb232192560367e0c7caa1e113e089e186f06e846eba1ba40dd80df606ff81219090a8470023c04968200210c4157e8560457301068230c1001121c8fff0467811a008d2046a024683b780ef80efb477f83c18100c040602440245953d4a26c657c31ec0c789b5608f4209e0b948e7703a2817810cac85e80cab05e04374873a82de29f682e4a32bd0ab0291903c2a1a14545005d646cf2367d0da08d0e034401a281a4c06ba036281b600d2206b0036481b381b9e0dc60627218990a202a391514832bd549a853002950a471195e8cee08328186454780b2e045381de52222055d42b49e008657aa8fd0c240cbf495401dc519ce0cef067701dc913fe0b2e0773aa61877b432bd0ef2a91c4657a33b8165ca7c6195e85a4077b2a8c8197e867406770b2e948d8caf82e521c301cee074514e1842280bc086480cad067452390bdf02880172553780c4e436c21b650db48d0e034401a281abe0d7b036101b200d9a06c606cb81b701aee2a0b42f9017c40aba8b2f077b216900b7828a053ed05a914faaa81d4dec27fc773c1725153c05f505f3815481dec85bc14fe03b9d0a04852a0a010649047b02cf9090a8e5f43748df68efca9e683bca2b1c53dc8552077b22c183b64a79a1ffe29e10583076c853cc0ef642cb2a67c5bbc16f025e8847a023c06fc424b432bd1ffe0ae742ba21148089a077254e783b9d53a00b76432c819000cf029a244ffa142431b41908597c291c0992102b4376038780e2807200274214f909b48a36080a11e882e52847d211405ee195d0867025708fa82a3055d8657aa53c53040626436c234381a9c06a9036401b340dc20dce065fa339c533e0ef642d229a98386a1bb83a343ffc53420ee74290019000cf285720b750fff3bf7299d144f92f682a9031fc597c1dc509b2298e124b22a780aa428e0077b219e50b780649047b01478167c928f3bc705c94657a17d018fe067604e303bd90ee488f60523812152352778e0b9285ca4657a1858185e06180617017c817cc05f1120f21dc9197e86e14371234380d100d26034881ac00d9208a7059783bd90b7805a414ac014001dce8a470324823d8090a8df646fda1ba41bbe073a0efba3a380bc08c6e0cab05300295014081dce88f6097a22c180ef2856908c50caf46678184819ac066803bcaa5180c4ca8570db30616030c01dc9160c0401432c211f00b5220ce118da12400b68142808aca52b10b9086ec046f81cd90df80827437481215116c0e26072b83a3c3686885608b50afa8657a1b791b7c8dbf468701a200d1406e1036301b680c4c8c2e065fa33580cd01632195ea890544f0a3195226285b486b0caf4298014a8142c050d0773aa3e90dbc8dbe46dfa8e941a1c0688034501a400dc20d1f034a01b680c4c861806170229c197e9a9b08c50caf5469219a00ca028de065fa30b80c4c86d8436ca34380d1006a206bd81b080d9006cd06cf036981b9c06c6033caa380492c07794563a88887ff81548efd417250dc286e2468701a200db006c90313217c8492c0b2f143d077982e4a32bd0ca285f1063b818990db086d9468701a200dc206c6516105c94657a17591b3c8d9f4368234380d10068a035d01b140db006de0364837180c4ca787450b03b9d515c0651433a032fd19ac1632195e86680328032fd0c320cee059703bd9222205bc02d2823d80aba92f442a302c183bcc32bd0a102899136aa1965421432bd486a9dd803340329d1b7c86880356813e877341725189c86d84687036780baca86142860ee68657a3ffc50f686300328032fd165e0c2e02fb219e5131c85ba422905748d1e8977477b432bd50c226d5432c8a109254612024657a1b791b7e86e051d2834380d140d16035c01b200db406bc03132157519dc06740597055482e4a32bd172c2435432c87bf50cd00cd60653a36f90d1006c60b1905c95417a3adc1f4e07d843408a0c050988b9650830caf536aa1964508492e942e4a91290bc40ca751d2a779921a05c98657aa0c024ae2435432c877651a1c0d360f7ea19a0194e86e0468b01af0260e110811f423ae82860f6e8200224390b92a78f421d021d810ee043c03b303b380ed40402020281224122e076c434089fb5172c2815062721b690d140dbf13f20470521aca0444c18261711ec0461821a0219c4fc805c94657a90d50cb206120334077651d7e8ca74687036fd1a5e0d5f06cf01b840d140694036d02c1808c48626487b8295817cc05f10cfa01d8508ec05bc02d28140425e888f60eb305c953f089f8c0bac8d9e468701b600c4ca78742860758922501520955c17254f901383062721b610db48d0e034501ae00d840d9e06bb836fc0baca7d1429804628657a4a8c4daa8ca642aea19d00c78067502ba855482e4a10d010ce27bc02eb236791a1c0d26036c011890c4c85304f0f05c945e3018400bc4279d13d3011890a6026d54653a48e80dbc8dbf4370234380d140d16035c01b680d78055d4cfa0554869321a511a1c068a035c01b841aee0dbf11fe855d8657a8e9436e606514653a14c0142c04625205a34990c320675068701b082bac9acd0fc20fce434089ce04ec4276953bca7508eec9e908200217250d0c8d0f4344a345d31c08d0e034401a280d180847036f276d82e4a4421085c04310687a1a251a2e98e04d0301a200d14068c035c837180da223fd0bad261902e4a3139255686d84687036788dfc1725172c275d130c095dd22749d414cea1ee20b928caf434321a2549dc8d0e0345017c4185c06de06e323fe92bb831390db086d9436d234380d10068a069b034f81af60d870366836781b4c06e106e701b000d8c0d97036901b981aee0dbf4b8123a5138ea30bc0aa02440127701899157e86d8436ca99341a1c0688069b034f81af60d870366836781b4c06e106e701b000d8c0d97036901b992e049b4d4df218e01381831390db086d9436d234380d10068a069b034f81af60d870366836781b4c06e106e701b000d8c0d97036901b981aee97024db09c060c2432fe488006265356a15750db08ace0687035ec563c10010b92855a02a882a7c4db02440127701899081a86d8436ca10581a1c0688069b034f81af60d870366836781b4c06e106e701b000d8c0d97036901b98161c05d652e0217882c6c18644daa850c0f71242748630dc6197f26c0430c89b35153e26c95361a57782e4a4b89157ea44a4831040042a882a7c081aa6c302a492ab920b29830142c90c6080085c95220093b80c4c8560455fa1b610aa20d0e0206a36780a94175a4d549e690f7904004983867fd0834231e0800855d4417a3f4820021725195e858812c0a1a044bb8a619533f21b851b8c8d0e034501ae80d8a0da7036c01b780d1206c40368018994d0c05d65213a2f180bc40a1602aea1945108e2578033a0103548168416347b05c94657a2e580be405f10328a19a0492c309a4c8485c94657a99d90be20c2e065fa19a1311493b888441001121c85c94657a1430486a9dd9492b877600cb2066806870523433260ca7469b035581abe062646df21b810be40be602f881a201a2c06a1035681af00aba882f0206a25e808441b1e4f07213d508da0501451f891f820021540185e24400313215750db0882f068708fd11af64416080085c953148910049dc0626436c21b650db48d0e034401a281b0e0d9e0363036fc0bac8bc602f1015750ca2884712bc01035082c16360b928caf530f218400bc40cbf433a019450dbc8d0e0343110882e4a17590da2868c068b910892250983130241725195e85f202f8830b8157e8cbf435e219a01a2c06e00ca306e146e3234380d1406ba036c01b4047d6189a0b928caf52fc02afd0d7486bc5220234381a2c0d9e0370096c42eb410010b92a5f04553817c8488024ee094685608200217250bac8d9e4368a34380d180d26035d01b600dbc0d1702b0218990a92040d4213068390a60231a160c4bde0b92a577062721b610db286da468701a200d140d36069f035ec1b0e06cd06cf036980dc20dce036001b181b2e06d20373035dc1b7e25c002b0291388dfc10010b928caf52ce015750a8c054902a402b1c081a85d6421081088108c25ad4617017c4197e86300ca3090e4657a3ffc0beca3f4063b831ec197e9efd42dc818c00a60052a0296019b5094a0b5f123f0400448721725195e8fff02ad0211c081a8415020b020b8251805d642f9015400aa40be702b202c38194c856c058ba78340a5405b0465fa243cefe43cfc1ff60ffe1287217840a90252a02b0295b12b942c9c58741a190d128d0e034501b612b6c4421086206894cff81a2828d2313a0b928caf432c23ffc183e06100308817880fda87aa52a08442110ce06864344a34380d1406c506cb03718197e8ce7058308d3d125c0897051b016d00b600b1e4236024f90e048e07438221ba40dd80ddf074781d040e9c0cce431c91b28657a19610b0c1e6710672119924488de7437a21a250dd20dd6034503a3c0e80074c06e3032fd19ce0cce431c82d9c146e339a0b9286ba46bb235dd1a1c0688034501a181a6c06e1068f81b181b2e0694036d04d54189c9067030881788221013070463a944427f2221e121c849904978b1e82e4a91ad183e24f802eb236790da086d1468701a280d180d26035d01a701a2e245d4200244200ac085490206a1098c70c10010b92a4ec42f902a9c488024ee0206a1524221015820d0ca4440d13040042e4a32bd492c07ed526102afd0d748d7646bba91011a1c06880345030b80be20c2f0343034d81b0e06c8036681b840d8c0694065fa19a019ac130704632231d499685493c150400448723ffc28fe840d4487824bc08480b773c19090e42e4a91bc492404310884267fc0d0c8d0f4344a18991a1c06880345017c41a3c0d26035d01b240d38055d498382c180a8a07aa518da24b8112e05b4048fa221c0ae28462439523959094209470374837580b300e8f073703f990b4a76ae0c24054602aea90792204161849008618121ba1ed1199e0b670f3c01160483c8b8e4232a151416fc0de7494121ba4111e426208008caf5220018990aba86d842a4834380d0c0da6037084890081aa43902100211848a832fe26aa8dc6434501a248844172548b893554370a37191a1c068a035d01b600d1206d00312217590be41108157f05c9462721b611a1c068606cf017592210913a19ce0c2e097da17d90b4a0c7f1fcd0400497124aad154e4a360b92861005e3017880ac0a40748810d0e034501b601b8c90ea0d748d77468701a280dc206da09aa8626830908fd50674186047d81ed224907c160bac9e900ee80d9e82e4a32bd197e9dd94687036783c1205d64653a470c833c17250dc28dc6468701a280db006de0368048b862741725195e85f206170157526f232fe0bac91c40d7505c94657a902c0bac8d9f436821a200d1406dd06e3019111ff417250c2005e2095a06518657a1ae90d788d0e068b01b840dc00cbf433a06518912865182e4a32bd172c061002f101551197e863c0ca305860fdb0400431321b611a1c0686036101035084215d20b087b6a0b92856049d90abf82002158147c2841a09b60d9e82eb230b865fc10010b928560455fa4114083405d64463a17c80d2c92af0c4d23ae421888f411a1c0d360983a3cc835d01b603bb210453e0b05c94657a36784778056046bba1af10d140d16036d01b800c4c8ca64653a19d00be27826080085c94951810680bac88c7434a21a590d14068c06bb836dc157e85f20c4d05c94657a681833fe0ca74627218990cd005e23d2106de46dfa34380d140d9e037081b6845bc189a0b928caf51c6032fd0c82239102eb2367d0d100d4603580263c280c1844151c0c4e4955a10c4cffc17250dc28dc6468701a280db006d0232b04014242a25591bec845a21f30485437e21bb0ec2c2df82e34100519fc0a6f0a67040191d1e874843a4a1d290dd20dd6037601bb81bec07020388039180e5406f9071381cb01bae0e1f03948209d46c08b4f0238048691aea2e180b848d6a090a9025023d22088897a16941fcc9935062721899183e06160da001594116c15f2080285c9518da33f80d0a0a77079f81e141f5e07fe03f303fe80ed80f3e03d523f381ffc100644ef816081d1e8749474b21ba40dd80ddf06f7037d81c2c0dd7073b81c04092c893f0d3008530090a84865156011e008e491d4090a23f990828041e0b93864d4320098e602eb230b831348a010b5205a505a783cfc0f0a0faf03ff01f981ff4076c079f01ea91f9c0ffe07f32277c0b040a1f1169a170445ea8bfb117c812590dfc8dff437481bb01bec0e16117c0375c4558241a127e628608028dee070b22a382e4a32bd0cb097270ca7064d426aa0c4e43132307c0b7c0b7e024b21bf90e0286e906ef839fc1d2e0e9606672333c146e8b620b928caf430c830bc197e90670bad0ce6465fa30b80bac85e10c7306585142012590dfc8dfe46ffa1c050dd20dd603760377c1bdc0df6070b01cd80df20e27074303a7c1bae0e9605c728a98120ca2ac0b9386538326a121449aa831390c4ca28b030b03339149c067e51042281cf2e4100517f604d844d7a12f80854209e0802a2a145fd81361083c11ca0b928caf432c25c9c329c1935090a24d54189c8626430b08a2c199c8ce70527032fd0cfc906702eb22f7c0c9c84c93cb905c94657a333c16ce0cbf43f6a30b8817424fc314212144293198c82e521961446c07a9078701ea91e9c0f4703d401dc40eac07a204ef814444320118e437601bf01d0e0485512d02e3d0e6c8e6e4374837580dfc0e36024b255d111de0478028ea198019be0655465722fbc64f41961129e0496437f21c050dd20ddf038d038f80e6c0e9602e424cfd17f611d403d02890d19f60a470667233780caa8b3642bd0658429f219c828ec8530092c86fe4380a1ba41bbe0736074b0172144142e3e080285ca5104a2a1c0a8807e5040f83f390a22219008c721bb01bde06fc0242a12194426049644a781298171e93520e6d06ac09f905c9421a010c422108686468701a800d5806ba027e215750bcc25ea0dfc870143748377c0e6c0e9602e422e3d08e4a0590cb10a1f44030fe6447ba6538326a1b4349aa818583134864043f6879e08c721bb00e184df6437607e607ff0463913be058203760375c0df8048542432872443d8893f04a7213d8200a1961092c86fe46ff21c010dd20dd6037701bc40e200e3e039901cd80e580e1f039481721431c11a5029f2159416dc867010e92107022641005137c89bf44db22738083c04e60413a215857bc196142980496437f21c050dd20ddf071f01cd81d2c05c845c7a86380b6445ae0802a19208c721bb01bae06fc074381215090ca1a550a6011c4092c8827481281bf908f406e9039b01721171e859242bd21a2024b28638aba419610dfc86e9071f01cc80e6c05c845c7a8638234a053e45b7233780caa8b360503215e82e5284dc32c41d11426a464a0b948658429a028dc42ae14c1024b21bf91bfc8dff4380a1ba41bac06ec06ef837d81c2c0732039b01d101c4e0e86074b01215090c85c845c7a85b816dca16f509b9dab87ff1dab8200a196108e205920413a409408540428023d085781ffc0cce44ef819f013ae183e242905ca432c232b90caa8bef0316033d864f417290cb0893f109a88519429886ec08c72315c0c5806551ffd040146eb81bf0090a848644771058909d01f981ffc118e44ef816080dd806fc0242a253c08f018a1331905ca432c284b518ae062c0cab0745474721bb01bbe0e6f06fd82e3d129e12160802918e4376037bc0df8070c073b8121908e4841e423f0655432b217a031d47cd065fc422826c410050b94865842ee017740bbc060d060f017680cc40ffb47a7a14440d0a05a9106d883ed0dd206e8037f0125916fc0b8f4737239bd1bac06ec038881bf0090a848644770209d0838041e09bd04014378837b81bec0710039b01d10090a848642e422e3d129e14c1024b237f91bfe8dd6037603a1841be04de420f011c9104e902502c9011e8193c19560802841c0239216c4226428d841a609be4388a37581bee0e6e081a8486824d01274090c85c848b386fc903d229dc0a6a05381064214447fdc19610a200f3f03d523f381ffc0a1e10490828d0920088e02332379d0de886f64374837580ddc070e07278395c0e7407420747838180e2207381044a169409021277049f215940b8205b51044246d43274827911fe13010fc124a0c92f440810dd80dd706f781bf0410004014232a52b4104e84720214090785a7840810dd80dd71046077c8fc14223808e00b66251513570b9105ca432c233390b7c1df7430e0187889ac20f856f4379d0dec86e9037701bf80e7077560b94865850370815518ae062c07ff21a140b521020432aa1bb03a2c17290bba05de07fda1a140b52102043760375c0df80485424326c9140840de7437b21ba40ddc06fe039c0545824b416c80b240cce467b06558200a17290b101f5a1026a25bc1e7e85a9229f04015020a207c1f9c868502d4840b5267086ec06f7811c9093479ae405a07aa4342816a4205a934b099c21bb00a7c8dd7037e012153648894e06f3a1bd90dd206ee037f01ce0a5cc1005403a90064747a1d251d2c86e903760377c1bce0dd703808119508cc94ad044710088200a19613f7c8490049702238293c046646f3a1bd10dea86f64374837580dd806ee037801c381c6e0e4f072b81ce81d1e0e060388839581cf6070c039081ce00a7c9fc243300333c0b6a0b8e449f2172116de047e046f816a40b4a082743c283ebc0ffc0ffa03b607dfc1fcc84560fe4a1380148e07c84ff101fb50b007f720b948566030a015c53d548bde137f07ed42b2815183faa8a9e042ba273c57bc2439195e855d435d234381a6c06c803708247d197e88e70320859882e5226d80a5084dc44df279980bd817820cb09fa20667226d8a5c410050cb09f7642d487e583f3e04654233252b408901faa066727ebc0a7c9f171c7d06584254033ec092c9e5f0dfd0e8f474b21ba41bbe0e3e0380814f90950125a0cb09ee508b71efb832c2379d0dec86e9037701bf81d1e07210eed849682e521961187e06600fbb84c043f048de7437481bf81c9e0e57073f012590aca1db705bf022bc0af89dba15ed04014232a52b49474100517f604d84f8a026bd097c04654214882782b31f6b8816a4ce12ae806ec024b252780df806fe4242a1ba41bce6c920cb087ed48c80119922ca1e4006f3a1bd90dd206ee037f01c84092c853e45bf0293c25f02e3a0a7405340f9983cfc0f0a0faf03ff03fe80ed80f3e03d523f38146e0a360fa422fec3e281f3508cd06584f9a811991bce86e9037f03a3c092c8cce449f82dfc3e6e1f3803da222bc2aec55fa09c07b6a09dc1eda0f6904483e490612189d040142d4840b5267086ec049b037bc3e520466420e0472832c21bd922fc86ee033911ae832c279003cf00cce42df02e3916dc8732473321ba41bac06fe037a100a837481ba00dfc4022080285ca46f3a1bd50dd206ec037401ce80e1809af426c225f8097c05e0426688278f48062682e4a32bd0c50062903ff219490d024a7e0d021993189d1db7029f250090e42845503771e74892786ba86eb06ea831d0655832c229380cf40cf60274a2e3d2256389a0cb08a4706471de082e4a18000bfc175a1d1e8749474b21ba40dd80ddf06f38375c0e026cae0dd20e1626fb040142e52196108b0046546f3a1bd90dd206ee07130393c1cae0e8f074f01c840e7010063d9107360b910cce4f62a1510f5ac1961199c85be0527018783d6a8b8e4efba14f913ae92200f59078d50aca8a07024f126b82df018782be41470ef6c10050b94896f025c01e2508b004654abf84ea832c279003cf01006066727a7c08ca8466422c011583c9a1eba1bce86f44374837580dfc0e0603a001d30092c85b508c10172119cc930f42c8063982e4a32bd3d0a0cbf4370a37191a1c068a036f01b40341e329a0b928caf4617019d00bac9e49194d05ae0cdb040044872233c08d213ea194e9b4509f507384f39a1bb808ac06f608cb0736439c21ba40ddc06f60232a1199115e4cd6126e1a9a08cd0ffa42861e4883089190823324cad1bce8479022b01ba40de04cc20dd20732039b133982e521355135e85ea0f29a325823509ddf4376075082e5230fc0bc08c0f439d21ba473d41005088c088f266d050c194d11ba1b3d05c94657a1828182c0ffa43408301818ce49b61d1e8749474b21ba40dd80ddf06f38375c0e0204654d431009822c019613c44846542de0379d0dec86e903770395c1d1e0e9e039c02be9200c0cce45c7a1668149c19fa0cb084580232a379d0dd20742074783a780c9c1006066722938dba42439195e851409eb090e47ff82ddd094004a414cf063109f906300b1b05980587058c820c0b1e82e4a32bd1b3c06e13bdd040044872233c08d213e218cc6d1e1ffe0462431082bfc0b7419e60b6016320aa016ea171e912b0dfd0658474783a78ed9c525916f64aee0dec917e4377016c88d7448842eb416d4673432bd0db006de0653a329918bc067406732307c623c19610e4007490ed0053e838b01c64eea41ba41c7c14fa199c8a4f0a7d1d84195f0caf466b819a89504429c5c7c13d8282c32bd0d5206e1362912a40c4d1b1f0dc305ca437f237f91bfe86e906eb01bb01c2c0e27038c01c581cee04d5427b025f8136e050542f0217e8274c76e42e542fd861f41c301cee4b860a4c08ae029f255a8232c19f866741bf90e0286e906ef81cd81d2c76ae0c7832fe2680196208f81d800ec4876940b04762e09da04ee03c423c393b3e71ca146e333a0dfc8dff437481bb01bdc0df6070b0375c0f149b770ec9871a4242c10050b4a0f274adb271c4371e0f174de6082789fd86f28d93475d11bae86ec06ff9c72845b932e836c01b78189c8668194f04900497075ad0a7410064747a1d250dd206ec06fb0375c3ae284014437010d4413c100538a809064e218209d299a3c3a27f675a60db0313a08029d2c03c4213b8364c842c0ea3a16941e4e9a1b02c104b31189c854502a30307c0f24886e021a82c180b68082743742375d0dd206ec0388038f80e540e1e02b8a26d809381d310a7d05823a890749098591598200a196110dc04350413a1ba11bae86e9037601c401c7c0736070f01d24136c1d31029f212780a384db6121c851e029a06aac34e8247e3a021d1e0e938735c13be729e0b4a0f274e2c87150120c86fc437601c8039b414fa13be1d1442c10100510dc04350413a1ba10dd20e3e38b5040142c1021b8086a0827437421ba91bae86ed4374837580dd806ee071f01cd81d2e071803a4838b8e4d4239838861cde447f0277c0b0473ea093c14fa0802865844370209d0dd086ea46eba1ba41bac06ec071f01cd80df20e27070f01d2439ce8a4e08911cb5832c214f9093c051c051b1cc286272329d194c8674244b1cd942c10277c38c67146146c3c3a39761cd642bf1c4f84ef819610f149b770e5a814f9126c049e028e028d8090c8df6437e21ba40dd806f80387038981d1e0e6f026d0333938ec05c6433e023dd099213a61c7c8720437481bb00dd006fc38950caf428f0291c1e2e9c7b427f234380d6086d8036f01a200c4c8ca64371123f8242a37d91bee86fc4374837580dd80715071783a3c0e9807200737819610f1484f60dbb8722d0a68049e028e071d80b8c8cce4793a33d838e205061e2f0658429f21478149c0a47066723c5d0b6a1c7b468701b600dbc0c4e4653a307c18bc339a195e8d5f0370827f918f432fe0cb0849e028e04d042e34714024b432bd18fc1589436f234381abe06e10a3889fe847306978092c86fe4374837d8dd3c1694170e1afc03c5256d936ee093f0e032710ce2ac71583c541478148e1a4b1e2f1b77374b1b7737b1046c03c521430da441608e1fc24fcadb47134378c7116092014280e2101005090a84864e218237c413c1e290a186f2608f26ee60df886ec0d899159832c26f2909201c2b459f850a038608df6437e21ba40dd80e8f039004565200c6fce0802848542432237c3758209e08029c18480323a3d0e9286e90376037d81bae1c1b4e0d0121911be082743c521430ddd412150b4a1b681e4f065843c52143036ee1c094ddd07018090a8df6437e21ba40dd80e8f039006fcc8acc6fc437c81c004dd2a1c8118ce06ec0da3a1bf0821410050cb094280242a209d1bec86fc446f81ba40dd814ac474781c80093c05b522ff0401432c21694292c0827446f8121929588df64848a16d40dd20b7a26b104014dec050a0104e88df0243252b11bec849e0374852a00df023de08029ba5471f21c810dd206ec037401be00e180827447ba3c39099204be09ab1bc63777118e437601bf0dd3c40191d1e8e9643748377c1bec0701024b224fc2b6c8b3f34c71bb334c9047a376d0f17423d028581e4e88e6023c9a5b849f812590dfc86e906fb038f8168c6eae08f469860f14850c0dbb86e94090c846c36910caf42d283c9d18ce1a1b0653a18990dbc8dbe468701a201abe06e10356832fd09f28cef033a028b813fc053e45238f178200a103837008b4f02390319c120c8ca74473011e40dbc8f174687028fc1abe13fa090a90250473011e81e2e8f27451f85625237213fa0c621b1e4da28ca782df067e8657a2a7c0aba86ba46bba34380d1406e1036d032fd0c32189a14de053a080323a3d0e908749474b21ba41bac06ec06ef837d81c4e0dd703808160836aa0496449f9a608200a124035f81a1b0313218581e1c94cd0413a6d0c120c846c03c52319c194e89f646df21a20356c10050854042813af04014d9b024f9120c844a044b8209d09b4042a021404e88200a1729093408df02b8a209d0a9a8bde045b026fc09b4275a08028465423321154115c4cca0f108582362304014232a11990850041c104f0d0e0d59050c03188146027cc32bd1a6e869e434401a300d5406e40d7d8cbf82da016043c942439195e9a650d4c06ab835f486d8436ca34380d100d36035481b840d5a091f4d7d832fd0a321afc03c5218c427cc14303c541868889c2439195e8c4e483286b191a1c06ac0d5806b5c092c86fe4380a1ba41bbe0df6039b03a58090c846c0d6f032fd0dc8868c034f0247d0f14850c051784f8832c2333c0c240cce43c9216f8160c2e3e121c8caf44970247d0d3c868c0372032fd19ae0668030901e49160c05b40a56211b013ee1e2a121c8caf432c234d80dc2091f465fa24b8199e0612024b21e490dfc8701458301ba41bbe0736074b033390b7c0b8f459f95b68334125884872243c0a420caf4228012b009c486a94355234380d100d1e069301b600dc40462462724194197e8612110f06f6496f05c88487214e8200c8e8f43a523a590dd206ee06ef81c401c3e070104db01259125c1a74048fa1484d40410050b0804654233211580888209e260e0450027121aa51a1c0d26036c01189189c8440060f826f8787432bd1a6c869e468701a300db006e4062724194183e0cbf430903c390f248897137d093f05a315b68242a11e00b423c9e0b4a05a830910478047783c9d1e2e9589463f046e428041961129c0a4f0242a37d90df886e9037603a3c1cde0cce42d905c68ac4a31f8283e1b7a195e8cbe03b303bf825e686da4cffa1a280862054906bb856082e4a16350ca2854823851a1b03132313920ca1a0e436f234381b3c06e121ef05300295011891a4c8694434b24e0d1a1c068a034601aa41b3c06e106df836dc09c8910442e4a18f0185c122d0ca306da4cc9a1a280c784cea0b928caf4b9386538197e86300833819450be2175a0b928caf46532329d0ce805f1031801788cdec10010dbc8dbf4370234380d140d162c230400436c21b691b6e8d0e034501a300d0c0d3606bb81a58b06c1725195e8fff031323139338e86590617033bc0ce80ca6436f236f91b7e86e0468701a200d140d160351035581abe0d9e069701ab40d8c0d97034a01af0131e05d64231215200bc40bc70308814b80aba85b0058f22c5911bc8594027ca140427ac1725195e99bb468701b78194c8ca7463d818c00c640cbf489885d682e4a32bd1ffe0d2f036401b341b3c06e1065fa335c0c6010670653a17591b7c8dbf437022f980be40c2f02f881a200d140d1605bb81a840d5a0694035e016550b30897a0231215750b140475452b013f0a45c1a300a6060f6195e86d8436d234380d1406e106df92d287e701db00ffc0f3e079f81e141f5e0ffa07fd83ff81fcc91e448ea05c9c326a194e09aa81899189c86160cad8657032da88ee022c825590e0a86e906f7037d808e4241a080285c94657a1961104e86ea46eba37580dd80725039606134324a0cce42eb2339c0c2032fe2fe61006080285c94657a1961081c04140c91065200bac8c2e065fa333c327e333a0dc28dc6468701a280d7406892e4305e10ca287aa821288c682e521961097c193f066724bb8c26c3a3d0e9087494374837580dd80e16039281cb01cee64be0db086da468701a280d0c0d772e4305c942e5218990c2c192502eb217840bc087aa425f11d885ef82abc116e2bea080085c94657a3ffc19ce18e443760375c0df8070c073b86400120c88e6047781f2131ce040d43432343d0d128d0e034401a280db006c90367037180c4c8cbf4833817590aa40642316f04004200a32bd08d8041e07bf2639809a004d5426481f210a1218e70206a442d0d0c8a2f068701a800d5806d80b67231390cd0097a09f90474316d05ca42f0928b870701d4031aa594a260e231a0b928686468ba34380d1806ba036c01b440aba8c4e45e305d6820021725195e8fff0473023bc0f9098b60206a1a191a1e8689468ba34380d10068a034601b600d9206ce06e301b440c4c8cbf430b0419c0cfc85d6463b01548185e4b921ffe042e055304fa10d748d77468701a281a6c06c8036681b580d2806da0983823190c4c889f061ba2ddc0c8416620800840144872172517f60a1f060302ff80c020fce03b601ff81e7c0f3f03c283ebc1ff40ffb07ff017591b3c86d04368a34380d14068c069301a701a2e091f498384358221007b444632231d21260526027881134088008860206a1ea90fda842005bf06178104e84be026c238591c2e870c4374837580dd8070e071301c901cae073a074783a781cac07200900132e832c21ba10dd48dd74374837580dd80e16039281cb01d3e07490c2684cb9135e8cce44cb11ee832c21c801cde053e43390b8e867f01a1014de053a053b829e81a0c05c20b900277cc1e42fec4d7c1a5823141001080285c9432c2160830468a7e053f815000a840eee03c881f801f8e080f03f323ed9199c8c0603a421d2529d60dd6037605ccc3d6410050b9286584bfe22fec180c0bfe030083f380ed807fe079f03cfc0f0a0faf07fd03fec1ffc05d64667236790da086d14747a1d251a1c068a034601ba40dd80d26034e0345c1c2c0dd7086b026bd104e84ca0f690401432c25fc41f9c0f3f07fd83ff823c88cce43a425cd43a4c10050cb097ea44b301e400f32079c2f390400432c25ee908040806021885f142fbe879d03f201ff0bbe45f311d1e87484374837581c2c07060beaa1e680fc25d2e2e82972e450b04df42f80974b422681f0511de255a0cb08cce430401fc12efe972e450b1772862783fdc0fe4972e450b175a8ba0a5cb90a6008c6434a2465c9f4410050cb085820bd923a9c0ebc0ece03b5179c8200210050b928caf432c25e882f368c4f0314018a40f3a07e403fe01945199c97900dbd0401432c23b781dde0eff078305d2866741001080286584bc4a18200f3407e107fb84bcd199c86d843a4a34380dd8068606eb810350840209e2e82972e450b05d682ef2177b0bbf85df51e3c14830f130fa60a4187b2832c25d2c66741f2829061eb60cb09772066723a3d0dd20e1609be976782e521961187e060e060f02ebc0bb407c64264813a52e98389a0b948658461f833391d1e974b437481764176e07c1470b039e809924d320b948658461f818b00c5c05d805db03e3d21d008ef07b3a141909920e2f4374934e8200a1d210e928dd6037601c181bae08274477011684ab410050cb087f203f803edc0f9c079406672520c0e90874947af237580dd8070606eb8209d11dc045912ad05c94ac383299194e8c7b0319017591b3c86d1468701a300d740d17088413e88200a2078103e04140b88218201d9c0eff03cc81f800ff80ffb46030160813be161e1ef51601427005bf917f60c0602e5219611ffc0cce4747a1d250dd206ec070b039dc135e91db04cb05e0820021725195e86584b4b05a600ed807fe079f01e141f5e0ffa07ff03f99199c89df02c103a3d0e9087494374837580dd80710038c03a180e2c04f607bf2588c0f9085090b60a18d40c6816ce468701a181abe0d9e0370810350bac8cbf423a013180c8405200a030caf435b01ae827d0842e08842442d0d128a2f025681a2814ce8dc628e305c94b58a34380d4006ac035d01b6027d08c4e4217010d02216846d0517813f1178e25ea0800890e4343034d8081a9108048fa4c1c154c0abf4971211b4145e0d7646bba307c0d10068a035681a5009f888c7425d01100137e1eaa2d2809df2d2704004af405c9875315b6820021725195e967f4314018a40ed2078203f8a19450b0406de4370234381a2c0686035e0103522100aa6157f06584b04033390e90874946eb01bb00e0c0e27038c03a180e2c04f60b11859ad25e68fdf43e2a1b6923aa56260800890e4b26858a10874087603ac21d850eb2850c02c1031f82b1286de46dfa34380d140d5f034a01b6808c48626452b018582ca208b712ad08e60253014050984275e0800890e42e4a233c08d004690247010181dcc8ef64773a143018ce0582063f056250dbc8dbe46dfa1b811a1c06880345034580d440d5f06cf01b840d5a06da035e0140113ec86264a04a134417cc263e0b04161e03dd21ed52b0e56260b9488ef0283214110bf819320a1858722210502608008c670653a1b791b7e86e04ac3834380d140d1603e701a181a6c0694035e0103522101307055fa109846341da81e0c0ff703f9216082b0e158b0f7d09df0afb2313c0ed40f0603ce01f541f8e0ff707ff247947b3c1961199c8e8f4374838582bd88bfb026c212f8180c1eaa080085c9490a2579114fe054007b7a1608a6bc24392ba6891e03ac23ab90a180c6702c10329d0dbc8dbf468701a281b3c06e1036d04194882456d82b9c8efe03c10568c3b9432bd2b9015b7465f01ef12b321ec60b928caf4314018a40b980f664328a16080dbc8dbf468701a280d0c0d3606cf01a500db4421e2b3056460800890e42e4a259c096c076e03c681e290a180c670653a1b791b7c8d0e0344034d80d5a091f423689f6848725661091c0ee642860319c0b040ca7436f248746dfc1430ab4447510f6c87ce42860319c0b041587194f078803b903d790b04158707ab2143018ce329e142c0c7e194d06de4370234381a2c068606cf01af022104e3622a0379e0802846546f3a1ba40dd007050413a23b84ab455508ea418e88ab446390dd806fc0242a253c129c0b8f429f21ce51bbe1c8a0e4286ee0ded090e46338329d0dbc8dbe46dfa34380d10068a069b035580d5a0d6e048fa4c1c145e046d091e0a678370248542aec10010b928a7f02a0015040a84080f0a93a14e00a7414f20200a46390dd806fc0242a1219129e0478020f01070171e8fb6439b239b90dd20dd6038701c44136c04de460f816080b40055d435d235dd1a1c068a037081b6889cc1729158c94db05e785e08a790546914ee10064747a1d290dd206ee06fb01c401c3e048644db14d88a8aa1c451bac0e6e2609094f171f0401432c21608097c150044db21c391c3e86e90377037d80e6c074a05c7a1721129e0b7f0483a333908380670137f04dc426ea1100112c0c1f03eca15b11afe86c0468701a200dc206d922731171134f0b3f02d4816940fcc8fb64340816081ffe055d435d235dd1a1c068a069781b200d9a06da09160419416ee059642caa31f823ac17290ac285f8158d14aa08030b3f02d4815750fcc86bc42860319c1a2c06e0194f10064747a3a590dd20ddf06fb01c080e02049642248237c127c8b86090d06e846eba1ba40dd80df6039b037fc090c94200b9105ca432c230fc0cc00cfb05c7212740b6804dc44df217b030ac111423341219235245660838041e09b90658446f812191bec86fc437481bb01d1e07200989115983742375d0dd206ec06f3837fc08cc888e092d065846eba4aed0dd80b7a06ff81d2422b2930b092d0400443314298340831f8194c86de4687035581abe04f413fd0c06239d04004216810c0206c1001121c8686069b04e10206c4e208e741725282209a749c1a1899134c8bc705f305d682900cbf869b21a711a1c068a035201b402822269e1b8c4d561bbe073c21150e16438621c350dd206ec037703a3c1cde115943a3141e82e4a17c04c7c34990d2a8d0e068b01b841ade135514cf0be60c4d092e092d040042e4a5104118e84420206a1a190d128d17468701a280d1806d806e301b4426aa46560b928d2649c1a34380c224742080085c94657a17480c140c16031221b610db48db7468701a280d180686035281a58081a89a7420c88c7842f840d83742375d0dd206ec06fb037fc22b28486449b849688dc09fe899f8b8f83742375d257686e9037601d100e92133f22b3084e081b0b1742c6a19a42d84172517fe4d7e0da2175a207a4e220b928caf430503058312c17252710135502b022afd189c8bc62713053e471f21c850dd206ee099a81bd8233413c878742a98206c10011ffe0442020d010600b602c7a27d01f3a0ecc0761489ea34990d288d0e0345036781aee1388271b040042b022afd271a85490553103e8200224390b9284ae09e2a34381a4c0698035d01b60237c88c742b022afd084c041a0206a442d1a2e84a1022881a3011f686d1029884e340a90062642f911118487217250d0c0d3606cf01b84123e935509d821a510d2c9383434501a301aee0db702b022afd0c4c8bc602f905d6820022439237c88c7422701284081a841a020c01581242c23ea0b928caf4305030580c4886d8436d236dd1a1c068a034601a181a6c0d77034b01581157e85492287111d089081891255c435a239c9376271105c942b022afd0a9005520bad05c9430082ff82eb42c183c94113848fc34990d2c8d0e034601b841b6e4d6a080285ca44b7025bc26ac492435d42c183ed41144463436790da086d1468701a280d180d26034e0345c86b446442e3434381a4c231e254834da0cb086e846eba1ba40dd80e9703a492d38587859c82de05c685830f26830105d6868701a200dc206d909aa8c4e8376074987478cce85c7a16d48c8c32bd19fe43b21a1c373a0dd20e5715ed04c909d10551081b0e16073d0303c4d7c38f90e428722437481bb81bbe06fe037b01ce480ec1c8429f42de8667446ac5c7c1961195c8656466f033d8667436fc65342db85c741219235240b62602209e080286e8037f0209d0888125a133c0aae10af0dff07070465824b4100508cc8de7437a21bd90dd20dd6037701ba00dfc07050747838180e4207380413a4018262c04964292023bc92dc196111be130f424f016d40a7c8525199d0658449f22e390a3846460b6a333a1b1c868a0d8312a4189d090e4256812b048fc2df85c7c37d90dd238be0dd08dd7437481bb01bce402e212212120cb0929e496e82d9c667416940b7808f60848848582e4a32bd0c140c16188f06320b1b06ec0386039dc972c269d0d141a96189c86da4345036fc901447602f042ddc2cc4343835d446646274136123b00c0e0bc106ee0e7104014747a1d250dd206ec06f38375c08cc8446104f05be171f0ce6199d1229194f06d8188f091f42908a67820024484206c1725195e85604955a1ae91aee86bc4305034380d140d16037081b680dc0106509128ca7827b050683742375d0dd206ec039b01d24845c492465fc32bd197e8644437121a2036ec1a306dbc47646dbc16000c22056048cc0c4e834406c08657a186821d69131197f0d0e0db105c942f202f18194e91c3189d040148aca1bb01bae08274223011991bce86f6437481bb81d1e073822af06ea46eb06f983760731822b082782a4840d83190bce88e785e08233224f90de88dd61c0d0496429f245a437f41ba46f3c11991bce86f44374837580dfc0e56024b216d02b8c19a019ac2c5a13cc044802332379d0de886e906eb01bf81c0c1259092d0c4748e18ca78200a49790dd20de7023321195088c08af022b01259104e8dff43760dd7837f01c14092c8b7e0457895682da093e827c878a8657a1a190d128d0e034501b78249c8dc624510d0e0d0d05c9436c01b78188e85f1194d0d0e0dc30caf436c21b691a1c068a0370836fc197e8c77194d0674197f0cbf434606e4851f013d427d414880c3405c9427221aa50d548d0e034401b600dbc0d9f0623a329d0bc4175a186c0afe0c4d06320bad0630197f0ca64653a31dc0cd032fe0800885e0219040d862f8cbf82e5244910c3847021a1c068a06cf01b840db4444a0b948bd72403069a468b06bc83f301db00ffc0f3e07d783fe80f0a11d40f6905c945a3015810d7486bc4687034581b3c06e002eb218c8653c17b4673417290a7c91fa430e82be917f4275e080285ca432c2178123dc0cce48e9a28dc0a9804da0413a10a8274410050c3c0afa433f22158166e2abe09aa84e844db84da860311d483f301db00ffc0f3e07d783fe80f0a11ce0f6904c00a3b0bfb04bf84d88346069682e5213610bf213560d1436fe0b04473a0cb08b670338857186cf05d6881d84d5885f0433421ac8d26434b234380d180d9e0370836dc889434386cf4464c6dfc31ec2eb418c0653c2fdc33f415202eb412b810ce0582118d11b61b7d0d0e0dbd06de46870d5f836ca1a203634172917ee05fa0af5061419cd0a9702aa8561835289a6839c05c88376037fc24b4172116ce46460dd81bf20b948bef05f7067e832c21bf90e0286e906ef838f80e6c0e96029f21721171e8b6722d50abf436d21a286bbc2df84ab417590c22313a0d141b6a2080125a0b7c333a0fda84480f55065846ff81c801cde074908aca1259171e84aa05bf814f90ce4333a111c088f0f4b07200a7d116e0a7d065846f3a1bd90dd206ee037f03a3c0e700496466722dfc5c7c2afd134c8d7a434606a6826c84e485270cce88ab21bb08acc14f919f6333a0dd238fa0dd81c820dd839be16fe333a0e6c8738439ca1ba40ddc0ddf037f01bd80e4404964232212a029f439bc0e9210060b9105ca473b81d140bc0865545f78cae83748e268200a172912dc075503b803c7c0f2c09e7021c040b509aa86ec0e190400448721035123e8426025608c68200224390874087608c30caf4832843b06274221848fc1781136c09be42f604dc836821a286e3429ec200c85c54747a1ba439b410050e6c90554374810d410dc43e20b7c061c15f50ccf199d05c94657a1a19223243360b928caf469b242f91a1c060a060b101782e522f3c17ac32ba0a44271a20ca43de0b9285d642aa241706cfc11e0149e255a08009005121d04ba106f0400421710438845065685670ac78200210240ed243de080287364737a1ba40dd806e80815a21b8413c1ba40dd0209e0b928caf4878a305821d69067197f05c94657a18910c4c860a03400cbf82e4a32bd182c42ba0b928caf462781da81e0c079c03ea83fdc217c10cd086b234990d2c8d0e0346036780dc20db721670400448724308081a889e021702319212a04ad123f05c94657a1a190d128d17468701a280d1806d806e301b44859c243908621093084a891f82e4a32bd1a6c869c434f234380d14068c036c01b400dc81065065fa1a0020ce0626430c05d6848723e9848fc24391ffe07d0123f09b6137d0b7e092d05bc171f0b8f42e422df80b68125a12be04b1092d06fe46ffa1ba40dd80744073b8422865741bf824b4243920ec32be09580450118d04ad022088c786fb21bf10dd206ec0747839bc200c2e3e0b948606030205e08200224390b928caf483a81035113c042e0463212b0095a0a660627218990c12061802eb2197848fc1001121c85c9421d021d80ecc076902312175914cc06180c4d090e4657a123865fc1a000c20313a19fe061a0c4d040042b021575085c040d42aa2343d0d101ae6090a8486423d011c4413c16c4160c17220b9487364737a1ba40dd806e8039d01bf00e1805e0424321810207626be0ac088c7454708878218815282b0410c4206c11b0483413644e341ba437f41759081a86d143460d178200a1729099a05f90413a107826c424dc2e441ba40dd806e8037e0209d08f412160c22175a0e92100620410401437e01c30204a8486420f04d58200a375c0df80827423c8485837a837fc1cde04664232a2e3d0b9084a9024e8496836c0624828c01424533c38590e1a86e9037701bf81bf4049644778485827704e286ff81195115e125a092c8454104f10040cb11002081b0d0603420cce8344a1a280d38247e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17845 21940 == neg 8 ||| pos 22 ||| neg 32 ||| neg 36 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 76 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 22 ||| neg 32 ||| neg 36 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 76 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17845 21940 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 15] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 54, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 22 ||| neg 32 ||| neg 36 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 76 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 103)) (b8 : f 8 = true) (b22 : f 22 = false) (b32 : f 32 = true) (b36 : f 36 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b76 : f 76 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b90 : f 90 = false) (b96 : f 96 = true) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 44, 65, 73, 85, 90, 113, 153, 155, 169, 180, 193, 207] := by
    by_contra hno
    have : (neg 8 ||| pos 22 ||| neg 32 ||| neg 36 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 76 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b36 b42 b45 b56 b76 b77 b84 b90 b96 b103
