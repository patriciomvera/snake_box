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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))) (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))))) (.fork (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203)))) (.fork (.fork (leaf 78582687194285503361908741) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547)))) (.fork (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 83022322917507) (leaf 83022725570691)))) (.fork (.fork (leaf 91818818592899) (.fork (leaf 91819355463811) (leaf 109411541508227))) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))))) (.fork (.fork (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 79790579942186610048679940)))) (.fork (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 92919001325703))) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581))))) (.fork (.fork (.fork (leaf 92918464454789) (.fork (leaf 92919001325701) (leaf 110511187370117))) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110512261177481)))) (.fork (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 80999653353768227677749252)))) (.fork (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525))) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493))))) (.fork (.fork (.fork (leaf 95118293049477) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 1171471) (leaf 25840603750407)))) (.fork (.fork (leaf 81604190059559036492267526) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886))) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687)))))) (.fork (.fork (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 96217938911367) (leaf 113811198697607)))) (.fork (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 79724190736521))) (.fork (leaf 97316511015049) (.fork (leaf 97316510998665) (leaf 114910844559497))))) (.fork (.fork (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599719085723467916))) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 46732801122309))))) (.fork (.fork (.fork (leaf 83417800140907063963435012) (leaf 86321931657349)) (.fork (leaf 117108525703317) (.fork (leaf 117108257235077) (leaf 122109330011298504329281668)))) (.fork (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))))) (.fork (.fork (.fork (.fork (leaf 47832447000599) (leaf 47830836371463)) (.fork (leaf 47832447049751) (.fork (leaf 47832446984199) (leaf 84022336846697872777953286)))) (.fork (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407))) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))))) (.fork (.fork (.fork (leaf 118209782161559) (.fork (leaf 118209782210711) (leaf 122713866717090412655427718))) (.fork (leaf 1253401) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119307280507029))) (.fork (leaf 119307280507017) (.fork (leaf 119309428007063) (leaf 119307280490633))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119309428007061) (leaf 123317222723171364021371016)) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)))) (.fork (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 2080612379))) (.fork (leaf 1946378259) (.fork (leaf 3959660571) (leaf 2080595987))))) (.fork (.fork (.fork (leaf 3959676955) (leaf 1812094987)) (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (.fork (leaf 10537361547) (leaf 12550660251))) (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123)))))) (.fork (.fork (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 51129505521691)))) (.fork (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421))) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 18144022454295) (.fork (leaf 18144022454287) (leaf 52229017165851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771)))) (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303))))) (.fork (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 35736342749209) (.fork (leaf 35736342732825) (leaf 87046200935750735069642768)))) (.fork (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 123708011454623))) (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 123708011454621)))))) (.fork (.fork (.fork (.fork (leaf 106113677861009) (leaf 123708011454617)) (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29139809902597))) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 55528894275589)))) (.fork (.fork (leaf 88253503491431971867082756) (.fork (leaf 88255274378863047984037892) (leaf 95119098552453))) (.fork (leaf 125905692598437) (.fork (leaf 125905424130181) (leaf 125905692565637)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 126945623585576176900653188) (leaf 1368103)) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628540203047)))) (.fork (.fork (leaf 56628003266567) (.fork (leaf 56628540137479) (leaf 88858040197222780681601030))) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 100617059377319))))) (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))) (.fork (.fork (leaf 127005338427527) (.fork (leaf 127005875298439) (leaf 127550160291368085226799238))) (.fork (leaf 1384489) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))))) (.fork (.fork (.fork (.fork (leaf 128104447402149) (leaf 128152926073696271925018760)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)))) (.fork (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 103915460059301))))) (.fork (.fork (.fork (leaf 95119232770189) (.fork (leaf 130303739125925) (leaf 103915460059277))) (.fork (leaf 103915460010125) (.fork (leaf 130303739076749) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 91276186993368266130636814))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904807)))) (.fork (.fork (leaf 96218744414351) (.fork (leaf 131403384971431) (leaf 105015105904783))) (.fork (leaf 131404458746027) (.fork (leaf 105015105872015) (leaf 131404458746023))))) (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 129968307114531869905174670) (.fork (leaf 1450033) (leaf 62126769446959))) (.fork (leaf 62126769446953) (.fork (leaf 106114751783085) (leaf 106114751783081)))))) (.fork (.fork (.fork (.fork (leaf 106114751783057) (leaf 106114751766697)) (.fork (leaf 106114751766673) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 93089501971846011145191444))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))))) (.fork (.fork (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 1499191))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126))) (.fork (leaf 105015642742935) (.fork (leaf 135802505322647) (leaf 135801968320663)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 35737953558553) (leaf 66524816023607))) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524816023593))))) (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719513)) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))) (.fork (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))))) (.fork (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))))) (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999))) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905))))) (.fork (.fork (.fork (leaf 8657575997) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601)))) (.fork (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))))) (.fork (.fork (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201)))) (.fork (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433))) (.fork (leaf 17248559289) (.fork (leaf 17248559281) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55531042086981)))) (.fork (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 117111747289221))) (.fork (leaf 136616439954784637960077444) (.fork (leaf 136617030250594996665729156) (leaf 136617030286623793684693124))))) (.fork (.fork (.fork (leaf 136617030286625992707948676) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))) (.fork (leaf 98531217821735768159698950) (.fork (leaf 127007486189767) (leaf 127007083520135)))))) (.fork (.fork (.fork (.fork (leaf 118211393151111) (leaf 127007486173319)) (.fork (leaf 137221566992414602499211398) (.fork (leaf 1646665) (leaf 44535120453701)))) (.fork (.fork (leaf 40136939708425) (.fork (leaf 44535120453641) (leaf 44535120437257))) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754527523827993837576))))) (.fork (.fork (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 137825513366366805143617672))) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437))) (.fork (leaf 59928551710789) (.fork (leaf 51132727140421) (leaf 59929625501773))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59929625468997) (leaf 59928551661581)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 100344827939109294114947084) (.fork (leaf 112713566560397) (leaf 114912724033677))) (.fork (leaf 130306155323533) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788))))) (.fork (.fork (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)) (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 61028197556295)))) (.fork (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 114912858267791)))))) (.fork (.fork (.fork (.fork (leaf 131406606508239) (leaf 122609573945487)) (.fork (leaf 131405532717255) (.fork (leaf 131406606491851) (leaf 122609439694991)))) (.fork (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158))))) (.fork (.fork (.fork (leaf 1712209) (.fork (leaf 62127843434569) (leaf 62127843418185))) (.fork (leaf 123709085573325) (.fork (leaf 114912858316945) (leaf 123709085573321)))) (.fork (.fork (leaf 123709085573265) (.fork (leaf 123709085556937) (leaf 123709085556881))) (.fork (leaf 123709085524113) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140848787191138354948751506) (leaf 1744981)) (.fork (leaf 64327672045651) (.fork (leaf 64327135158341) (leaf 46734814781461)))) (.fork (.fork (leaf 64327135158293) (.fork (leaf 64327672045589) (leaf 102762974726248130400632900))) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))))) (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 119311307415701)) (.fork (leaf 134704738771093) (.fork (leaf 121510330671253) (leaf 134705007206549)))) (.fork (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))) (.fork (leaf 141453323896928613806145684) (.fork (leaf 1761367) (leaf 65426781003847)))))) (.fork (.fork (.fork (.fork (leaf 65426780905495) (leaf 103367511432038939215151174)) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)))) (.fork (.fork (leaf 103367511432038939215052822) (.fork (leaf 122610110881943) (leaf 135804250415303))) (.fork (leaf 119311441649815) (.fork (leaf 122609976533143) (leaf 135804653068439))))) (.fork (.fork (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)))) (.fork (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 48934106603593))) (.fork (leaf 66526426882133) (.fork (leaf 66526426882121) (leaf 66526426865737))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48933972287513) (leaf 66526426767385)) (.fork (leaf 119311441764505) (.fork (leaf 136904298930391) (leaf 123709622509721)))) (.fork (.fork (leaf 136903762043033) (.fork (leaf 136904298930389) (leaf 123709622493337))) (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033))))) (.fork (.fork (.fork (leaf 136904298930329) (leaf 142662397308512430458568904)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))) (.fork (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725718556749))) (.fork (leaf 51132995575837) (.fork (leaf 68725718556701) (leaf 68725718491165)))))) (.fork (.fork (.fork (.fork (leaf 105181121531399715726917660) (leaf 123709890928845)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701)))) (.fork (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053652125))) (.fork (leaf 143871470702081848601378972) (.fork (leaf 143871470688569400049107100) (leaf 1826911))))) (.fork (.fork (.fork (leaf 69825364418639) (.fork (leaf 52232641437727) (leaf 69825364418591))) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186958) (leaf 105784551419033653416149022)))) (.fork (.fork (leaf 105785658228184424664186910) (.fork (leaf 105785658228184424664121374) (leaf 123710025162959))) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025097375) (leaf 140202833862815)) (.fork (leaf 122609976598687) (.fork (leaf 140202699579551) (leaf 140202699514015)))) (.fork (.fork (leaf 144476007398866557538582686) (.fork (leaf 123710025212121) (leaf 141302345490653))) (.fork (leaf 141302345490649) (.fork (leaf 141302345490641) (leaf 123709890961617))))) (.fork (.fork (.fork (leaf 141302345474265) (leaf 141302345441489)) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)))) (.fork (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98))) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 6778806339)))))) (.fork (.fork (.fork (.fork (leaf 6913024035) (leaf 7181459523)) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603))))) (.fork (.fork (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363))) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819)))) (.fork (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))) (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205)))) (.fork (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))))) (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (.fork (leaf 1892455) (leaf 57731273482279))) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))))) (.fork (.fork (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)))) (.fork (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567))))) (.fork (.fork (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913)))) (.fork (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 66528037642313))) (.fork (leaf 62129453998121) (.fork (leaf 136904835915977) (leaf 136904835915945))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108608430249) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 147498100659037338362216648)))) (.fork (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989)))) (.fork (.fork (leaf 68727060930637) (.fork (leaf 110016824868412175078228012) (leaf 139104127590605))) (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965)))))) (.fork (.fork (.fork (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732)) (.fork (leaf 148706731317236538923385004) (.fork (leaf 1957999) (leaf 69826572574823)))) (.fork (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 110621361574202983892762670))))) (.fork (.fork (.fork (leaf 140203773452495) (leaf 131407143362735)) (.fork (leaf 140203773255855) (.fork (leaf 149311710749391465442230446) (leaf 1974385)))) (.fork (.fork (leaf 70926084202605) (.fork (leaf 62129856946257) (leaf 62129856946225))) (.fork (leaf 62129856716849) (.fork (leaf 70926084186217) (leaf 62129722499121))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))))) (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329169461)))))) (.fork (.fork (.fork (.fork (leaf 64328208916533) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 136905641205973) (leaf 151125025727869210456785076)))) (.fork (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543))) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))))) (.fork (.fork (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023))) (.fork (leaf 69826975162455) (.fork (leaf 69826975162423) (leaf 69826975031351)))) (.fork (.fork (leaf 65427854778423) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014))) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323383)))) (.fork (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729562424653919393988790) (leaf 151729341059218685667492022))) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393785))))) (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 141303956185305) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))))) (.fork (.fork (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8523833403) (.fork (leaf 8255332411) (leaf 8255266875)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))) (.fork (leaf 16980599003) (.fork (leaf 17114816755) (leaf 16846315739))))) (.fork (.fork (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))) (.fork (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797))) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224768237)) (.fork (leaf 141304224768221) (.fork (leaf 139105067245805) (leaf 139105067245789)))) (.fork (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221))) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))))) (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423)))) (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985951) (leaf 140204578889951))) (.fork (leaf 140204578889919) (.fork (leaf 140204578824383) (leaf 140204578693311)))))) (.fork (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 2105473)) (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 70926621089857)))) (.fork (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809))) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 154751987681179281534091488))))) (.fork (.fork (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4227337))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260105) (leaf 4276489)) (.fork (leaf 4309257) (.fork (leaf 4227341) (leaf 4243725)))) (.fork (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879))) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4227353))))) (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043))) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127)))))) (.fork (.fork (.fork (.fork (leaf 4292895) (leaf 4227361)) (.fork (leaf 4292897) (.fork (leaf 4325665) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4276519) (.fork (leaf 4227369) (leaf 4276521))))) (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291)))) (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4276533) (.fork (leaf 4325685) (leaf 4358453)))) (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535))) (.fork (leaf 4358455) (.fork (leaf 4243773) (leaf 4227393))))) (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4292939)))))) (.fork (.fork (.fork (.fork (leaf 4309323) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4227413))) (.fork (leaf 4243797) (.fork (leaf 4342101) (leaf 4211031))))) (.fork (.fork (.fork (leaf 4260183) (.fork (leaf 4342103) (leaf 4227421))) (.fork (leaf 4243805) (.fork (leaf 4292957) (leaf 4211039)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227429)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243813) (leaf 4309349)) (.fork (leaf 4211047) (.fork (leaf 4260199) (leaf 4276583)))) (.fork (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055))) (.fork (leaf 4260207) (.fork (leaf 4227441) (leaf 4260209))))) (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))))) (.fork (.fork (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4292991))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4407687))) (.fork (leaf 4473223) (.fork (leaf 4407695) (leaf 4424081))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4440469)))) (.fork (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855))) (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857))))) (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629)))))) (.fork (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4489631) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4473255) (.fork (leaf 4424105) (leaf 4473257))))) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4407723) (leaf 4489643))) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522419) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424125)))) (.fork (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4456895))) (.fork (leaf 4489663) (.fork (leaf 4522431) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133)))) (.fork (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4407751))) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137)))))) (.fork (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (.fork (leaf 4407759) (leaf 4456911))) (.fork (leaf 4489679) (.fork (leaf 4407763) (leaf 4522451))))) (.fork (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303)))) (.fork (.fork (leaf 4424153) (.fork (leaf 4473305) (leaf 4424157))) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4522461))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407775) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4424169))))) (.fork (.fork (.fork (leaf 4473321) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799))) (.fork (leaf 4456951) (.fork (leaf 4473335) (leaf 4424185)))))) (.fork (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803)))) (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))))) (.fork (.fork (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 4489727) (.fork (leaf 4522497) (leaf 9663807499)))) (.fork (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 1138707))) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335435) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627))) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))))) (.fork (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14362001419))) (.fork (leaf 14362435670) (.fork (leaf 1794059) (leaf 1794187)))))) (.fork (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667))) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))))) (.fork (.fork (.fork (leaf 16644137080) (.fork (leaf 9663832080) (leaf 9866182672))) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 94567664025616)))) (.fork (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416))) (.fork (leaf 9664159760) (.fork (leaf 12550537232) (leaf 9664225296))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13087408144) (leaf 112159850332176)) (.fork (leaf 117657408552976) (.fork (leaf 14698020880) (leaf 123154966773776)))) (.fork (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 9664618512))) (.fork (leaf 16308633616) (.fork (leaf 136349106503696) (leaf 286739))))) (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11543928876)))) (.fork (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523))) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 483347)))))) (.fork (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13690830867))) (.fork (leaf 13691412556) (.fork (leaf 14362001427) (leaf 14362501206))))) (.fork (.fork (.fork (leaf 1794067) (.fork (leaf 1794195) (leaf 15033171987))) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139)))) (.fork (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099))) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16643981331) (leaf 16644202616)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203)))) (.fork (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))))) (.fork (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))) (.fork (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14362001443))) (.fork (leaf 14362632278) (.fork (leaf 1794083) (leaf 1794211)))))) (.fork (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403)))) (.fork (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))))) (.fork (.fork (.fork (leaf 16644333688) (leaf 95669054717996)) (.fork (leaf 98967589650476) (.fork (leaf 11543207980) (leaf 12550766636)))) (.fork (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 112161729380396))) (.fork (leaf 14698250284) (.fork (leaf 123156845821996) (leaf 11543601196))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15771992108) (leaf 11543666732)) (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 98967723868206)))) (.fork (.fork (leaf 100067235512366) (.fork (leaf 11677425710) (leaf 12550783022))) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 112161863598126))))) (.fork (.fork (.fork (leaf 117659421818926) (leaf 14698266670)) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494)))) (.fork (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646))) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180)))))) (.fork (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 112162266251316) (.fork (leaf 117659824472116) (leaf 14698315828)))) (.fork (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652))) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836))))) (.fork (.fork (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166))) (.fork (leaf 13087719478) (.fork (leaf 112162400469046) (leaf 117659958689846)))) (.fork (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846))) (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136351656640566) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 14362001467))) (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 15033172027))))) (.fork (.fork (.fork (leaf 15033917536) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))) (.fork (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))))) (.fork (.fork (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 1794115)))) (.fork (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))))) (.fork (.fork (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379)))) (.fork (.fork (leaf 16644595832) (.fork (leaf 117661435084876) (leaf 14698512460))) (.fork (leaf 123158993305676) (.fork (leaf 13691084876) (leaf 15772254284))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13691150412) (leaf 16309125196)) (.fork (leaf 136353133035596) (.fork (leaf 14698594390) (leaf 123159664394326)))) (.fork (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 14362239062))) (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 15034179680))))) (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16644792440)))) (.fork (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 15033327712))) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))))) (.fork (.fork (.fork (.fork (leaf 1925235) (leaf 16643981419)) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048)))) (.fork (.fork (leaf 38656098346) (.fork (leaf 38790381618) (leaf 38924746820))) (.fork (leaf 39193231434) (.fork (leaf 39327498320) (leaf 39998783592))))) (.fork (.fork (.fork (leaf 5538369) (.fork (leaf 46176444995) (leaf 46981849669))) (.fork (leaf 5817021) (.fork (leaf 48458424905) (leaf 49263829579)))) (.fork (.fork (leaf 6095583) (.fork (leaf 6177513) (leaf 6259443))) (.fork (leaf 6341373) (.fork (leaf 6349397) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x169316e4c213411660b9504a985aac15e61f9a90e4c54242f261e8b05558746c3d121f4305d8822cc172a16930faa8adc43b3538c98f8d82bcc2e5615449064c20042a121d9d04ae827ac3bd617eb0a7987bcc3be61f0b0ac5857cc6212200904f8857c47c931e31178487a226c931fdb041d85d6c11b614fb0f7d8f38278931ce304a64b1263c8a09e89a24c86242b2225109c24c76747de217929824c7674147209cb0ae5853cc15e6171b0f4d857ac18463d898f498b626107a095c9ac4c79d43e6925898f8887f6c2da129898b8882922631317631384486262e8614f50b114ba263b3a17930f458562c3b1614f30f79877cc2e361e9b0ef58296c63e128898a6a87d5429ea0b949f84c768c12b92f098ad8854c41301270984d18254a761317930f858322c2d1614f30f79877cc2f36089b05cd8b022621315090b5482aa43d112e098bc987a2c3b1614f30ef985c6c3d360a5b1604c308c681316930f4982d8c501309d304a94c0263c6215f09004c200410c20a6104c04dfc63b3a1793047985bcc2be614f30f79877cc2e361e9b042d85fac63e31e9304ae8fbc6107a1ea31b78c308c168609529d78cea842da52af18f518254a65e30b9d17d08230c5d612cf18a7987bcc13d6179b044d8c68261e30b9d062a85e843efa17749bb8c2e74197a2e709db8c2a2c56e309f30ed54cdc63b3a1fcd0a6a87aac3b5614f304f9827ac3b36095d1f38c768c3d252e718b5e85cca6ce309410ad0822e274e30c01056185dd410e61da104668295268e30c59045c87d6416b128718a79823cc130120718bc187fa42bb12fb185ce855643afa0c589dd8c76e413ae0c99062c48ec63b7209d69ed8c7bcc2b352db18fc9879b43a660ab49cd8c2574536314f304f54c6c650a2159a90d8c238c12b93eb184d187a4a5d6308fd04394dac6182a095c9358c8ac413353ab18a7987a6a55631e9b1958c53cc125522b1857982daa79630b9d047e82df412e924b18fc987b0c68c128b18fc185cca616315150bca873527e630a3b184885b6c3cda3b318f138567256630c011618825b44bc2159d0e6d8289c3c4e14db045d8236c2db617bb051d857241962094104b08534478631ea10f044b0c6180237d104b087d84128214db10688ff4639b609bb05244df4663a22ec104ce87824184e1e270bad85b6c2d760a3b0524854a429a131d18fc98b344149216bb0edd85d6c13b60c2705b388b462b3a1e6d11c84b3463e520b290a6887824187630d18e6d822ea41a31f9305ad8536c2eb61cdb06138559c702225e091a8c2e7412fa1e7d04394d5463f2616bb0edd85d6c13b61f07061382d9c3eca159d04ce879b458213251846a8894611361ef30ad54b146103a0ca89a28c25743d061e229c28c314415a128518f798226a60a33241052448146149216bb0edd85d6c13b60c2705b38267447231fed0b694f64618be1f110ae74d646147e1f110b174e6463f2609bb06438589c2ace25e105248267411520c1d0fb288a46166616d29e48c20bc3e221fde9a48c2c442e221dce9c48c321c3ec92891948887d9261231f930fed828ec2eb616db0b5d8799c3c4e0a490b698307413392d1185d5877cc199525118eac828e272231cdb061d4a446104a16d29888cc78439b625e09f08c3004173a1ee50af28317c12da159d1b3087cd2782308db04a34b0463f6616d29a08c5d6c3e0d24118e6d8589a7023099d0f368c046183a16d29008c309c3c4e09270bad85b6c13b616bb051d85a1c14921cd10b9487d924bc316270ab38a7864402159c98f0c2e74164e0c670bee8db862b26097d05c94eb862eb615fa9570c30ec13762e010e684f3862eb21ed89670c3004173a0b69040b82adc151e1f8f0b3c85b8473020c591db0c736c3ef52b618ab082384128123618400854243ba2098104bc85c8419420cc510b0c75646a013e618ff2878d25cc33f4104a94d986714209469330c5f742eb22a618eec82af43db122618ef58f1863de6085a9630c5d6c184d34618b198310a48c30c0106138ed042eb61d610a708a2825f431fed046185dd24f431d9d0bc9823cc524214f30a818740c610135a185ce874f4117a0b9294d0c2714107131a19fa08c28243431d9d04ae82e546e8215ea9350c2dc475430c2506544aa86100234010a8448a863de616f29e50cf3043b252ca184ea858d269430bd50f6a4928611b61efa9c50c236c144d28a185ad8250261431d9d0bc98ec843a06352118608254a76431d9d0bc98288c2c4615031690c59cc12a535218ece85e4c3a0628209490c76742f2608f30b79857cc29e61ef30ef985c6c10b617eb1fa08254c2ce630c10b118a0862a86095c9810c54243ffe1f1f0f444bf06103a0a489be0c77b4133927c184ce856745783081d04b68292247831da90fd4829225b8316bb04dd85d6c39b61fa705938f30417253ec18b5d829225d83173b045d85d6c39b61e670b1388b064402099c9e60c2e7414061ffd0bee493062a12179305448254a618316730b418788a7e830a7305a18588a6e830af30b5549d062d6209409da0c2e74184e16270bad8736c16b61527045d87dec2fba09090ffe8910412b12e418618830226c830b0d04608784274830c3b144085b426483175b0b5d4890612ba3c4184c085fac3be615f29220c3004173a1e990ebe825042f82155897c0c7a0c146937818564856724f03080304ac4ee062eb61cdb05ad822ec7b0309410fb8878226b0309f513404960639b639818ab3888044d01318186008536c117609410bb8878224d030c3b04dd8589c650316d10568826742b3a1f290f64829227103175b05ad4a2062e2231009840c5c6c144520818f9e831627e031e450482876926e03177b047d85d6c2db616bb065d829243ae21e089a80c76e43fb1250184e282d0c2c712901854c8250262030c3b1080c26ec7c030ad11700c314414913601852482e4412813a0186628789412f21d789100c90043f253c018468824e43db134019400826024803157305b985b4a500316f30f798562c3d11) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b94982ac5dc43f220a99056885814634a1fda9dcac7ebc572b38950bb887e4453293d958acc831542f41359584dd829ec58a20a4894cac59e415320ad10fed85d6c3bb617fb06038769c2f42157904028581418aa17c504894e25618020b9d0eb7859e44fca221504a082d6c29b621a50bad8736c11920b110b6485cec2cf6177b0f838559c181222010fb282fe418b209590f9e82062442b151105674f05618021fdb061d85d6c39b60b5b0b5d822ec128209110ae08ed924fcb0c010b6887f6c10760a3b0bad8236c2db60b5b0b5d821ec3cce17bb05438789c128222011e7282924178a1d711e2c4f3963f260cb110728272471cb156d0fb285f142da520e58fc9857243d3a174511c849d962ada16d29db2c30243ae20a4899b2c2944165d2365907c8788a7acb153d0ff58206c29e60af30bcd87c6c6de121658f418d2427ccb096d12f04b996173a1e6f143287b7412ae15f70fef82fbc2a7e3ba50b3c85b8474f1286586378545c664a1ff7061f8ea94167d27a585428b382774b0b9d0f6e827743fbe0bef0a9f823c42cf216e116524a6962e7631a58bad8301a434b0b5b0a6d85d6c39b61fdb10804ea963fde08f10b3c85b8474f22ca598dc88762694b0c0105ce82da4156e170f05c787e3c2cf216e10542878b46e020c589992c31bc176e167913128c4943c5a166e9c92c2f143ae22a589892c5b84424b1f93193c895146c4b1e6d0b69498962bbe16ef0b7082a14444b1e2d1e12c77b411e23425976087822484b3bc504004e09610021d9d0bc98272c13d6095d1a9082c0c778b3939051c4af163b3a17930a818740c18452dc58ed187c326b8b16e90fcc497163c46089b0f798566c7ce121c597d885f727d8b1fff0b4987a6c29e6096b0fb587bac2fea15ed04a64b316164e17dc9a62cc9443c4524c58aac8bec42c0617dc9862c28ec3d3a3f458b6d8789a5e8b096d1f984dd163fb61e47061385b4415a21e9d0e888d0143cea173492a2c30043cce15670bad8736c3fb614db0b68899163a2209409d22c20043e421d211a80489162f2638f90a7987a6c3d2609d3197c4a116133a17ed0524481163fda099c9fc2c5d6c3ccd2f858bc987a4c3d36099b0a7982bcc2f361e5b04198254a6b0b17330b69496162a12179b052d853cc3be61f2b0ec58a2126d0b27090f4949a1610021d9d0bc98260411e637f10a798540c3a0638858b8d8308a510b1e890f6287692410b1f0b18044fc16100227a104c04dc1613ea1ee69382c55e414093b0585ad8536c2eb61cdb06138559c4581350593f48254a4a0b179304a982f8c3f362105857985a6a7c0b1e9b0acd853cc3de6179b044d8e122640b1e930a9e8266c15e6081a9a02c30042e22153519fc8736c29b609410fc8855843aea3bf985688c7642a8d33f984dd82d1c14920c510eba4d7e6103a1e9c92fcc54245d121e8894fcc73d43d0621f98a6a889443c452ef98579829aa6df3085504e649be63fb208390ba18564265f33cf915cc8c12279f3179305a18d48449f3226104a94e3e6139609eb1a90828e241f314f30b8d4fde63d360b9b0a79877cc3d16168b1abc4cde629e61e8b18844f5e65c123b091abccc4242be125798ece858f4187a31798f49885e663621e229f3cc5a4c2cfa1e9b0a798286a74f30bc51c5c4a9e63b4620b8993cc30044bc21cdb0a6d825043a2216d10fed828ec2eb616db0f338789c53c127b98fad8236c3a752bb99cdc82bcc13363e709edcc736c74812db9856885b4418a229889cdcc206c4e7129b98e6d87b1a63730c010b888744456b20bc5052485aec1376175b0e6d87f6c29b60ad1125cc7e44128138b984c4853c456b130b9850a8260241731e9304cd82bcc16d61d0c939cc768c2a793b398400876743b2a08a104ae827c413d614f30f854e4e616420838949cc7674121609cb04f5825746a420a39041c8246418fa15910b498c6c4431134398ece825746a420a7d041c4c0e63ab21e9b0a7982b2a5fb316d10ae4820ec77b308db0bdd4af6614921f651a0885aea7bb30acb0eac4b7662b4609529aecc29242d2216bb05688c7662eb61fda90ecc5b443fb6083b0bad8236c2d7609470524825b415693cd99e08820ea59b30a790f8885b443fb6083b0bad8236c2d7617bb1a2c829224eb30c2318d887a4a56b30c01152c85d6c3fb616d105688744418a21f9105248250413761cdb0a6d4d96615e609aa932cc53cc12361582952cc5aec10f60a491e2cc207418a20ca89a2cc25b42b912459860e87a7270b315090f62858943d12154904194be662a120c39041c828a42b212b998ece85e4c2d261e93063e82d8c187209cb0ae5853cc15e62a190fcd8a0226d331793047985bcc29e61ef30f4d8a86410b634089a4cc76742f2615230efb87a4c40121e9b0a79823ca6e331d9d1c8c82ef42d261e9b05cd853cc3be61e8b0b458c46272332e091d848c466621209f0908cc254c16c609b2970cc20a43b4936198f1889866130215b10f444a8663b3a171b0f4d8308c58330bbd0b494d0663b3a17931df48308c177a1e430b498254c3d3627e98a7985e6a77d317930b8d8226c29e61ef30bcd8566c12a60b630b494a7a614621e8898f4c20043b3a17930f51820f42c7a1e3d05d18cda44012266917348260411421f550f55856ac3b5614f30f79827cc2f36089b0ecd8c5a266d31793047985bcc29e61ef30b8d87a6c10b631698611885a62d2608b304a94b9a610020a0110d4499a62f2627a90a7987a2c2f36310904a9827c41916168b0f79877cc11360b9b0611822cc2d2527a98bc987c2c2e361e9b04f88308c2d26310904598762c12a61df3052d486a62f262a2911948e2a429e61eab0b8d87a6c29aa1f55061185a4c29ea2dc89c54c54243d160aab188487a2410520bb10ed2822ac3de615ab144448ca62f2616a90518857c43e160c8b0a7987bcc2f3608ab044d8254c3b4a1eb306114a8a62a121f251814825243a9215f104e08222c15e60bf29814c5e4c71920c230f11853d4439214f30f5587a6c3eaa) (ReplayFast.packedGroup 6 0x2d039316854441076390392508776252070c01056887f6c2eb60b5b043d825042ae20ca89501cf67443fa31fd1bfe8299473221cdb045d82dec3ef61e090eb88d8b25ffb156318f04dff6150a3bfc93fec5f34146d3bfd9cc88736c11761e090594874a4133a1f6504938276c2d0d31fd84b28987243fb0b9d0ae6822b43a5a1e2d11be8259416ca22010f338559c3ace175b0e6d85b6c2ef616fb059382bec2eb21de917d8855647c3a09d891bece2f450fa1e0505928a9f42e0a1d0505d782f14487a1f651316899f6150e16db051d4a9f63ede17370482898b4103e0a3b05e285b6c66a9287d903e8f6f42e6d207d8a84879cc7b7a15d7121e859144bf21e890aa18b8227b7b262d0fed820ec18760a3b0bad8236c39b616db0a7d87bec11760a870bac8e6b4697a17a50bf88a962697b0c090e9487d92717b0a45053282e94168a1f93196e890f44c5a1fdb041d828ec2eb608db0b6d855ec29f615470a938799c29ce1efb05e38789c2eb216d30f99830743d3a335d0bb6877c456b1243d8400854242e6e0a370aeb879cc2e0a17a30f4987a6c133614f30579823cc3d160bcb0495830ac13021e890b9885de412f20cc50e71858642ce215f8996ec32442a220c370b9b828dc2bae1cf50bf2879cc2e0a17a31f8287a4c2b2a3b5d8ecd8adc416a9335d90ae8302411761cdb061d8589c4c5a1e9d0ad68a17242bb0b9d0a94875c4573a1e9d0ad68a1744c5a083b046d82f1c2eda2071197885f7250bb17370aeb877a43ce617050bd185764773b0a8317c24ae762c4e1cdb0fbd8d8b27b3b08010ece8539439ca16e50b808b87414ca096505d282d1410de251d0ae6822b43c5a1edf052f879cc2e0a17a3163687a4c39ea1e9b0feb8217c29e6151113f28ad643ed61cef04d88738c3c99251d9848898b43fad291d85ce85b545b5a3e1d8e9e85f725c3b2eed100e87f5a4c3b0b6511008799c3ace175b0b6d85cec2df60afb048485d647359301d859482672403b1f931316854443fb6083b051d85d6c11b616db0a7d8799c3df61e270bac888043bb2159d0a998c2425ddb0b9d0fc985734115a1e2d0f6f8297c3ce62c6d0e7a87f5c10be262d0a8883144103a2ae112a287f6c10760a3b0e6d888042eb608db0b6d82c9c29f615470a7387bec3c4e17590eec881c43d3a15330bee85b4c184a32f09636c7ffc16aa1eab0ad5853cc3de6170b0fb587bac113621891fa0857b4149a0c4d0e71879c25b5b0b9d0e6a855f42da939ad991683002535b17a304f9886b63b361e929f56cdab444012ead9b4c8dfc26d5b1e6705b385d6c13b6173b05dd876ec14920891065885724113a09089856c2d6c29b6175b0e6d85cec184e09bb04848ccb64fea159c9196c2e743f261ec30aa987ecc3d3a1ec904b687b643bb22e2d855e8210a6c5b1de918e6498b62a2216d09d16c242461a225e09916c57042f821ed89e16c7e4c196209090b9d822ec2eb61cdb0f338321c71ca25e09be6c300412820b5b0fad890342eb608db0e9687f6c2c7638cd150687ac2639b0c5917d8876627d9b0911065885b445caa1fdb061d878b42eb61cdb0a9d822ec39e20c089c66c7cec110e0c0905fc87d927e9b3bd90ae44bd3616b614db0bad8736c3fb609bb0b6882c4414912d4d8f168e9526a9b1f930a6d8ec1439b60bed04dd8559c4bc227650524499362cc20c61126a8c9361002166119064f136159609cb10b04d1362a1217930ac285e7c3ce61da49026c25b460a13f8d8b9d822ec1576175b0e6d8276c2a4e1e670b138599c61e9358d8b628254a4b1b1f8704238311c2eb61cdb0b6d8549c3cce162705338c3d2551b085b1eea4ca362ef61f7b047d85d6c39b616db0f338589c4bc20a6719fa4fc363b3a1dbd058c4dc363e86168306114ec3611e616f30af9853cc3de61df30b8d8216c2fd63dd51a284c436173a1edb11fa8276c180617fd0b9385f72541b08c90b684c83618c209809106c23cc29e61ff29606c53cc681b1e8b0f444903616b614db0bad8736c2e7609bb12f0824244feb0ac905244efd6656216f895fac567467eb2d5504ce48fd616b614db1d8285d6c39b61fa70ab38b5544bc121f59b7a87b5c2f7209d69b7ac21e414f20cce9d7ac20042f621db104c08aa8411e616a91c7a493d656ea08009c7ac53cc410928f586508260261eb0b9d0b9685674133a2d5513bac5ff4180617dc95bac23cc704a098091bac31e43dad3d758ece856543d221f55060a825746a4209190b1c4f9d613e215f105d88db524ceb1df31d3ac5fac12b92a758a98828547da922758ece8cad47baa14d5046a8788c187a2ab4983ac7d943e0e0a870bad85b6c44aa0a3b0b684aed618f20a0e99dac5654130123b58436822327b6b1d1f16dac200429aa08d5175a828542b2a3c4090dac30f47d6b17bd04ae4bad63b3a14d5046a83054556b099504ae4cad63b3a15fd0f7e82572596b0af504c74d2d62a1209eb0ef585fac29e61ef30ef987c2c2b1615f30f448c42440120bb10b784f4d618020b9d05b485da418b1393593f487aaa526b22a1042d4c4d63f260b5b0a6d85d6c39b617670ab38d612546b1ff506664c8d63bda169c911ac56c413e13c358a7982bcc2f361f1b1eea8788a506b1cdb0ab34c0d63cce16d2901ac559c2da6162710224df561396179b12808254a57ab27650ae44cf56133a156d11c84f7562f260a7316904d75629e6095a92eac5f9443f139d58bad8551c2ae931d58ad88260243ab20510fc94fb5629aa3b710af84db563f62153115504eb563d2a0980956ac292410a20ad0916ac780c12b13cd58b688f3643e6934d584d18be1249ab369913424e35614a20ad0946ac7c1c150e16870bad85b6c13b616bb051d8249c65013355854387d9246ab0bed0b694f55645a2099c96aac7e4c17261d930f198a5563b6616d298aac566c2d2521558bb687a727cab0b110ae74b956121230d11cc0499563cde3a559c2a82eba54ab3a710ecc4c956434a0940912ac300416b616bb1a2ac250412220a489c2ac32142ede))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8bb1d0d4de6e3f2609c90ba28ae6e46aa169c99cdc986c1491239b8bc98738c5e061e9b0a79824ac2f36358d0b7c4866e13623ee3052485aec2eb6173b1be54aa6e118a1dc5117182c3a79370c310a8785c144f15249b9a0d87f3464961cf5056b8263c14a20ad10fed820ec1476175b046d85b6c2d761e670bdd8789c4c360a491d9985c4412da2f8b10724986e3b9225829d0dc30043c120909160d8f06e19620940960dc5dc47c55341b8fc98fcac131231eb0ae6890345bd6173b045d85d6c39b61e6706438978444023a6a96f5c30043c12090906588a0ac128131eb992587e4c2a1e17051b258c3ac42562f6b0f0485cec1176175b0e6d8799c190e3a6b12f04c3ae64d627ab11b58bdae77960c870bd18736c771608bb172048dae18021f931206878241282173b045d832c42eb61cdb1d168799c190e3a6b84e4855b45121326b860087e4c3c5a354d04a0832c412123a2d0b9d8bb042ada175b05f68c0d24f570c0110d58903412820cb104848e8b42e7609c90bad8f0b42a761cf090d5c300477961f07064385d6c39b60b5b0a9d87dec12821cf10507892ae3e3238ab8ef48316251570c5504cc882ae3ca217a09f95c9cac62552f2b861d826ec55a9272b91008799c16ce175b04ed85cec3b760a490ee48960c2b9a29e29895cc8ac73c5212b8fb8898aa7c570b0f0fb8874144c571d8f04d885dc44dc5322b8ee4829242d76175b0b9d87c1c3f9a302a9415c7dc443c5302b8a8785c146c963bcb1be5c24241862278a9de5c5e4c3c5a1d8f0bd188d8c3d2616230f4d8266c29e60af3049585e6c1856095305bc87acc11660a450b7c87d943b8a0b0e9a65c30042b022d4b0e9687ac42f460c090f49826c42ee21e9b0587853cc158a092b057c4b52e3c12318104d887dc4161e1d8f05628bc0c55620af89b25c568c7c16338b0f494a92e3fda08729925c88043cce156705b385d6c39b609db0fed8536c3b76258b056b4be2e1862150f13c5c5e8c77171e930fbc8ce2e13360af306154f62e180215a10f5087ae24b170c01056885b442f2208511a2a4fa2e3c1e21b3047a89c2c44021e670bad87f6c39ea0ad704c782b443f2225449445c300415a216d10f50857041281370b8a79820aa4e173bf30ee487b146016260b0a79820ac15ae2e5506188543c2e0a17a30fbc4f82e2e0a15a30f2282de24c17179304e585e6c5666350104a985a443da60ad710498c24415a1300b856b8b64c29e609cb10498d7646a013bf38a8485e4c59e615cd0a7a82b5c5b2614f3048587a2c1396179b0f448accc4df22f9904a9858943c4a15c30bd68d35259e715090bc9899cc4ae61e890b248e64439b608bb0484830c47ae6095315998b5cc13953d738bcd8b5ce29e6082b1019495ce2f26098b0ec582bcc3be615cb052d8d9ce566609529339c5e4c10a6150f0a8485c142b461e4505bc820ac185614f3057987a2c12560a9b04cd87a243d260c930b248e64439b608bb0f04826c463660cc5057c4c6ce179a0be290d9c54242f2625e316098d94c6666171b0f8d853cc15e61e8b04e585e6c18561e8915998254c128a3b330a878568c16f13b338b828543a56670b4314d04ccce2a1217930f118fd0469a614f304158f94c5ba60a490b5d876ec2eb609db0b9d8309c16ce090906188df4c12a60a5b0ef98762c3d1220338a8785c142c8a1d789be9c7e4c3da609830b698263c3fda0af504ce4b74e2a1217930b2487a243b161df3052d8254c2fa609d304c18263c15ea096d1d16830c411f2150e9a69c54242f261f930f4585e6c3d1209530b2487b4c13060a4904c785aec3b760af50bad8276c184e0b670b6987fb4133a3e538ae68960a5ca71f110b684d94e3d8a0ad71ac9829242d7609bb0bad8736c3fb6173b0a6d8300413ea16d1056885a443f221fd904a08272c2b8214f304848b64e3d3632929ac9c2b5c412614f30f4d827d46526240d172a8af8c15923a93851d8fd142b3932938ae6878b43b1e2f0305878c24c3d2617a315ca4c24e2e0a2b949049c5e4c3f2609cb0bcd8d404107216910b2182d0c12a609f50f6982b443fb60a3b0bad85b6c148e15470f338789c2da61fed05ba87a7412da15d49609c88043cce156705b385d6c39b609db0fed8536c3b760a49056b8af8e180209f5056885b443f22091104a04978e3b9239e38fe68960a53c71e0905b88878e179a1d8e9f71c2dc43ae21d8f1371c2c3c5e061ce31558827e245c72f030e718efd43d3534e38ece87c3411260c1510d84c38e46c616230f118fd0472c61e9b0a79827ac2f3630a091b1c226c64c61ef30bb18c5524ac70bbd04ae4e58e3b3a17930b4987a4c11660bbd04d1820f474c7095311308257264c717930b8d8226c29e61ef30bcd8566c6d0928638af4853e260c71d9d0479857cc29e61df30f5585c6c2fd60b550f11830f412b92da3844c825626b470a2104a04968e128239a38ab885944195131a3864c85f7243473223111182e743f261ec3049283294166e0a370f6b85b4c3bd21e6704b385d6c11b6177b0b7d87c9c18f61dfb0aac831645f6215d70f0187c642f461d3d0eeb87a4c13b21ce30f4d854e4127214f30654824ac4385322385f38960a44471d370fc982cdc2da61e6704b38559c2eb608db0e6d85dec140e0ba70ffd855e4670629c315e2824fc3bde089b1ed88bc0a538714d70f738eb0a438709b10a94857e418321eb89361c7ef416313ac38400854243ffe0bd70aeb828dc3bae17050bd18738c5e061e9b04cd8566c3b3614f3057987bcc13e608f30f45824ac3ed61eeb04f585e6c12960c2b044d876ac13021e890b38856542e62164504a6853e429d22f830a7a857b42d8a15f9060c831625f071d9d0f11889d4147a324d0af44ce0e173a1d7105028201429fa091292c1c20042a121d9d0f34875a43e6e1f0f0a8785c142f461e930f4d8266c29e60af30f45830ac3d1217310fbc4c20e3d362cf10acd4fc0e2f461e929781c741439c616929381c2b442d722b039d7087f6a66071d11065a8f3642da1) (ReplayFast.packedGroup 6 0x230e9047c5e4c2bd61deb057987bcc2b96155b042d88c3e2c7209530b48826cc15a21f6d18624a43e3f2616d30be287fb4601e0a9913f28f054536e0ad106288c1d444aa16c91207c5d6c3b8e0c2710aa4c03e173a0c5904ac87cf447ee1e1311a88961c39b60ae691fbc2e743d8622f696fbc7674173a1ec304f58286c12ba35210ade826542cfa0c19062c825643e7a22f78bee8780c2a4e175b0f93493de3b3a095d1a9082654129a167d048c8c79a6eef1f930f61853a418b22fb10aac8306415320afd13f28f05415a216910628889542eb6173b0ee38309c3e4e1e030fee8a6dc776e1ed30b698b15c2f8a1fed0ffc8c1d43d3a0c09066485db2776f26b71e7c8badc29e6171b0f4d8588c7d6e1cf5051f4a6de18021d110b888c9527d6f17050b494bade6faa17929b5bceac413d526b79e5b8203c2e7e20b70f128fb5a796f170512ab85ddc416d24b78bbd8d35c2eb609891c92482de2f26223705a182acc6a6e17631f8182d8c3b2e1e9b0a798bd5a6a6f1d9d0fab85cfc15c62f570a798246c2e363f410611873d4147a1582991bc9094130122378ece85e4c12a6179b0fcd853cc15e6091b0b8d87a6c2d363f030ef185e74177a0c2319438588a7baf1d9d0bc98540c3a060c7f0f39877f42f4627589f6bc76742f263cf90b1c8572c15e615eb0fcd8f35e12ba0ae304a94d35e2ef61f7b0bad8736c16b616bb061d8ae5a5eaf08010ece823cc159609cb04f5825743dd209810eac890924aaf1d9d0bc98238c2ec609530bcd8216c29e61ef30f4d877ac12ba09fd0f1e87a4a58af1f930b6985f143fda087310638739c2eb608db0fed87d6c3d762b9795f182922672f0c01172a8e60439b631810ac0857044fc929978f338559c16ce175b0e6d8276c3fb614db0edd82b4457c62e009e4bc29443e321dc50f5c857ec2eb61fdb0b7082b427e2f0a510fc98985c15a21ded0fed828ec2eb616db0aa38799c29ce1e270bba888042da6099d0ea68209410e526178fc98294415a21fdb0bad8769c3cce14e70e89888042da6082515254805e2a1217930fff876142e1208890f548d13267cf15090bc982e1412f12de78a8487ffc2bda1fc90f148769263cf20e70f384879e3b8a2ae69f73c568c29f12ee784d187c326dcf0c0105ce85da469492ae7852887c643d7215fb0efd85d6c11b61fdb0fad8ce1c15a120e78a8482f245c312f678a8485e4c2b0a1f2504a9825143ba61e450fe98bc1c122e1e891dd38b19c13e23fa7040085424130208b10550858a4129a17f50b864b19e10023fa704c0831c42b6217f5045885c327f4f37a7050a822326f4f08010b6087d52774f080116d38f69c401208b09ed3c755411192da785a087d04111925a78ece85a2c76121df305de82e6c2d252ea78fff87f5410d926a78ece85e4c3e160c8b0b45853cc3de61df304f58226c173622c70b494829e6a0e083b1f988236c12da17111b2d4ac9e4b8e17929993ca4d412a523278ece85e4c13d6179b16a34949e1002150904e8877443af121278bc9820ac185614f30579827ac2f36099b1d634889e2f26174b0465853cc13e609eb0bcd8766c758d20278f76826ca7f8f086d0b864bf1e2d2a1eec9be3c76742f36085b0a7987bcc3d361deb0f498f11c2d2525c785e585f2c3f9614f30f79827cc3d36085b05f58eb1e4c8e09529563c267458c216ba9163c22cc16c62d8906114d31e3b3a179304e987a8c4ac60c229063c7e4c3cce14e71bbd4dd1e6a9a17ed1d824ed1e147630910b6d829b476613d47851d8bbea5a8f2af104ae4d51e3b3a1e9b04cd853cc15e609eb06158257417460b789323c76743d26169305d182d8c12b93c4785d18538c12b934478ab685cca488f17930b8d87a6c3d2616930b51822cc2e660a8306114ee1e3e0e388119c3cad84180123878fc98321c2ace3587913d87d924b0f1ffb0b038ac1a530f16d3061287d92430f1f070b4385d6c13b616bb04938a112550f30510f834ca1e39ea15829143c5e4c3d161d8b0a79877cc2e361e9b052d885a42c453f079d5d85e4a5e0f17930be98774c62f13b0797e082672560f157906024cc1e3e6616d29183c29243b921e889683c29b42b3935079083830024a0f179304e585e6c6ce531078acd87a4a420f0ad10b6885e444c8936078bcd8981e41f216229d03c54243d363f790a79858c468192c0785ce85aec3d7609bb0bad8236c39b6177b0efd8281c3ff60b27062c855e417d21f59060285f7416fa0cb89cfdcc7ec173929fb8bbe85b0a63f71f7b0593893127df71f9113224bbee18020ad113168ebee2f220940957dc7f1410a21f65133e82b4259f717930f458762c29e61df30f4d8296c3d2631890b494ddee10e616d293bdc5aec3b76175b04ed8309c16ce257a96bdc5d8c12a5357b85798222a4af73d550fc94e5ee797631bb1b3d8e6ec11ea313b1c9d4d9ee2b721db90f078283c78f6339a913dc2d142da53c7b8b5d826ec2eb61cdb0b1d85cec2ef614db0a878d92c7776219b0f044eeee18021e2d0ec78960c473634cb0587892ac128139bb95da8fcac7d1531bb939d8536c39b609bb19cd4daee3f8a09511aca4eaee2e361e9b0f118274c3d253cbb84c48a4ec12ca22010f338559c2eb61cdb0b9d8536c6676273b8600853843ac20940999dc300479360c09160d825046d5a0a0e9c9dc926c7d15293b95da884ea62771679056b484ee54761e0f0edc8fd6c7d15263b8ab38e8ee4eca25e0951dc300445b63f5b18ed8e16c3c12173b0f9d822ec2eb608db0e6d82d6c3df60c3b050782b5c3a8a0b11046887d943a7217910f6c8a76e3bd2094098edc78b43b1e2a9b1e4d8302411761cdb06438996c3ec922db960d8fd6c56b52cdb85ad8536c2eb61cdb0f838978441b709c90fb24fd6e2dc20ad697adc788c3d26169304598a02256b73a5b0f16877c43b1e2a9b050782b5c3a8a0b110fb28c1d4110e1f1d1fa64d96e2f7615c8932dc7514141d3a5b9c2d8283c15ae1d450fb28aa6c3b1e09f519354e16e3e0e0c870bad8736c16b6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e6705b385d6c13b61fdb0613876ec650143a18fc98771410263586b6d0c5de4158215e8bad0c5aec3e8a175b0f03516863b3a71a10f4985a4c174621b0b8d0d06843b3951a18ece8991c834309fd0b7e82572bd431e670ab382d9c2eb61cdb04ed87f6c29b61dbb12c55aa86100215090ef082f84147162a18bad85dec7a697ca1860082e743f260a51056887f6c1476175b0b6d857ec148e15470f338539c150e1e27110097482be4308710f785bc863e2217110fa25dc8610023f7904f88e81c126231d4ad90c309c3c4e175b0b6d85aec1476258aa190c309c2b397d2192c48333aba4316d33a9085794b84175218fc985b4c3fda08250561970843d3a20c70fb287ae465e267c11f8b857543ff209c915ac5d886958274210a7985c6c3d360c233510c7a4c150616a32610548863f26156d05998abec14915c218ff682b0c16e94c218ba28d11ae84315090ece85e4c3f261e8b04f585e6c12b61e8904ae8254c2b8a1f3305b1826cc2da61f6d0ab687a72cf830c0105ce85da43ed2090f052882b4456060ab8b1e0c7e4c532e6241110085b4cb3820ad10b68829443f2229b70f97567063fb6083b0bad8236c2d7617bb04d387d9c1492156d1a48856742e6620e52360c2a3412c57ac1861d8bcacd58317110b6852b063b3a179332608254c2f36085b0a7987bcc3d361deb12b185a4ac9831d9d0bc98790c1166095d1b5b85a4ae183324d057487e62c1831ce904c0503063b5a0832bfa0c5e4c1396179b04a982d0c138a0a38b3a0c2fa42fb947418b8c87d8c13655b418bc9827ac2f363ac6b9a0c20042a1209d10ee885de2fa831e9319c585de2da8315090fc987b4c3c8a15a31b2585b4c3d261fed0f4d8266c2b361e9d0a7982bcc3de615ad05e58796c1156083304bc85a0c7bb20cc51f80889142f922938b120c789cd08216db0fc89b10614760ad0a620c7dec69ae1cdb0628830ec15a1784184f5886c45bed684186138789c2eb616db051d82b442da20c51112a5be062dc27d811e9a85dec3ef6175b0e6d85aec18760ad10b688314414920b110b075f60618020b9d17bf8239413ca15e5054b879dc2d1e0a1f0faf82b7c17020c6f15ff9700413be17050bd1877f43f9a08010a849a4043d2614e90f4d8266c3b3614f30579827cc11e61e8b04e582f2c13d6179b04ad830ac3b5609792d80879142ef20c310f9885cc45caa09810f44878b43d8a1e910b2f8f5d412423c4cad80c5e4c12a60b4304e28bd5c16c609b30fb6825d42a8e175b0fed85dec15a20c590b48830645d6d6901840085e4c2f461e930f4d8266c29e60af3047982b2c13960bcb0bcd830ac12f20b791f0587de42c4a09530f988756416863236ae00c5dcc115a2e551cc08736c127608bb0f04875c480021eb11f2a9400615923a930b685000615620a490b5d85d6c43aa0c2716834affe18e61e73045285a947baa09df0bcd8216c115a14f30f798b9547302082b0be5830c439b609790ebc85de411761f7b0633853a42d461e09062c87fe42b252f7f94cb8ce5c440215cd045687cb43c5a1d2d16a6892dc521e1ed316cf82bf4627e327f0f878307c133e179f0f398aa7a64ff08010a84876742f263e3f0b2e879742a461d23059185c8c2aae1df70b3f874fc3ce617051f5b87a6c13361d9b0a7982bcc13e608f30f4585e2c3ed60c2b0505876ac5e7e0b790fbc87c942c4a16450f988f87c3d1209810614856543c992f3f8400853a418b20a9913f28f47c107e1cf50bf282d5429aa15950ba087982627f0c7f0b828f75a7c7f295f0f3987494114a16a50ad287d5c3e9e080f0f6f85cfc7baa179b0fcd8216c14b614f3057987bcc3be6082b0fc58572c11d616f30be5877ac3b1609791a6f853a418b22fb1060c82a6447ee27e51e0a87f7415a23cf90b48858e269bf08010a84876743af20b790f9885cc47c3e090d0431826043d120c291e7c825742b2a1e910f26831f42c71295f8400876745cbe3f9f154f4b97e10021d9d0a7287394120217010f6f85c142f461e930ecd827cc14161dab0f3087d527f3f1e6904b4855a43ad20be70f9b82c0410ba393b0fa74b67e1802155904ac82a644fca3c1514678770415a221a5062885b246f992a9f8ece85e4c7f5e1d631ab78dddc783e173f11a78f3e46a3e3d1f051f873d42c46171b0a79827ac2f363cd69e8fca6dc2ee231b89a8fc5b444fca1fdb182a85d6c2ff615789f0fc20042a121f310b98826043d121e910638824a2783f1d9d0bc985c14564e21271f778bfbc11c617631d314bfbe2f261d970bbb85e8c12f21e930fbc82de43d361f310b12853cc49ea179b05b18254a7ddf1d9d0bc982e8c3d261e9b04cd8566c29e60af30f79825ac2f360b6b05758226c12a60b430bb18fd04184617770bfa830f43e1a2a790b988ba9a6adf15090bc9856143b0a0b850bc282c5c1112179f0e8f85c142f4608e30f498d51c3d3614e90a798bec42ab229390fee88fda7f5f3daf0bcf85c142d263baf8acd87bcc149608ab100b4f6be100217931bbb89cbc2e7e1d970bbb85c14564e1693109385e8c12f21e9b05bc87de429e616250f98823cc159609cb0bcd826043ab2095305a1890924e5f17931da7888bc5bee14f3041587a6c7d6e1f5704078b13c2c4a152504e28254c10b625850f7985cc42f963a009117c76742f3a1fdd1ca782004180215090bc98bd3c2d261e9b0acd853cc3de6090b0aa582b2c1396179b04ad8226c12a60b4304e2826cc18461ced10b288694519e23f717d88770412820a210b8c8d1243bc22eb69467c30042ab209590ee08a4025e9f2e4f0431830547c9d3b4f8f1285c14589e234f8fee8218c182a3e4f17278e53e4fca364f054c88fdc12b13e4f9eb285e4a5c9f1e831ac84d93e2da227e50fed85dc43f22175b0eed8f652589f0b9d1e7c8b7dc29e6171b06118588c15061cf5051f879b46d1e0c19062c825643e7a23f70abe825f46e8a175b0bfd855e460aa29b713f24da3e3b3a1793104782574132a167d0b0d8786c15e61ef30fcd8772c3ab6) (ReplayFast.packedGroup 6 0x6e4984008588c2e3614f30479859ac130216210eda5a92612521e88a524c27d4f94172498ece85354436a08d4a124c25743c860952ae24c7a6c2b3614f30f79827ac2f36089b2cc48588ab0930b9d0fc987c0c19060ab8a824c25742bd60af30ea5854acdf130b190afc53e263b3a179b042d853cc3de6171b0ef58d142d7137389191a82032e7130c0105ce876342b1a16bd2ac48572417821d350b8a556263f2609330f3151626dd1208ad0b9b566263b3a17930ea18250c12a630c104ae5062612b21de92f44c568412816e89a94487b5a9d1344f1052485aec3b76175b04ed8309c16ce159d398482672a5130c0105ce94c2413ca15e50b6f82e0413be1e853ff88e64439b6093b045d8782412124f09052482ca42a52099d1cea8309a9e1316bb0edd85d6c13b60c2705b385674133a1eb13984d34c43f25530985429ffc4ea12174f1cc89b42639b61f7b1e9a5d4262e6e0c0130048e64439b614db045d85e9c3c1209092504913c42d620a4904a08c6042d761f710bad8309c2b3a099d0f4699bc29413620905249bfc477f962098fc985aec2eb61f070ee38309c2b3a099d37f88d5443eca176d0f198564c3e9a17f9337858026173a5f710fc95ffc63f4e4f7118285bfc6173a1f9305a294bc4615a0a490b5d87aec13761dbb0bad8236c39b609db0b9d8771c184e1fa705d382d9c3c1209090ace8267483e2176d30f897dc44af561f18f3f895ea83e30c010b5887a34128231810fb885cdccde30b9d0fc982e4c2b26097d0451876cc162552f185ce87e4c9ee250f122788736c73221f2304518564c3cfd44f186008536c11761e090484855c44e8150f18b9b82e743f264b712fb8c7c8c11461592a7b8c319c2cce1cdb04ed8589c1576099d05948782296e30c011cc88736c127608bb0fbd82c9c12121eb10be09e5c2aae315930ec982cf42ac579719e6085562b2e3378104845a5c611921ec9048485674482208baa0b8db2c416ca17a50532959c43d0a0a7eab38c7e4c2d0a08cf0b178277c3cfe0c8524d89aec413120b110b6887f6c10760a3b0bad8236c2db614fb05238551c2a4e1da70f3385eec3df61e273b58878b410122cd90ae4857542a3a156d2b588f2c43a256bb1a1d885fc4434a429118ec8a962876326810e6d8536c127608bb39588300415a2262d04a087ac43d420a08a4d8c74b44d021cdb0a6d97ac4768e4290af58c2c441562166d17ec5dac667aa159cab58c2e743f2616d30ff68831c11860ac313305cac63fb60a3b0bad85b6c2d761e271d835b2c6173a1f9330589e4c43e4608a30f3f85dcc115a26810ac9942c639b60c66b058c2e743dba09dd053f85dcc115a26810e6d8536c11761e0904848a22c84621fdb051d85d6c2db616bb0f138c07414914d31853687a342da61db30ac9514c651161e08bc98c3004173a0c0d22889d8c4a26317690467822b459c17e31862a8330c3ae96e318b168584c3d99763186009f0c4170209df0bb9822b4d4633981172a8736c12761eb12118c2324a0017c31bbe8858bc2ee608ad1cc08a3545caa1cdb0fb28536c11761e091445874a43fb60a3b0bad85b6c2d761e2719965df46180275d111008799c2ace0b670bad8736c13b61fdb0a6d876ec15a216d1131682c446c0175d1860087e4c98a209890b2482c445e9a16d10fed820ec18760a3b0bad8236c39b616db0eed853ec2a0e0a470aa38549c3cce17bb0f7d8251c154e1f7b05438789c3eca42510aa987b4c2ada1e9d0ae4856743eda1df10658822b43c5a0941040785e7c2cfe0c7f0fab9b2442e7e1f913d2885f643b8a081f21a8828fc39ea5550a1a8c2e743baa1f83055a98f04137a0bd8aaa8c28fc2baa17e538a8832542f421f390eba5c5462a12179305aa87aac29e61e8b0fb585e6c3d120953053887b8c12997a5185ce85d64144a1ed90eec8d93c157a17dca128c7e4c872216d30bac88cb298a30c010fc992244115a499136c882b442da2262d0f8891e442da66f910fb29f3843e0d6f918fc985ca43f660a49120785aea8f231e6705b385d6c13b61f070edd87d942e520a48a1c8c7e4cbd42291138b05b6463f261fdb051d85d6c2db616bb0f3382a1c530e0a48a4c8c2e743f261ec30aa99a244434a42910fed85d6c2d760a470aa385a9c149215d5157d8207418a20b7514fd855d285230c010568898b449716c91860082bf42ab24ce104ac877a415a209a104a05a2463baa6710a448ce6045caa3bfd0e6d829245e9a08bb0b5d878242eb61fdb144559c463f260a3f1ac885b44402229970fed828ec2eb616db0b5d82a1c14921f653a88c2074184a65119b1287a728a23096505d293784119e080f0bcf859fc18fe1f570fa7858bc13be0b450ea29684415fa4ce123f085b42b4231f9323f085b443fb6083b051d85d6c11b616db0b5d8799c178e1e27052485b4c3b920c1d0f4e85db4afc277e10ed78ad6418a21571148185504540577e18bec9f282afc31db93e50876ba8fc31f1127705ef8686c216d2adf0ce6045caa30910e6d898b412761eb0a1f0cb9543c120cc928f08a22a9bc30c0104568e6045caa1cdb0664824eca3c216d10ae087ac2a3c31f93051d8c2442db60b331d985bb862f0617dca770c7e4c532e62410b6987fb43d3a176d0ee382f1c2eb608db0b5d820ec7c017ce18bad9738616b616bb1b005338618020b9d0fed830ec2eb61cdb05ad8549c3ef609590aac82fa43bd217dd0f4c82502dec3089914ed53d8629ca1ce505aa55d8695821622b3b0c76742f2615230e91859fc15261e7310bc54d863ce632630f1150d863a8a2f2b0e6d8536c5df61fdb041d85d6c11b616bb05e3829242eda2458b8b0cabec3eca3075054385e442db66c40b730c309c71025b20bb30c236c3eb556618fc985b4c104a1f6536308289c3c4e08db0b6d8241c14761f450b6485b42d8c3159d04ce82724183a6fa0b230c79b42b3a0c270f1385d6c2db616bb051d82b442da2085114c457e862ac61592b7d0dd68414914fa1ad908bbec2b3a1fdb192094882f743)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89b0a7982bcc3de60acb04e58546c2b3653f8b3fcc54243b3a1fff053e826545d6e16290f7654fe63b3a17930eac957e413a615831283829f4d6d155f98ece8224c3d260c7d0f12820e2d3f31793277c8790c12a61ed304fa85dbc3ade7ca10f1753be6ff9278e90b1185c6c3e3614f30579825ac14360b6b04fa82e743f2654f9307c87c0c3d5e21e705f7553e6100209550a9082654130217f505a082c342b5a61b8b07cc20042f260b550fa0826041242167d05b18238c12a617f504e982f4c2ede170d16a6830c45ca94379840085a5412867fc90b1182d542e361f410a799b9242f5634a0b4bcc20043b3a4c793fe49e3a42c46171b0f8d8226c29e60af30f79825ac13d60b6b0acd82574187a083d05aa8224c2a426e1904c082d043e194c798400854243b3a17930fff8590cfd720c150b4187a0c107a095321a4822cc3d660b4305aa8224c2a421e9b04cd8566c29e60af30f79823cc16d60aeb0455826041682088d0ad6821b43c9217490ed2874142e0a0a6f057a8575ccf8261b996a6906e6c482159cbf5cc20043b3a179304ae827ac2bd61deb0bf5853cc15e61ef30ef987aac18d61d6b048d87a6c3f1615cb0b55879ac11d60b1b0ac585b2c3f5615f32c9c825542a4209810ea082d04ca72095325608f3e42b061d43045985acc3a0a170504ea82e5411261635050685934136215d704fa99324cf822d4cb29cc5e4c13a60bd30446564e61002179305aa82f943e8217e504c087b54144216210f1082484c47209532560822cc2d66170504a68575c13ea5658b11cc54242f2608530f698274cbcb23f070449875645e061e250b828758c3fb21f430537856d429da1f6d0f44859242bae1df50eb79af64121e3d351db08bcaad7b325450bb787e4c2da65dd9041285f14125d5dd986008831c10e6175b0e7387f6c11b616d10fad89912d3b3642924ecd1b6485b171d98ece85e4c2f7a0bbd0f218235412a61dab04e9827cc3b360892a36cc5e6c10b614f30f7987aac2e361deb316cdc9242c4542d98ece85e4c91b208d50f55876acff9214f304f9827ac3b36669904ae5236610021d9d27ac876542f7a7fc93c748c2e429a94f5984008767412ba09eb0af5877ac2fd614f3057987bcc3be61eab0b8d87a6c3f16158b0af9853545b6a162305f285f94142a09810510822842e424c5904fa95964bcb3179304298fc1c3a0a7f48ab2cc54242f264ac104a982a943c4a1d050b8287ccc2d6609290f44859246dce2e64a62cce58c3a0a0b370a9b828dc3bae0c37342cc2bd4444948598ece938643c46171b0f8d8226c29e60af30f7987a2c2f1617ab04b587bac13d60a1b0bcd8256c14d60b6b05758206c3cb615ab0acd9166429aa6c291b585166610021d9d0bc99226416aa17e5050a830543daa098104ae858843c420921354c99a663c860bbd04a98268c11256a998a8485e4c3ffe167d372482d8c11c6095329b085bb413460aa50f1282c94106609290bd687a22913308010a84876742f261fff04aa8548413021d4105a085d044e72095d0bde85a54132a087d04ea85fd42d261e3505868bb9c3c4a086d04a987424404d65198467829fc3cfe55e90fee83054f7d214d52d0c85cdc9c32200934e45b8663f1a17f4a70cc23cc2de614f30f7985c6c551a1e22ad0cc2a0c2d061e83051f858bcb8321736a10cc5b4cf83309631458570662f261f930efa8b93c82e216d1100487f6c107616f30bad8236c3de61e6704d387d9c10b609530f9985b4c12c61e6d05a285ccaf7d31eab0ad5853cc3de6179b044d8f7543c461e83051f82bd42e6e0af120b8557a63b3a63a905419f3a412ba09eb0bf5853cc3be61eab0af982004c5d214d516da85f94142a173f051f8260414420af50b9b89514c4825b68b174c8024d3921736be74da3a4132a173f0ef685cdc3c5a64e984fa98904133978e984799c0a42de568e98bc99ada4147e4769046a87aacff9214f30f2185e6c12a61ed328e485cda8ed35c6931b485cdab6d31e2d12bd5ada6130617e505aa9e324ff9163698efa9f9a42a8651c90ed787b4c3cda624105289e3243d3a0ad105f2820743fb621d930b4c5d6c2e223ec0bf34c20042f267fc90b1182d542e360a150a79823cc1436179b10048260493920a210490944a412a55c698400874947baa09c30fcd8216cff920af30f7982d542b9616f305f285f94142a0a3f04c085cdc3bea0a210b10824842c721daf3e5098904536e1e6d1afc88762c75308010ece932a42ce61d250b528f7542f361f9b042d853cc15e61ef30f5585c6c2a5616f30ef58288c12ba16430bde82ef479f21fbd3c64823543b5e17e5050a828fc130217370efa87884792e15f9040f532a610021d9d0bc98788c2e361f1b044d853cc15e61ef3047985eac13d60a1b0bcd829ac2b56095d361485cdc9c520b550bf282854147e09810efa828841242254528948254c3da651c90b3e98904536e257b13f2878b4103e09e30b9f544a63e661e431092859f43c5a0ae30b9f538a6100209550eca85a54132a098104ea85cfc3a821e3504fa8a65cc4821e2d12bd828fad85308011a62887e43b2a30b8b214c76742d060c3d041e8535486927fc8b814c53cc3de6171b042d99f22ff931eab0ad5853cc3de6179b044d99f267baa1622a3e4c5b443fb6083b051d85d6c11b616db0b5d8799c2f7609470f1382ad43d3a159d040e8323441ca0a48ace4c75043c6969c984fa905c2939309832f24905c2a39315432524876ba83933be92bb05fb2612ba4ac11303827aa9d931d9d0bc98254c7e0e14f304f588c9c12ba1e9318d88c302a5931d9d0bcd8216c29e61ef30b8d87a6c3bd63d890f11593264d0230d10f045e3263b3a17930bde8790c16aa393504a95832612ba29b10f555fd263b3a179325a4825742bd61deb057987bcc2d36085b05f19e52296931d9d0b41820f44a0a0892a1a4c5e4c3d561dab0a79827cc2f361d9b04a9822cc1125794994048224ab2931d9d0bc985e742d06083d05ca8254c2ec60892af24c77d4147d) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x34250fb882dc464d60a48a15ac278c3c997cb585ce9e5c479821ebd05c95d2d63bda64e8aa5ac5f9416a964b58bc992754d86a16230b8d853cc159609cb0fb587bac2f36095b04a987cccaa6a17770b1692cd28e6b1d770efa96cd6f742624112bd52cd63ffe4d350bdb85b142dc609b30b5a87bb2da6b1fff1fe3534d68a6a7c951e12554d6132a0ae30f26514d62d6e1d59331a9ada4192a0995212a85ddc13661ded0b09823c4118a09cd14dc88e1acc6b1d9d0bc9831f415c60ab3041c85ddc136e08f10ee28782461a22386b61ac7674173a17930b218550c3c8617bd0fde82ef4136e09530fcd82bcc2a5608eb0f2685ddc3bda162d2aea827e42f6e1dc50b09823c43c12173b055d85d6c13b6152710638599c2fba0c630ac9557563c4a1df90bdb823c4684a69d584fa8535a93ab17930f698260c17a609d30ebb9db542c466a150f8d5db562c86154304db82bd418021f930578822b482e2458904c4825b4481a25e11d168567439b60cb10613822ec1282175b0f04879442bf615470f338f62c3b422c110bba5bd5612a64f5585e98274c2e1957558bc990254b92a5b9525aa9985483914b558f12822143a0a1f050bdb9c5543d36159b0ecd853cc3de609f30bcd8226c141616230f309c762e2ab1793282a8274c3e265c5504a98790cff9216230b8d8226c29e61ef30f758256c181609b3212a8798411a942558fff826545f8d5c558ece85e6c3f3614f3057985c6c11d616230bde9ada43c9a47150ebb541563b3a1793044982ef416c616230b8d87c6c29e60af30bcd82dac83295b958ece85e4c12ba09eb0af5877ac29e60af30f7987aac3ad6171b0f4d823ac10b616233252874142f6e5e950449822cc832b095305e985c32bd2b179304e987c4c12a61d430b59859342eee21a10ef6878b411e20b551a1285f94f92b0af50ebb572562f261e05324a9d256ca8a085327f2592562f2641c917838274c3d26099b0579830ac2ef21db6a04ac76743c46171b0a79827ac12ba7e15338ac5c143b6d4715b42c85ddaf62b17933f0a9951410a64fe512bc8f9c4862b17930f4d8566c3b365c490a7987bcc13e60aab0fb58226c3b56162305aa944562d6608b30b2682e52fc2b1d9d0bc985e748392085329b09985613a60bd30f498266cd42b0af305b585c32e42b1d9d0fc99f7943f0a0845062285a7c3f3e1f650f398221c11b61efb21f29c0542f3a77e4b80ac5e4cca8a085327f28971415061e8325f253f96fd921d9cbbf2c5e4c87ca41c9042994d841506098325f2c547c3d9e1dd90f8885f5a87cb17050fd75f796100215090ece936943bc217e10bf382a5c14ae16570eab858042a021f570f399c3942f3a7ae50f118226c3de6159b2bb28fac483917ae58bc987b9caeca41c9042987b4c130609d31f838265c3d2614f30efa8566c13d6179b0f798226c61427ca10b0b5c3963b3a7b6533b28257413d614f30b8d8588cc94a57658b828245acecb6429060a887e2f6cb1d9d3f328788c2e36089b0a7987bcc1556166b04f58302c2b56159b04ae911942f26257932a285a4c16aa08b30bb1832cc176a0b94bf32c2a0c3dce42650f418265c182e1df50f8885b443fb60a3b0bad85b6c3cce1e272c32509963b3a095d04f5853cc3fe6171b0b119929488cb08850f8287982b0cb0c010fc987f743d060997060b895ec3e2216d1041d8236c3df6098704a397694ca8a1f330b69879b4168a47c9055a82f6410421f14aed2c74142e0a2d4ca6d2c3004173a78450f72857943ebe08df0b6f8277c3ce64c25269292c94924a0a83041b827d4d14a2009192694a943d060c5f1ec885b4479b208b4a952c767412ba09eb0a7985c6c2c461643225287414c94b3f0725605129615de3c9737c085cbad14b08010ece823cc39e616f30af98c18c29e60af30f79877cc2a421e9b0b558216c2fd6594904ae52c96a64a0a8334ec54c963b3a1e2310fc85c6c29e609eb1b58534963b3a179d2c929e4949c326c28bc92c2a0c93b15925a4929121418dd4925a70c8788c2e361f1b044d853cc15e61ef30f4585e2c2f56096b0f75827ac1436179b04ad829ac16d60aeb040d8796c2b56159b22cc53096b89263c504a185a54ff9278e90b11823542e361f1b21bc853cc15e61e8b0bc585eac12d61eeb04f58286c2f36095b053582dac15d6081b0f2d91662c78b794536628c18cf58a1e230b8d87c6c113614f3057987bcc3d16178b0bd5825ac3dd609eb050d85e6c12b60a6b05b582bac10361e5b0ad591662f58b4d45356256b1613060952b562dff242c46684505aa85c6c17aa14f30bd587b52d98b08010ece825543d2a0a9526a29ff24f1d2162304c085c6c3e360b410a7982bcc3d16178b0bd5825ac3dd609eb050d85e6c12b60a6b05b582bac10361e5b0bfa825748b32083d0f86535163a8665452aa2c5c1418dd6545a96493b228a8b085b04a95e516948a1d4330a282a54dc8a7a45270c585163b3a34c5046a990a4c1916e45840087a54152a09813d228285443f17a45bfa491b643a0a4ec8a522c20043b3a7fc93c748588c29aa08d50b8d87a5429e6098104f58585412b97845a82296116627e156eb422c200416aa1f4137245411610021d9d0bc983034ca321e73242c82a0cd3b26a850bcd8216c29e61ef30f55875ac1236171b0f4d85bcc2ad61deb0b119ba1412ba52c9061e820f43a0a0b55044985484dc3208b304c092d24168234e2b742c76742f26179d0bde82ef4112609d335b48560ad50b1d9d34bc85e74850a44850aeb50a16890a680520828243c14a209f505689b424187544858400854243b3a17930b82907247e0e369917838214c13a614f319268c98c3d261e8b05e5824ac2c46099b0ecd85ef43f7a0bbd0579827cc12960c2b0ed582d543e8209810af4878847c163ee704bc85cc42bf20ac50f445041610021d9d0bc99a014d3f214e30e82907247e0e36990b498214c29e61d9b193182f2c125609f30b11879e43b5617bd0fde827e416aa1e210fa082602d00b15430b1185c6c3e36) (ReplayFast.packedGroup 6 0x92d0b69878fcacda1e670eb382574861a175b0b6d827acfc1a1fdb0bbd85bec15f614f30f1b82f7c2e361e23054185f3c12b21f110eec8234412721758ab4ec76742f2617731100832743eae549d04ae90c3413d6600d0a7985cdc12a6171b24e48788aa93b08010ece82ef410fa614d3fe482d54130217e5051085cdc4a8a0a3eaf8ec76742e266ccd288e82ef410fa08e305b18588cff92711d0ab9888043c5a09670ab38765c3dde08db0e6d8235490b20a0705d38536c3ff644852c0e5c4763ffe7baca88ec76742f261fff04ae94dd413d615eb0b82853cc15e6171b0b4d8588c11660be30bc6825bc2ae6220104b38559c11b61cdb050382e9c29b61ffb3c0ec2ebcb03b0c010abc82b3c4b0e3383054c8fab412817fed85ce87e4c3ffe0aa305df85dcc3cfe6ccd0ff794fb43c5a0b3f235685dbaa7db51ed047182cfc11e21e0914d2828129bdb0b9d0fc987ffca6da1ddd0fa98755c177e690d2dd6907b2a3db53750b8285dba83db0c0126d285c4cc0121fa705338599c2eb616db04ed82d6c2d7608fb055d824243c120c313d0682cfca9da09e33e6687fbaa9db0c010ece85e4c12ba430d04f59803429e609530f25820ac3d56171b0f118274c2fa6478d0bb78241429f214e90af4831642a825e88a9b6c7ffcbb5a6bad3ab685f9c189e08ad3c225d5b63ffe690d2dd68215cdf5a17bf0496878fcacda430d3f06878dc17be5e6d8be787c44c89a16f50b68559b610020c010ece82e743ffe15bd05de821f4c29a7fc905aa826042fca0a210f1b82f7c2dea29b70b6887f6c1876175b0e6d82d6c2a4e1f7b04a085f742fd27970b7d6c76743ffe45cd05de82d8c2c467badace68c98ab75b08ad30665aeb63ffe1f3f0f16822b42c7e1ebf2356879babb5b1f930fff9aab4155a16ad0fc787cfc2d3a16270e6d822ec18ce1e093d56827bc11e2163f0f3791ab43d7e430d0ade9b5d28d5b170531ba5eab6d99a538d0f5f5aab618020b9d0bc987ffcc85a176904748313c3f02712d0b879b334c01a09530f69982b43c120cbb0b6d823ec7a6960ad8ece87e4c9a5a095d3d7a827ac2f1a14f30b8d8588c2c863d350bbd85d6c2a761e670a73873c42da61d290594821ca9a5b1d9d05de821f4ff920b550b6b8b3843bea17e50ac75c4b62f261f930e7c9d0b411e20b8f361690c3415c609530f699c8b4180a17c53516c5b4cc5421e66b916c301c2c0e175b0e6d85cece99a0908b616d8dd42e0a1d0eba16c7824534a1604b216c7ffc819a60cd042b85efcd21a6ccd0af793f343ffe08f10f1f8238c8b994fcd8400830043c12173b0f9d85d6c11b60b5b0b5d85fec180e15270aed94b34149245cd30a69a73413020cb11ad1517363ffe79cda9ba967362e0a096eb4e6c200418021d9d05ce87ffc2b7a0bbd043e985342fba7fc905aa8260417ca1e37051088954128217e9061054b36178a2704b166c55b43dea25e0be66c75c42ee26a0cb666c7414d9e94ccd8bf482502e99b1f9304dd8321c2ace68cd0b69563362f8239fab466c75c42f8a0a49066487d92c19b1655390a503362e26179320c69803412a61ed33dc69f634d69a564cbda6c736c29b6288ab5a6da134a69a598d0f0454d36180215a10ab88292415920cc93ca68736c3ef60b2722a6cf30412b1794d8fc98321c2c4e15670fb28b0442d39614d840087674177a087d3fe482d543e8208d4ab26c7ffc3c6e524d0ade8278cf61a5f0d21c6878faa49b1fff3d7a9f83417be17cf0f889a134c89a1f910468591363fb64ce10bad8549c7981684d860082e74d3ea1d930ac982cf43ffa3cc13d868549c1282175b0f539b6328f1b324d16da5ee362d7609bb0bad8736c3f4e538daec69b5d2c71b090921c6de8343c117d8dacc682422bb1b1ffd0ec95b6362d621562a6c6c300414921cf10658874ececc20940acc6c5cec1576175b04ed8549c2cce3ca0a0c6d0c342b7a6d750e6d830ec13760c870be38589cf61a5f0d048487824e51b0c010fff9d23412820cb12446829243ae215eeba46c30043d4215710bb8829243bae688d846482342911b4a0d06588292473221d710efa8775abe1b0b9d0b9d82aec2eb609db0a938599caae97b0d85ce82d6c3db6175b04ed87e9c2e4e5574a186c76742f26095d04f5857ac29e60af30b8d85a6c2c4608b30ef15a4363b3a15f33c74877cc177a3a74a086c75c4b3e97e0d8ece85e4cc01a09e304a9825741306236504f55e83618021f7122fa5a836b3ea0940a506c7e4c12121e090b58832c414921d29059487d942d3a540d859985db2c81b1d9d0bcd8216c29e61ef30b8d877ac4ac61622b006c7b8c2dc67af4bffac2fd473015ff586339b5d42ffa1d92bbfac20943eca0cc9052482dc410a2161d065452fd618021e670ab382d9c2eb61cdb04ed85cec29b61dbb0484878248beb094105b8967d619620a48b4fac30043f4e0a670b3385d6c2db609db05ad8549c11f60abb04a09e5c42f820908bd7ac76742f26095d317a827ac11662606b17ac767412ba15e31082857aad9eb14e329ba533d616b614db0bad8736c2e7609bb04848782415620b710524543d6100215090fff827442ba21dd105e883224116e08f70e7b87bdc17ee1e010e8087c2492e95375ba4a85e4ac6eb08e30bb199512faeb1cdb1cc8575d63ee20940b6bac2e74164e0c672abac5f743b260b3d0ac95e5d62fba175b0a935a5d63bda7ab4a4bac76742f265755040785dccb76a095d04f5857ac3bd614f3057987bcc3ad6171b04758216c3c4616233c3a9eed42f266f550bc985acc2c9a17770ef6993a429ad78758bc9858b42eee407504a9822cc2d66164ca03ad3d542f257fb585ce87dec164e0c673e5a8f3042fba0a130ec95eed611666f54addac56f42d0a64b50f1185c6c113614f30f79824ac2b5608ad2d5a916d4a96965b58f7c85eda8b6b1d9d064a829f410fa09950bbb877b4dd6a17b73f5ac77e43c4a09f8b75ac584c11e276b584e687824cd6b0ac7235ac5d6c2e757ab595639aad2b56b47350a6b5aad63bda))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc2b05b582bac1156089b0ed587a24974608f52d31825742b7a0c0105ce87ffc3c6e16d10fed820ec18760a3b0bad8236c39b616db05ad853ec148e15470a938799c3df609470fb3822ec150e09410bee878243eca1f910ed09b40c2f9d5a638ece87ffca8c61db90b9282abc3c6e14f921c8824f439ea1ed311da5518e2f261fff0e7a8305429ea1f0d0446878dc2fea086d042987b4c3c8a3ee721c885de45bce20e70f7482abc12f223611e2452e8e3b3a1fff28d185e74eb461e2312bc8c3043d0623b4bad1c20043b3a17250a7c824f43dd2337105aa85484130151a384008767412ba46a305dc85c9429f215e90ba087b0429a946a38f118588c890a71d8b551c736cb0054aa384008767488064123389185c14fa4658a32711853942dca64a38bd187a4c4d621f0cac51c76742f261fff0a9182c8c2e460c530f498266c2b360af30f79830ac16d60aeb044d85de43e1a170d0b92821b42faa4323841a8788afa471d9d0bc98540c3a0617a30f498566c3de6089b0411823d484620936b891c2dbc2ade086f27115048e10021d9d0f34875a479354e23b3219e00cd44556238a7483162cc470ca50b8285ebc3b6e60ccb511c5ad4cd860af52611832942e0a17af0edb9b08e122e4da4a611c7674fb8615d70a6b830dc2f4617e50f4987a6c13361d9b0a7982bcc13e6096b04f582dac3b56095d0f8682d54132a17f4ade1d43d4c1996bc38a8485e4c2b0a0b850bd785e8cfa817dc38ece85e7410021ee70aeb830dc17460c1519b887a0c3d2632050ba087a6c133614f3057985eac3c160a6b04ea878447cc166c3860082e743f26417d1856856744bc269750fb282504184e0a270e6d9c3f42eb608db059d87dec2b0e084705938569c2f4e31810f04853ec2bf6150705238551c3cce1efb04a387d9ca97a1ea10ed09c80cb28651430fee85f7412c62fa1051285b4c19860ab90eba82d64516215d4aca1c32943a0a671504779c852a2870bd705ce9ea0ca20650f50aae9b40c3a260b5933fe5990e10020c010a8485e4c11ea417d1856856744bc242310fb282504184e1e270e6d82314e1fa0a210bad85b6c3ef60b2718c0878242d7615070aa38799c147609b10fb8856843d421da12ac19d234146e1d050e718bc0c3d3614f3049587be4170a1dd13d419d20aab071d9d05ce85e743fba17dd3a46828dc3a0a1ce3178187a6c29e6154b0495857e45f420a250bec82e6416317a838fc985c94194a23b10aeb8209418b217a30b69853a43da621270a7c5d20e3dce15090ece85e4ce91a1d05051b8738c5e061e9b0acd853cc3de61e8b05e5824ac3ed609eb0bcd822ac3d121ef90afc825743cf20a7d04a687f2439da3f0104a95b40e173a2a610fc985d64167208250eba85b4c2baa377105c182ad2a2071d9d05ce87e4c2fba09630ade8be8412ba16d304f587b4c984214f3256082a0c7109720385ce87e4c39aa0ad53d7e85cf4112a0b59320185d62a80742310b9b5900e104a4218a201c5cdcf00709f521185600e187609fb0643823443db21d390fb25000e2a7a14f9060d827cc2c554ffd8b11912f46a0a171ab3fed27f473221cdb0fbd8f4d4e7f94bfd96f382532e7fb43fd1dfe9b1f4c19943fdab3e98332fbfb42fd0f58577f63f2616bb0edd85d6c13b60c2705b3826742b3a1fed1148527f613127c7d20be8c2b43eca70fd048482b244bc21cdb0fbd8f4d4eefa60ccbd7ec2e7439aa0ad50b9e85f745f421e7d367e50bf62a823ac2be7ed0724a6e95cfd8e7887822d9fb0c010bb88568415720a24b27ec300416b6153b04a085dc4c57a0a24b87ec7e4c2e7608bb176085d6c39b61fb30f338e8eaeefb0c0105ce87e4c12121e09065882b24156209410ace897842ee20c270e6d85d6c167615a706339b5d42d7615fb0a838764ced7a1e7d315e8554c1449417d864385a1c39b609db045d8249cb2e1567d86009f1f473227ff10e6d824ec11764dbd0484856049d121eb0be3ec332413923a2cb63ec7e4c149239913ff885aec6aa21cdb0ac985d6c11761dc70613824242b3a1e330f4685db2df7b63bd0e6d9e5341592166d048487cec157608db04ed8269c2cce5fa0b1dec22ec2b4e0c670484958f42b254dbd860082e743f2614db045d8569c18ce6d7504a0824242b26155d04999b632fd7b0c870b1387d941152169cbb5ec2e74f57a15930aae8558af57b6d752f868736c12120ac93ca654af63f4640c0b15ec300412121e093d0693634a97a1ea1055c552f6180215a10e78512f62c4609b31aea85c6ad17b0b9d0fc987ffc3ac60a8532069c0f42dba09dd0a698595c2b7e663d05f79b334d4795b3d8f0485cec2eb616bb0ba382b1c14921ff50bf685b32da7b0c010f838221c190e175b046d8736c16b616bb04d3822ec18ce09090f048564cdb1a09410ab882924ac7b0ab10ab1598f639f2743d391e85c4cd47b1537251ec27d4c161723d853f9833418ca6c3d0471999742a7d6c3da9ba930f62e0a1d6eba1ec78b4115a153f053f936948d5a0c9d132a854dae07b4ded063282594ffda6fdcbfeec2424b0ba1e08b7eec7e4c3ffe690d32ee85ab43d5a1f3f35d685dcc3d7e6ccd04f79d77411c6163f047887824cd6a16ccbaeed4dd4abbb17050f375977618020b9d0fff95b742ed208e9062785dcc440208cf04b39b33411b6170f050383012adbb1d9d0bc990174a2ba17730ab9888043cce09670ab382d9c2eb608db0e6d8276c2e7616fb050382e9c29b61ffb0edd824243c120c313d0696174f2ba173f040f98034fc1a09e304a9828fc12ba09eb0a79820ac2e361e2305418274c2fa6162f0fb78241429f214e905ec87c442e6d795db6669257411c61eeea4aed4dd42e0a781ca8aec7ffce4ba17bf3666857bcf39a1fff0471878fcccbb08f10f0485cec2eb617fb060389c12e4bb1f930eb9825cc2da61e670ab385d6c39b6173b0bbd8536c164e685d0f0456176821a3180b42ec7ffc2f9e705d86009e5c479824188a02ec76743f261fff2f8e95a7410ae17bf0eb9825cc1326) (ReplayFast.packedGroup 6 0x1d770bdb85ddc2f3a090523655ef2e100215090af085f842d1209970e8b8245c3b2e09050bf291b2cdaa6099535b45972e10021d9d30e58539439ca49cb860f873bce2a20a5eb0e5c2f5c839715d7051b9ca34186e09050bf291b2c132a7150a365c76742f264f8904a987b8cea161ef3044d8788c3d065048ae65c2e742aba6e4b2b798318c2ada494b0fb29cd2c2b265f0d36ba87e9c3c121cdb0bad826ec39f60bfb05838589c11ce169d2610821d417060b59327e5cd2ee41635a10b998c4d42ece1f67047385d6c11b61cdb0b5d8769c3e767fdd3505824229297088706438236c39b61f6706338d68498416e4b8fc98554cf57a0bb30ed987d94190e16870e6d8276c11760927048482b242d397c4ba0be87d94e1fa090905648978439b6444b8fbd82c9c8a15584bb3c59a12e3eca484b8f838321c2eb61cdb0a939942aff170b5b0f6d85d6c13b6177b2bc5c5c9cace5678b8600925cc19620ac9055882324b31615270b9385d6c13b61fdb0b9d87b6c3c125d0b04a05962e3f261fb30bd985dd2b3171f9334058554cf216508b35455862e18021fa706338599c2eb61cdb04ed82d6c18760abb04a08f0c411a16a8b9e60830043b261fa705338599c2eb616db04ed82d6c2a7616bb047d82aec12821e090bb89e834a97a0958a845c300414260c133d858250416b61f5b0bad8236c2e761d3b2e7e5ec2eca161cdb061d9742c3c12530b865d82aec2db609db27395742e18021fff2685c7a8494e5750b85a5874acdf11650b8fbd9142e18ce5672bc85c2e742fba0c633c059c82c6b421733189a85d9c3ece08e70bad8236c39b616bb0ed387cec63026a0b8f049e8341625720b860087e9c2cce175b04ed82d6c3b4e0abb04a0878243ee2177105895e02e3ffe71f30f1b5a02eafe6480b85ce87e4c2da656f30f338559c2aba175b0e6d87a9c5ff957f3860082e743f261fff05d9878dce3e6155d31de8736c187608d12cf9878243d42094105ad85d6c3d4e1fa72fd0567ce1576727304ed8599ae3e70c0136ba97c34f61a1cdb0f0482504187676f38f5082342ade70c010fc985b4c3cce09670ab385d6c11b61cdb0b9d82e9c29b6318130799b5d299e70b9d0fc9823d4fee66de337b9830ec17661cdb31de85574dae960f38f04975d416257f738fc98554cdee70c010fff9b78c3c6e1fdb061d85d6c39b60b5b0a838551c104e1da7045d8c60412821e09051287e443ee21da1048e85dd419860b1336ba525ce121271738b9d832ec1576175b0b6d8276c2a4e4e73847d8599cace70b9d1e609f2d43b2609590a7e85f7294e708d10f1b5c9ce3f260bb31e50589ce3ffe65e3048485cec3e7608bb065d85d6c11b61cdb0b6d82d6c29f617470a938799c2f761efb04c38231c154e09a70fb3830ec190e1627047d87d94118a65b32ed985c1412de70fd047a9b6cabb671f4f34e95b6ce2e0a0b6f1d99821bccc4565b38400876743ffe46b30f34825a42ad21d6905f387cdc3e1e084f05278553c1602085d1cbd87d3a8d6769d339599f78c3ffe711304b75cacee1fa08f53119876e4da26699332c987754a46650b30ae4922cc9e660bd7058885b3a91670c17058887b9aa1671f930ab685b4c104a175927698333a9e670b9d0f61857242d3a794d0b0887db43da659330f4985a8c2e666533066787b5c14862255055e8226418b1653385ce85b64170621c4ac99c5e4c3d36099b0acd853cc15e61ef30bd585e6c14d6089b04a9928cc10461d432560827543c2a1e34a519c7a0c3b865292a919d8b4c10dd6233840087674886614e50e7282b94183e0b5f0a6f9fd4a88677e533419940cab06762d90f115a0ce775e1e930bd185ebaa06742530ece87e4cefa6156d0b6987cccf72577d38ece85724f29a16110f699f3f42f3a257932a28911c29e617ab26e982bd43aee60cca6e9c20042a121e8336a985f8413aa5c491f385a74e3ffe080f0bcf859fc2f7e1edf387e823d4b5a660cca769c2e743d86156d0f649994c5c5a1ed8ad69c7e4c3b721daf0b179864c2e6d62d3840087674fbc67113387e9854c29ca1ce505728307c16be14df3fa9876e42e4a09cf264982c443fad7f538fc99554c10be6b530ab685b4c3e66536105419994c139d6b538ae49e5342c226d53054185ccc2d463b5d0f495b54e3c461e35177c87c6aaaa7096d0ae49e53416aa0b350f6993084ff9216a321a45854e972672533f29d9d8415060c2f33298572416221d36b329c7e4c2ada1ec90b6987764104a1758b929c5e4cf8a61e532129c5bdcc1997c53b7c99e5343da664530bd18eebc3d256453a5f19f3f43d261fdd0acd87bcc11361e2305419308412c61ef535c45be4e3b3a1f930ab685b4c3e666b933dc9d95142f3a5bc2b5c9caf8c17ad4b938fc9876e42e4a6d130eea9a64ccb267e9305eb85b3cc326152eb2c9c7e4c135e0c2f30c9874dad3271f930fe785abc126e6193841282c4457a97e93b0499324c3d92169d3ca687db43da64ac12949853cc2e361e9b35108208aa5271d9d0bc9827ac2f36095b108c8257299271f930ae4856b42ada16d30f99820942eb20ccf0bd18ee743bb1609385ce87e4c3fba0ba30f4185f74b62615c90ad6855b4660e2f84ad89c7b24f29a631326108303412c563138f618290c162216d91dd85b44e8a2615c91a48830dc15221ed6a289c7e4c2ada096d0b69820943e5d71138fc987ffc137e1dbf0e7b87c7c2abe42130edc82abc2f9e1e37041282c4411a216d30ae4874e42a661dd8a109c76743f261fff29f187a6c2b3614f30f79827ac11361e230b1195f8c2f3a1e8332a282f7c2f9e1f33054885b4c3ada15c8abf1c7e4c3ffe7cfd1a9087b4c52220aaea5f1c568c17467cfca9f1c7a4c2d260ba3345e5f78e11ea70fd36f1c7ffc39ea0bdf3560878dacbc715090ece87ffc18620cb1056482ac411924aa304df876fc10ae1cf7042787c7c2abe17bf04b785c142f461e930f4d8266c2b361d9b0a7982bcc3de609f3047987a2c159609cb05e5825ac3ed61eeb04f585e6c1296)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc1f2bed8297cecd61ceebc83d7f6cf8555907849b9c41c920f14f90aeb5c41e105614f30bcd82f5c7ba97e078fc9827242e8a29550b4e5d81ef8fa7c4aab03c7ffc2f7e497306588232418021fff281d9ec2c2a4e175b0fed85cec9a161e08a603c20043b3a70c11926825742f321f99050c98302900f1fff047a9dfec2f7e497306588332490964cf30fb25dfeef8fa417d3e2587d94e1fa540304845afee3f2656fb0664827243a8a1745048485cec1176175b0e6d8799c2c4e59fb0b695e7ee3ffe17ceacfdc7ffc2f9e1fed0b4e5c7ee2e0a53e2a8fdc20042a1209d105e8874043b6e17053d8a5dbeeaae20b9cab7dd1f6cd37642fb3d7dc77343f9a173eb57dc2b5439aa173d044a54bee2f220b11046850beea6f66cfb347d87d92d9f70c87213d8736c196208bb0484513ee2f2609531e7c8d81ad1f76f7b293d832c41212517b387e827d43f9a1736b7bdc7e4c3ffe16d336bd832c4121208bb0e6d8589c92d663bab9bdd3ff42f25537b8f3392fd42eb61f712ebdc5cec3c116d7b8fc9985ec3c12173b045d85d6c39b61e670b1385b4c92d6517b8fff98eeac2f70c010fff87dc412820b5b0bad85cec184e090905648c8d4c7755a7b864c89e02d4f71fcd0b3f529ee3f9a179eb93dc7f3418fd527b8fc982eccd8f5427b860087c1c77020c86b63dc30043f267fbb0f0485cec1176175b0e6d82d6c158e0c8704a087d943f6636f8bfddc30043ffe1f7104a082d6c99ea175b21dd85cec184e174d048482b242d3a63bb8fe685efa87770c010fc999cec2eb6173b0f83878243eca1f710fd9972ec128169bb860082e743f264a3b2ecd938ecd2765d3b205d9e2ec2aa61fe30ec98564c167a17dd369e855f43eca1fb32e5d825043ee276b4ae5dc7d6c15b64cf5046d85b6c2d8e1f47151a5e2ee173a556b299d8764c2b260b3d2ec685f7281770c010fd38599c2eb609db05ad82aec7b01673b860082d6c2e8e0ac704a087fd43ee21ecca99dc2e741826720b389d85f72ba771527059385c9c2eb61cdb04ed85cec13761edb31c65a4ee3ffe1dcd0f1f5c4ee18c6734b0ac9584ee3f2608bb2f868736c17663890a71dc2b2492e5763b85ce87e4c17661fb32f868764c2afa09cca51ddf12cbb361f932e659aa6c1802556b0ab6990ecd5d609f53bed590ee173a1e0935359e5d42e75683b9d868767290771df30f418e9d2a0770c0104a09a7d4ff157fdbb57583002bfb71dcd0e9f5bf6e3b9a1d1ea7edc30ac29f177db8ee6828daafb71dcd052f59f6e3b9a1776a3edc2e743f2662732c259f66c3b720bb90f52824942e4a0ca53e259766cb99676db0fd38319c2cce175b0e6d8276c2a4e0abb0bee824242b7a0ac93ca68554cb2b576db84fa830042a120b9d11d887b5c3dce14d705eb89184ff1609410510822648ab6655b0bee95bcc2a4e1d270593855b42eb608db0e6d85a742e76177b05d3826ec470e1f6d04848782418b21dc506189e834136214e933788575c2d4616b50a7c820ac29e6090b0f4585e2c8f35655b8ade9196a8ab76e4b0bf197632b2b7465b0fd38299c2cce175b0b6d8276c13ea0b5b0a93823ec15761ed7332ddc1743c11465b860085424f7366a6b04d8827d415ae1ee70a6b82f5c48c21ffd3fc5916ac3b2609410b6d8758c14260a21065d8775c1212750b056487bcc2d3a16b50e858562c10961f6d23cdc7644d4917b9b8658824242e760cbb0bad85b6c2a4e08fb2b395f66ead365d9b8658925cadb370b9d0fc98554cdc9617e30fd985ecc104a794d0ec9825b42afa15d504fa855443ee95e9b85ce8284c3b261d7d0b0255a6e3f267c4b047a9732ca5366a9b8aa99b92c2fc66fbca94dd5aacd4d609b137d582004c6360c81052b8555c2a020b990fc987ff48b5616db065d856ec2e0e0a8705338759c12121f653fc58764c2da608c53d068284c3da60a250bec82bd4f795631b8ece85e4cc4361d23059185c8c48c21ffd22d585b6c197615bb05438299c12121f653fc58764c159208c53d068284c16de169d0e9f85fbc3eda09050f7c8593416561df30a755886e18025c1b0bb898daab837556b0f69855b4c836541b84fa824dac83769d50a8485e4ca7d615850ec282e1411de17af048287ff48b5616db065d8299c121256eb0ec9830c42d461d630bbc918ac3df153eb8400830043b3a76eb0a72873942dca1cef20b587dc412820b5b0bad85cec3f4e0b55048495bac13560c310b5182bcc16d61f0cbb75c2e64cdd556eb9b7082e72cdd70c01057a827d485d66aeb8fb8877b41282169d163082d6a85d70c0138b5828842b421ffd22d59e3ac2db608c519aa5e3ae48c21ffd04ac916ac2d3a177b0fbd85b6c3eda175b0e6d832ec2b761707054387f1c16b60c3b048487d94144a17d920e558dae1282436b85ad87b6c2eb609db0bbd87e9caf15556b8fc99202c2da60ab10f3391ad41211496b8ab68c8d2e2d70c0104a089ee439e1416b84008767429ca1ce5052f9d9ae2f260b5538a887aacff9216b31a825a9ae18021f930f0485cec1176175b0e6d82d6c3bb615070f338321c2c4e09410b6987d942ada169d062a831d42f423d9504cc82892bf570c5510555beae10021d9d0f34825a43ad26bab04d89c5cc3c116bab8ffe916ac2db60cbb05438299c12121e090fb28764c186217f938d582c3a8b570c01056d823ec12821e9904ac5c6ae14ce1d9305c98758c2d46150f3f5a824149056092aab55c200418021d9d05ce87e4c2fba56f30a938749c164e17270f69855b42eb608db0e6d8276c3fb6173b0b7d87c1c3b8e0c270fd3877ec3a0e0ba704dd873ec3db609090f0487d942d3a7a0d04a0830c4119209b10f5085dc4118a1f6d3378821d4144208d1051285a8c2c660af5367e85f6416b20bd905cc853a4f8567a2b04b4875a4161e150f048287de415f2462b9958820aaf45708010ece824dce05614e50e728325c2cee49cabe15c76742f261d23059185c8c2fde0b6f0e9f85934120a1f6b2415cdc2c3ef1702b8a8487674f79665cb0544943d43b6e) (ReplayFast.packedGroup 6 0x45ab0bee5eedeffe239910e6d822ec12124e8925b858edef8ce7e37047a8e64439b614db049d822ec3ef609090f04826c4a26e1e733a9b9dadc89e20a490b5d85d6c3e0e5dfd0fb25dadea96e7ab70fb28eff4550d7ab7a1f09a5d4f5f609370e9b87f5c3dce14d7056b977f414927fdd0ee49f7f2a96f0c010edc82494194a1eb1210b85f04ea6e633721f08275c3dae17a30fe698a9c18b21e930eeb830643d3669750a79828dc125653378e71857e2c66f1f651dfe8a354430e09d72b1b87b5aea6f0ba50e94829242d7635510bad87f6c511671378e7a830daa26f1cf5051f9cf9c2e6d7e37b11b9b8dabc6f09f514455b8de181a162f37ab85cdaac6f0a490b5d85d6c2e761f070484878243eca62a72e53588de3ce60c0d25eb5f0de2f9a0a5eae1bc250c2d2a17b4a61bc20043b3a17930a7287394183e0b5f05aa9ff243d5615ab0ed5853cc3de609f30bcd8226c3b362f5aabebc592c19562016a3ebc254c130615a317c25af5ed4ce0800a5ebc20043b3a179325b39ab5c2cba1e5d0a918748c16461557353d8224c3d36099b0ecd853cc15e609f3047982dac3b561d3739f3820fc2fca1f0d05aa853542a420b4104c05ab5e10021d9d3d739e35c3cd209690ab4875a417ce1f0f052782c0410ba1fcd1cbd5e35ea82e1db905dc824942e4a4c172bab929ec17ae09f5358b5bd5e13ea5be105a292242aeaf50570bc694dec3f9a0c01332b8575ce7ce6b172f7385d6c3fb6173b0bbd85bec3b8e0c27048487824d54e0b710fb88292413761cdb0a6d825042b8217c10567878bc168a3c01062c5995e2f461e930f4d8266c29e60af304b58252c18560b6b358b85fd4bdce175b0b1d85cec12120c310f5887c3429f21541060a857a2a0af7afb2fcb9f65c15ea6b16afcbc76742f2615030e818208c1136156f0f7985e8c620d6b978bc987a4c2d2645a10ad190e5e2ec624f8becbdac5cc28e15090bd195a5c3d260c310b9887a6c3b3609090a79827cc2e761e8b04f58282c3b56175b2b8b85aec460d56978bd187a4c3d36099b0ecd853cc15e609f3047982f2c1256096b04f5830ac16d60a0b0ed5853e42ef209792b8b9825c2bbe17f50bf287c32c12f0801175a8738c2e820981278bc7884124215f8ab8bc20042c0215010ecb879845d696b179cc88736c29b6093b045d82424186255170f738305cd82e1616aa8bc20043b3a1eb10aa09085c2f461e930f4d8266c3b3614f30579827cc11e6096b04a5830ac16d61dab04c0853e42bd2093d16e282d542b2a17f4a10bc2b3c2bae1e2f360bd3e84b7c14c178fe69d05e5cbe086eaa0bc20043b3a17933f739b79cf5f672150a728739416be0a5f05aa88d8c3d561dab0f11853cc13e6179b0ecd87a4c2d2609d316bd5cf9e3bea399132648b9547e627b4caef3c260cf9f96de7b4ba820043b3a5ee70bad85cec12120c3120f3853942dca086f0fe69928a83cf1fcd30665fb9e94f676e6af73c5aec10f664e705245db9e17ae09f5172a830c4d7857ae7865285c143a0a3b330bd7821bccece1cdb04dd829ec73220a4932739ebecd84564e785ce82dc42fda1e092d9e85cec2eb6174705638769c3fea0acd047e87ed4195226a1245359d9e11761e093ef29ebec11e20baea5b3c20042a120a810b40827442ba20bd1054485bdc3bee1d010fe69659c194a51faacb3dec542e4a1db70bd187a4c67167340a0b3c2fd4ffea2e5532648736c29b608bb144590f843fb63bfd18285a99edb420b78a533c2e743ef60b271cfd969ecce817c678f7a8e64439b614db045d8561c108e0b270bd3824243c127fa735d393a9aa0cf0bcd11b15819e29c640678a8c859f2ff4f0c010b58913c412820a490ed085aec39aa175b0b4690c82d74f0c0134ba89dec14927fdd0594874a42ae23bfd04ce82504184e0a270ae087f046162175b046d8a47439aa1d1304a3822d45b620a75106353a9e180258cd060082e7412821da1357d56a9e2f460a6eb553c7e4c2eda2b9ab953c75c43b8a2bd8b153c75c43e322c0705245729e18020a490b5d87aec2eb608db0b1d874ec3d6215810e785229e178a1512b853c7f14103a1f650b4e950343f255f278b77833143e5d4f2784c485924d7f60a730b39879cc114a16a504d29201cac0e4627040785e7c2cfe0c7f0fa787d5c3dbe0c0128229389cf8fa417d120687d94e1fa09090f04832c412821f713d7d5389e13ea1736bb13c2e743a7a0abd0aac5189eec0e5e872a0d9c89c6e0a5dc6b913c2004150216810efb893043b6e179b042d853cc3de6082b0ef587674173a252739a085a8c3c7a095d0ade85f74af8e0909065883324b99557c78b9d87cec11760abb0bad8236c39b609db0f3387d9c2c4e166722e35771ea08e7ec7298582422eb8f324d26038b4445d6945c785ce87e4cadd615930bee9f81c6b42613b261085b4afd8f150905ce85e4c18620cb105648332411925ccb0bee856f4948e54c705c285ebc998e16a32b759862c17ad4cc78bbc827d4e20d54c7860085e4c3f264a4704a985e6c3f36085b0a7982bcc3de6082b0b8d82c6c2de617cb0ef59851c828e16a318f095bac39b61fa705838321c11ce794d0bad87d942aa6173305ad990ec150609410b5a8288c2ee21f430bec82892c28f09f50aeb5051e10021d9d0a7c85de43cd233e70e7c9f41c12ba1ee904c082884a0754a478ece85e4c3ffe1523059185c8c16de5fdb0bbc828ac3c561ef30ef985bac2ed6170d0f8685f9410d9504785ce87e4ca6f66cfb25c3832c415920cc92e6585f7418266fbd0aa99ff6cc8754b878fc9824242e7608bb055d85d6c39b609db0bed8291c2a8e0ac70b138599c6f361f653f43855b42da6763b0fb89b66afd0f496b3ca657a1e18021f930a938749c164e17272e9d85d6c11b61cdb04ed85cec2df61f07061387e9c3bf61d0705d3873ec3db609090f04830c419620ac9066482324136209410b4e9e5343eca17710f5087db43f6609f5337885a8c2c660875367e82d6417b214e93c839641afa0f08010ece8539439ca))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ee119c38558416b61f5b0a6d85d6c11b61cdb0fed8309c18f60b870ea3826ec2c8e15671100827d4c13d509f9e609d5bac13f731f0aea8294486de1cd12459829243f8a081d065482dd42aea0b4d066182952e63f1f11347754c7ec03e1f5705429fdbc13ea4d1eb68fd3c9cc46d4d1f8bc987e4cdcc21fcd05289f28415a215530f6982d143fb6083b38b08abec2eb608db0ee285aec3df609470e8b9488414921e9d245987db43bda1d9717818738c3d36099b0a7982bcc2f36095b05358254c13661dc325608f98486a20996b00fc5a14c89a09f5177d82b4410a22f4cbbf7c7e4c2da6238705a287f14df5e0a48b5f7c7cccfc5d4bef8634963bcd3de45ef0ae685954150a08ad3ef288804a05e1ee6b2f7d91345ca545ef8b2a82a14edde49eeb4f7c31e4182d49ef8f73859e4fdde1f570bb99abbafddf17132817888049e4e7e36bb77c7b9c2cf27f6f357787d5c185a7de4b577c7b9c2cf2626eb977c2e74ffee160304de85b52f9df338705ad8536c2eb61cdb0613826ec2ace220121b7563be2dc21ee6b477c294439a148ef84a185a543b6950efb01782422c1df1e853bbb503be9e4e7c66bfb7d40bc44015f6f8ece8788c698a171b04ca8e6c2cedf1cdb0a6d9cdbaf6df6ef704ce56dbe148e15470aea82dd2e6df0c0104b087d841281436f84fa9f5be133a1fed040e99abc1491756f8ec9965bc1725656f8ec9905bc1725796f855894bdab2df0b9d0fc987f8c18264076a8b7c536c4e76444aa0b7c2e743f261663053185f742fc616d2ab37c20042fca36410b1a5e9be47ea33873537c960488954a6fb1378ce1c13ea23f4b137d112c39b63580be37c5c6c113614f30f79827ac3e964c06b237c7e4c90961f650ba285b4c3cce582f0ab3541be2f820940b037dbedc12b1406f84ae87a0c7cc15faf8af988022df5f0c0105889600c11a21de91d7d51ebe2f261d430b598764412514baf8482821bae75f0899064c99edac75f1f0d0af88d5ec16d55daf860087824121209b106189e8349b1a0a5f2bed856843dc61e4d04ac87dac11f614f30b6d875ac14ce1f0d0b5182e4acd5f263b0fc951abe3f2628d53dd085b4c2ada17450ace87d94184e1e270bad85b6c2a0e0a3b1c6a82892c95f4231172a512be3b72090f0b078f4d42dae1d4505889aa8c3ef540af8fc9829243d621dbb04ed82d9c2da60a63053682632f65f1ec30fbd8229c45a94b2f84dd82fec14921fc5042885ae2fa5f1e830a74854f2da5f1fa70b3385d6c13b60b5b0b5d82aecc719592fa9bd88802d25f0b9d0fbd82c9cce820c58b097d91342a2208d0bf17d773c3f8a2386b717d913411a14e2f91c387f141491562f8e6d9773acc5f17730fb7518be103a0c511a128bb042ae209090600827d4133a3b050f13825042db615c1051d85342c85f0af5061b510be2d7609bb2c17c5d6c39b6177b0fd397f3aa05f09f514cb580be89e20ab105245ff3e3ef65fcf8593959cadf9f1fb90b3c8275aef9f1dc5395387d943c1230d1064356f3e10021d9d04b4855a44a0d53cfb8b99a73c3c1143cf8a6d89ceafb9f1dc504025773e3f2609bb0b138559c149227650b4e5173e2eb61fa6bce7c7674959e1d78b4e7c75c47fa27fb4b8e7d333c2b721db904db8535c15e25acf279398edc2e2666cf84fa9e4c28d9f1dc531539ca9ab59f220104fa97a82959f1e3d0bbc5cb3e3b3a17930b4987a4c107a232704598208a999f0af10ece9dd3c18e617650bb988804a1ea080f29bd85e742eee671532a298dd44af243150b495dd3ec89e474f3d278203a8e9f6b4f35278f754b49d6b4f8bf287674c41e50f527939c5cc2ce63dd50f0485e6c3f36085b0a7982bcc3de61d6b0e75854ac11d61deb369a825742d4645b516e0829243ae20b710bdb90ad42eed7a4f8f399693ec41e50f4b527c76742f361f9b042d853cc15e61ef30f55854ac3bd60b5522da82572c89f1d9d0bce87f74fdee570f334797a3cdf1e0c152fc799c54101d5f8f857895e3adf1f0af1060a9f03caf1f7c950f418788c2e361f1b0a7982bcc2f560a6b0b5a82754146a15ad0b5b831e448c24f270b4e82074149216bb04dd85d6c39b6173b0bbd8536c164e665aaf47c7e8495ee089b0f79856acb5ed668f8f398f754101e179b062d82bc429e609f30635875ac10d64c8f0b708535a991f0c153c478736c63c216a30f865e23e137616273e4a87a0c2d6a09d5051a856b42d6e169d063c820749e4e0a48ab87c2e74c7ee4c0f0e6d87dec164e0c670bee9a43c3ce61d250b528f754101e1f9b1e608764c15e61d630509854accb69690fa907830542f265c0f0eb582dac29e60af3055587dac13d6179b04d587c6c16aa1623186096624a22a24c0a907d083cc41f0c790b5b5083eace67c0fbd8a8203ab81f67152d3b8203a981f09bb0b138559c4bc2099d0ad69bbdc3aee1e830f0a82c343ad63c3505b55ffde18020b9d0a6d87dec108e0b270bee8b6b410060ad50fca873f4128208210f2c58fde3f42273b0a6d8ec1439b609bb0ab389784ddee0c150ebb9b9dc53f169f78a7987bcc13e609eb044d876acb0657ef7847a82bc49ded6ef7a0bb87e4a9def5cf70e7a875dc29ae46f78b3c9ebde9e4e73e6ad7bc53543fca7c94a57bc788c3d067c94a97bc29242ae20940a17bc7e5412817cf7bebb9dddab9ef0c010e7a8535c3aee1f6104b089dec128214db10688736c7cca0a48a87bc5e4c3ffe1e4d0526832cc2bd96f778471826543c9977779fc6896349aee09090f048736c1376162712f08267415920b2905245f5de18020b610e70825029aef0b270633989daaaef1f930a9382c9c2eb61cdb0613826ec2ace25e104ce905de12da1e6d180882922dcef1e731eea8203c2f361e850a79875acb4ef0b0d0f86856b42d463110a93bcc0247ce9627785ce991dcbfea0b93056a85b5411fa16bd0bee591de4eea0b9ca23bc76742d261e9304718fc2290ef0b9d0fc98284c102640778bee8318c2da55fb78e9897c82df6f0c0105ce85a64153267b7a66685f728f6f) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17730456945bc9096442f21b5a5004aefdad418600831043fc2081104ab85d5c11ae1773045699ffb8a83162d2225615063d062bb8fca0c58b4e969b9419dfc855d3b28374b5059f6650616aa1d9d0b4a825743d06797f0f5a8208ba2830c0139d782e73c2831f930fc282114188a0897053b82a3c3c3e1e9f05cf85f5c14d21679632085dcc2d0a1f6504569212b8c831f9f0f3990f95b481ba4184be83013b483080120bf85f9416aa1521040082bc5988217415120b890758821d2ed120c76e5f88282418f419779bf883179329b08214cf9fa1da31f276b10768821ecee620c20043cc2220d04c06d106180209f5052882b443fb6083b0bad8236c16b615fb0f7d822e59f02c841844c82503108320090530823cc2de660bf0a7987bcc3fca4b3f0b05831ac3f569f8184ea9e5fbdf031ec33b138210b9f031de90a8887b63ef037eff0adc876e43d4a09a5049285c94194a0c69794082d942ae6177305b9bce04c2fe1f9ef9c0c2bc52702517ee9c0c74b4a1dd9381860087e4d1b0217d10fe887e242bee1ff70b6985b843cce46b50604636062dc2ea815cc0b9604c2fe08d6f2c0d22fc82fe1e7f20b883275b301b981b0bf829fbb3031f930b698799c12ce156705b385d6c11b61cdb04ed87f6c2e76177b0e9d876ec3c123d35245f87aac1356417f0a7982bcc13be1daf0b17998bc3d160b8b29bd9ff74b7fe1cf1297d82923d503617f0f5f6aa067f0a1fdae540c8804f1fe1566f940c2a142d6a98815a4064a0616b61f5b0a6d85d6c11b61cdb0fed8751c137616470e688575416225c2127176d2071c0217e50a6a905fc11ae1ebf0fcf85cdc181e16e134e4662062e2608ad0600b02042c821e410be887f442bee1ff75040d97fc39adc0818600a50056e020c41052087f84102209570bab8279dee0316e133ff6dc06173a1f937980857743bba08d3059b9802413ea1fa7063385d6c39b60b5b19c389a03e6039e0171808787d52020836f180f640413ae1ed70a9b85f5c2dae727f22259212c86d6442f04ea8736c2f561fab0be38589c29e61ef30f5585bccc9be62beec80c7e4d12021cd35480c27d51c026cb0c480f4404151e484b7a0074407c202626ec880c589c86dde101860082e7416d23d352257827d4faea1f7acf00f38056c0216e10b6b738062dc20836c700c5f94fcfe14d4db00e280413ae1ed70a9b85f5ce4fe09d50bd587eac29e61ef30f5585bccc9be70fec500c2e743f26338705ad8536c2eb61cdb0f838309c1376f40121b785c0c3e060c830f57a4004105df4018fc987e14108a1f64ca00c7e4c155a16ad0fcb87e3c12be0cbf0b5f858dc2d3a0c270b1385d6c39b60b5b19c39112b200309fb25978751416221dd8c000c27c4dbfe15f0afffc30043c12090925069e5baafff33873eaf59ffe11a2391122255effe3e327dceadffc54243b9208510f44823442e620bad0b0887d22bbff16e13baf5b7fe100215090b18824c44c3165ff8b709c5cc2c1179ffa8b790dac885e777ea4ffc7f8c17da0ccca8ffc536c506a74bea0ffca7a413017eff840087674b07e5cff1eea85e6c10b614f30f7987aac3bd614d5046a87f94c5ff0815217fc25743b2a0980ae7fdd77c917d6cff8fc982ab42d5a09ad0f4e923fc12e978ff8e6d940bcd1ff14db19c3523fe58c21546b87fd45bc39b609bb064385f1c2c4e62bf345f90daaeeff484b2bbfc736c2f8e1627315f5edfe2fca1d9d0bc982d54f2fe095d04ca85ef4146e08230ef6858b41306444b04a98736cd7dd797f8a8487a0c5f023e6105a487842a2ff173730bfd22fc82ff5edf0ece5f9fe100215090f55876ac29e609f3047987a2c151609f10af88a9d46c31727f8400876742f260af10456945bc39b609bb064385f1c2c4e1567315f82d6c3eb61edb0bad8236c13b6177b0fd382e9c2e4e17e51e60853543b260b930f55826ac3ac643a10b51965bc29e60af30eeb828dc11e6092b04f585e6c14d6081b0f2d91afc13024ebf04ae856f416261f3304a98575c130652bca75fc20043d063e610660854f28d7f1d9d0b38857e418321519052c9f4bc12b962bf860089cecf47e4f270f0492834a5ed74bf85ad87b6c2eb609db0fd385c9cdbbd68bf8fd0922fe2fca14d4b85fc7e9c2e4e509eb05fc767411e616f30af9853cc3de61df30b8d87a6c10b617eb0b4994b7c12b94b3f8ece85e4c2f3a493f0a7987aac2e361e9b0f4987a8c107a163d0411853543a8633271004524fe11e620093b1f856ac3b561ef304f98226c3b3672cebb1fc200429aa08d50b0a8eb52f47f08ad38b9568fe3b3a08f30e79857cc29e60af30ef9831ac3cd617eb2fef530fe10021d9d0a6a823543fca081527af560fe9c3209830bc985bccd07678e90f798790c8a895fdfa477901badfbf0c010b709e114115a516f22179212ce2e6436b27938782439b60a490be38589c2ae2739eb6efc54b47982656ebaefc76742f261eab0ad59ff2429e61ef304f585e6c113661df8f1187a0c13064248af6fc7aac2b561dab0a7987bcc13e609eb0bcd8226c3b36169337af94b7e3b3a179305de82d8cb58a0822b66fc767429aa0b55043e9217ac9bf080110048535411aa1fe5040a8ece4130150df84009ae5cad2e1e9b0f988a1c2debf72cf04ae53d7e3d2a575ebbafd3c9cc76d575f8b4a88902cebf615f32269097c10a21fc504689757c39b61f7b05939f57ed0be5a5eaeafc29ec17f60c870ab39fe7c3eca0b5b0f6d82b64d2bf175b04ed85dec2e4e7970b0afd913484be0a490ea282c4411a217912d2f8736cdf5e08ad21b55697e180214db0fbd82c9c12821de93cb85097e173a16bb04dd85d6c39b6177b05938f304f2e2095905f48c68ad0bf3cc116d15217e3b3a200904aa857cc90761e34bfcfc3004efde08250fb28751414920851040e832a411a2612f0e6c8d9c2e73f4a0d04a054e7e100215090fff87c0411020c8104f0857842fc216890af385f9c2e2e0a970bcb8215c2cae1d5725f7856e43b7209a50492832942c2e0c170f73829a4a63e) (ReplayFast.packedGroup 6 0x1fa1684885e7c2ee6168561a08802414c208f30e7985bcc2be614f3057987bcc3be6160b0f55831ac2e3615cb058d87eac2fd6b4910bf282d5468721e83051185d0d3f01b4918bf28767416aad89104ae87a0c14461f430f5a9e5fbb12309957ca08747bd1231e230b1187a0c6a4216cf33af854bba1231d9d0b89879cd2e2220090442823cc2be614f30ef985c6c3d3617eb0f118588c2d261e8312b165c470e22e7118b8285ebb4e2309f5132a71c46506a2200c388c76753a2214f30495827acafae09f3064d8788c2c461e830b218a4e412ba09f50a9782ef43f7a3c970b7c823bb3a230c4b0f958805b5a2308010edc87a94134a0ca50a9785b3dfc220a850b70b0d042f5e179f35e185f942f461f310f4987a6c3b3614f304f9823cc3b56098105aa8548429a9fe11e90887e8440120a61047985bcc2be614f30f79877cc2c161eab063585c6c3d361fab0bf587845e422179f0b4985f94d9be994104ea7c8462ee6168533af74847282216850bcf85f9429aa1eab04d5876ac29e60af304f985eac3c160a6b05458766d802215f0ca08c5f9429aa1eab04d5876ac29e60af304f985eac3c160a6b05458766c2be2c0110bcfa40462ee6675f45f08ce1b80231e930a868768c2a62efe10f088b283dfc308010ece87ffc987e1eab0ed5853cc13e608f30b3587bac13d60a8b04c08257413e21fb10e90827b4b86d8be184fa829452501b3e1840085425edc21ed104e8857443ba20bd10ef3822dc10ee1e77047b87bdc17ee1e010e8082c2415e20c690542b67838bc33dd50bcdbe78629e6b9e18f55922fbb3c31d9d0a6b859e42dc2c34138e78203c3c5a1e7352e085ddc2fca14d505aa87984132a1ff30405853cc15e609eb05b5a6f03edc3f7810fd0b8505f5c2e6e18b3c88dd34dc3080105aaa4584daa5fae1f3b08735c2a6e0b370b1b8279c106e16d75c7085cdc3ce6a5c17230a738490b21e8304c19f3f5b9c317050aeb673861002172506528575c2fca17a305aa87a4c2a42099b662082bcc1682174127ed6e3862ee616855470831a58681a8e190048298411e616f30af9960fc29e61ef30ef9826944762160b0f55831ac2e361fab042d85fac3daed861212f8275447827b7ef3b0c300414d2b9610b20879042fa21fd10fc4857dc3fee0a85060485cec1176175b0e6d8799c187622013d1f8303c3ce6a5c10400827d415a20a510adb876e4b07e0bb70b8285f9416aaa2410a9085d041301b961d530831cc3ce609a52c1f88024150aa1610f4b8257cd39191618ea0854859881a161d6a0a79843f1e0cbf0b5fb0d043d7d9e61860082e74fbca08ad251ea9985ccc217690ba7a8303ccc3df4137ef69986173acba10eee98025e4c209f53ff89a5c42da1aa618542a298394c347d70bc962986181ae3a0f930c7f6c1876175b0e6d85aec117650eee130e71842fba0c99055cb71863cfa0958ce30c2fa4ec4e15d8d630c5d6c39b616db05ad822ec14764531048479186110a8840d230c22642f22692f04ac879f43d71d8618ece85e4c401208610530823cc39e616f30af9960fc29e60af30f79877cc3b72160b0f55831ac2e36150b0f358216c2fd699410ff28255412ba094304118260c186a0bd504a9968fc136a0aed04c872e8613ea2e5521188ed1c15a20c51200078e8618020b9d0578b8a8413ca1de50f4b8257c11be16df05c085d7439ba17e562d099b3b2b43171b04ea853cc2f55c5a1840085c4d4b820b550a90bca843b7209250b92832942e5e15cf50d08597ca1be0c6ed0d0c78b5fd4209f535187fa862ae622010f338259c2ace0b670bad8236c39b609db0fed85cec2d8e0ba73d97876ec3c121f1905b88544c14920ccd058885c742da1f2a1a49287a0c130655453e7e78a8610020c01746085c4d4b82ab210ff08204414220c4904ab85d5c3b021589046885f943fb6083b061d82d542eb608db0e6d832542a4215470f33878ec1176a7217050a6c84172de0a18bc987e4c132a4f8904faae5043aea1f6d0ff68590c2da616230f6988d8c12a61e250bb19cdeb4e4309250b928329536420b97286f8545b36431e2d7590c7ac41211ab21d160a008566418b218ef48544417b1b321840082e743f2617e505aa832542a42cc410aa0b2485384217030f818320c3aba08dd6290921643d060983261e9f3f38a430c010edc87abc105e90010e6d8536d90827b2ee490c2e743f2608a306518754dbc4272155f1085e343c5a09f565106f887b4420b3eef10e5884193a1e2d059f82655b44248590f41b4704a6e9962184fab28842f1a09956d10921643d0651eced10c24942e4a0ca5286f85dbb94430b3f3120877b4199a0a9d056385b1c2eb608db0fed8771c3eb62be30bb6670861802eec111008799c2ace0b670bad8736c13b61fdb0b1d85cec29b61dbb04a0bc084193a09090f0487a84d11a1eb0f810c30042da20ad105c887a84149208c906046008610021f93055685ab4135a17e505aa832542a42cc410aa085d05fb82ebc1064e878b572820a510657b470544819bc196e282573d7830c0104fa82a74184e16270bad8736c16b61547045d8250478621574fee0e17042d3a0c270b138789c2eb61cdb0b6d82d6c11760a3b0484978dc3c11a5c1baef8329482fd85c18f16858fdc38275df05aa8325413ea6cff0b218588c46c6d1c18b82874144ca9e1c18400824942e4a0ca520bf82d542a4250df0f377bb06e42a6d1f049285c94194a1e2d20bf820043b3a17e505aa8548598820b410ba095a5d0a82166f04ca8257413d614f30f4d8bc0c13ea3a54d160c3004173a0b690bb487da43f1e094f0ba787d7415ba7b2f0e6d826ec17f6156711009c8543b7244af0487829243f8a0851045c7a30618020b9d56a0b03042ed2094f0ba78233c115aa0c184fa8b38381831f936fa0b4d0429a64a3cefa0c7e4c3ea61e7f0bb9822b4c0121fa704338319c2cce175b046d8736c13b616bb0f1d82f1c190e1627055d928341212618b046487ac3a683c3410f5f99b3bc6830b410ba0853e38683))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89b0ed58788ca05e22012d9aa090553e1b9f1e0f896c846a0eaaf128f06a7c63aee1f2f0aef8bad4bd422009110082a14da3da1f18f288250383e335071053908c47e61bef18f498268c3b467cfcf778febc41739aef1863482a143c118ef1854787e3c129e174f0ac78243d39e20a850fdc9b423f5e39cf176788736c1006160316626abc612da159ce578c54243b3a0a4926c68592414421e89056289b0c2bf182f1eeb8903bbf9e316270ab3888044af59cf18ab3a93c3d9e3b5716cb8888043cce15670bad8736c3f0e0b2758b8693c64402d670e278c7e4c151e1f8f0ba79a8b3b1e316c30bba663c616b614db0bad8736c184e09bb13e06c3c65782099ce878c551c3a8e175b046d8309c12ce257affb8c2ae43f4a09b8efb8c567412da7ff0f7b8c27ac3bd617eb0a7987bcc3be61f0b0ac5857cd0001a7718fff8213c2abe32b4fdb8c3004173a08bb05bd87dec164e0c673fe79b5d43c1217dd05c987ee43d7a1e590ad087fe43b31bd718efe87b7bbae3176511008799c2ace175b0e6d87e1d1d61b5718afa955ddace2d9710e6d8211d62e185718fc9875cc12e616d2ecb8c536c760a1cdb04dd8559cddee25e0f8b8c3214ffb9b171860082e742daa0ad5048a8545485ee17dcff38c536c760a1cdb040e826edf56262cd0524639c63d1622870a798fc1bace309bb0b138559cf6de25e0e338c27d483718671e358a29c3f4e317930635829ac29e60af30bcd87c6c5cc18a718feba41c4173216e1563885734115a1e2d0f6f879cc3bfa2e5f261b874154e21ac718600b21c4a2de7a3f2425910bc39b61e090484830ec2f8e16272506940ec2ae21ea134468292390e31edf0efeb41c3e0e30bf532579059ba0e340ef368f641c7e7621e731eea87b7c2f361f9b052d853cc15e61df30f55831ac11d61d8b04168542416aa1755057e85f0c3f421e35051a82d242b5a1e8904fa9890553627a6ef9d8c5424105ab1b10f6fa46c43f4233870baa82d6c29b61eab04d585d6c39b614f305798309c13761e8b0fb58782c14d60b6b60d8959bc3d1215ad04fa90dbd53631e9d0b1687db543620a5ed8d8c22143bfa4c36c8d8c27d5a6a209ced0d8c2ec41499c1b18f1882eb41619feb191b18788b7d631ef54d58bdac575621cdb6758c211d1d6372ef1cfd7dac7cd620c00db58c5f8c2fb9d6b184c1876b41469e6b18bb082b841281c6b1863c8273b0d631cdb28b77eac6406a1f92dd58c589c408a8ab0cd58c536c760a1cdb0ff6a2ac6cd5e3990f958c31a4621a7cf6e958c309c2c4e175b0e6d85aec1176d380fe58c736d796309bb4880772c63ffe1f0f060fac5443e3dccb18400876743ffed63104728539439ca0ae50b7285a5c2cee09770f478307c2c3e1e5f0aaf85d7c39be09010b80853543d5609ab0ad5876ac29e60af30f79827cc2e161f6b0bcd8782c14d6089b05458766c7baae5310adc876e417721ea5065282cbc139e1fd7053482a15202215090bc987b7c2d261e933a0b827c42be2b53104a985d8c3ec609710e84878442a1a1634da98c5e4c130615d3051a794c62f2634c53fe48260c2c8609cf04a98fd042d6608b30597831342f720a5f0ef6b04c43fade1318634958bca2ddc13185348cd9413ea5b6f0bad87f6c184e1cd10b08858d42b5a1e2d054e758c610021d9d0fffaa0c42cd21e6904b4855a43ad21fe70f9b832dc3e1e088f0b4785e3c109e164f0ea782c0410ba2bb5056b829a4150ac5e14a1887d3c7666397ac618c3004173a8b21523082503286316e14218876e5d0621e0ec218fa0c43c1ef9e12de78260c4ba9e831f9088283b50631fff58a8856fc177e0c570e7b82bdc189e1f1f044f8757c3e7e1e3769e887a0c3fca14d50f55826ac29e60af30bd585e6c14d63dd57c28a97042b721db90bdf82abc2f9e08690b42b35447cc20a5167a874f463ffebb5168e8b1b442f7e08690b42a87450da216e16ae8a5d44ebbe14f30a6a85c6c8645d5d18fff876e4155e17cf212fac7443d5614f30f4582944dc5e0b11052487724175a3020d8e8fe7858ea1d1d18539859cc134ae550d0e8efb443d5614f30bd5b35437da31d9d0a6a82354987ec75105ea8275429e61fab0b8d87bcc10461deb1f5a71b474b8248bec368c7ffdeea21db904d283294155e17cf0434acb44c2fe17bed968c7e4c2d0accd104b9875cc2da61e670ab385d6c39b6177b0a6d82c9caffdccd18400876742f261fff5cf0853cc11e609eb050d85e6c12bac75104d582bcc14d60a5167a8824d42c6a09830ee18205412a6f55104c087ccc14428d515ba8857bc39b61dc511c373d462c2216e137177dd47f3c29750dba8c536c670e5a5ecba8c5e6c7baa75df63a8c535411aa08157aa86ed463ffe0a790be766d46e6deeb5185ad8536c2eb61cdb0613826ec86ddd351b22690a4415a20c5117a670d4610021e830ff282e8c16aa32050a9085d059881cd518b5a827531aa316e320337d54610021d9d0479827ac85fde5518400876742f2609532c1f85e6c10b614f30f7987aac3bd614d5317f8235362a315090bc982e6567c209850ec282e142f0a1f170fdb831dc191e0a1f0b8f82a7c2b3e170904448294d4ca1e651863c85b3b4ca30bd70534859e55a22d6915c2885e7c3ce609f57c28b7144150a16e1281788804da3e1e2d1edabb1442e0a1d051d2a77146110a48bf7628c76743d5615ab0ed5853cc3de609f304f58226c3b36095d160c8588bf0a31fe514fc6e1462ee616854ec88ce1c11c20b5b0a6d82b6c3db651ff0bad8736c2db609db0f43873ec2c8e08070b9385f94162a15d51e60853543afe1f7f0f5585ffc29e60bff0bd5877fc2bfe09ff0b5a8275413ea0b7f0bbf87bfc2dfe0aff0e7faf64412fe08ff0a7f855e42afdbd918baca2f8416b19d91e1a0922fc3d5615ab0ed5853cc3de609f30479827ac11360a8b744885a942b4a09f140c8854bc100209f505288a9d415a20981061d87ec439b6c5410e8f6064610021eab0ed5853cc13e608f304e582a2c13e23a45153a82603ad23) (ReplayFast.packedGroup 6 0x1fc11ac487a7390d3080157e4a01a413021fb10aca879343ed6a1a90475601a62a620a150f8698ebc66f21d6af7d4c271c2b8e175b0e6d830ed6f530ad10b68874442e225ce1060071ea6409a1fdac3d4e1f2440122ead04798da6429e620c90f4d87a4c3b3a179d18f474ea63baaf8a8c9d4c54243b3a17930ae185f4c3ab20a3904a98accc2c5209b3063e85c631b531cf558a87d6a618020941052a8cc0c2a3a0974d2d4c7c643b8a0c04c2d4c5a148a99f9a98e6887f6c1076175b046d8551c128e15750a8e87cd3635314fb0afdadb23235337710ec182ad3435314f3057987c2c13169d88df54c25b4199220e4cf54cce1c11c283296f9473aa614321798c754c59e42d0a7a6f1e6082c9c2e4e1cdb04ed8e6043db63386dd54c5d944402aa810e687aaa63da60a490b249d88315531f15065e832d365531685342574aa63a520a48c954c5c447c21e2a985f482f63455309eb0ef5853cc3de61f0b0ac58d5e339531f9105ba7b2a6670e97c8d654d55dc79827a6ec654c20043b3a35c50fcc85e6412ba1ec1053e87d5309531f110f5b7e2a639eaccb0dc54c7c441885d8a98b97829447b221cd10fed820ec2eb608db0b5d8551c3cce09470aba9bbdc3e69ff298ace89ded61e1df298fc982d6c29b6175b0e6d87f6c13761cfb0ab387344e63e171105ac82924965e081d0561994433653159d193c8309c3c4e175b0b6d85aec14769329856885b4417222988e194c5a15f051832986008309dda52175b0b508a283da530c270f1385d6c2db616bb051d873442e220a490fe28a9638a531f930bb9855cc16e608cf0f3f8a65c2da5a9298ab3b24a639b668fec494c2cfc2c5a6008d894c200418021d9d0b42be0a42b5e0a2f3d608736c29b61f7b0633980242ede162d0e98bbdc4167e15f157e487c2c151614f304f98286c3b562db505e187f0db85209810aa08285412821f55044c8265418b2095d0a748218c8005dc298600876741442159504a087d543bd20c15062c8257418321f190b3e8278c3fddf829b2f78333cf5821cdb7414c536c3ef60b273cb88f305a2820958e814c25b43cda0a490b6987f1465e23a71152c6ff263cce5ea10bad9f483df93168532f76bf2611e616f30a7987bcc3e16158b4ec465f262da20ad153e4c7e44536dc7c98b168df030f9308010a84bf7243d261e9b05cd8fde429e61df30a98878c411e61e8b0b45826043d123109111a7f7261002150904d18768c958220c91b4c8f5e45c123e491b8c7572629eabef10a7a971234b9317935f64bbdc43d2626470ad18254cb682085b052d853cc3de61df30f8585bcc3b168000d0e4c775439ea539f58a87fb278e2214dadf64c7a6c17363a070a79877cc155208f30b459dc836d930b59045c75b261802c14905ce79b26181a17a30f4987a6c1336159b0a7982bcc3de6090b0f458552c159609cb049585e6c12b6151b04558226db9921cf5042f773263ffee6e10e7a875dc16ee158f0acb82f7c18be0c3f04cb8777c2a3e1fdf053485b842a120af10542a0524532e4c41312088805c69217d953a487b4c3c8a6d4127708a43c29d21649279385bbcbe4e0c590f44878b4183220e7299b8577b4e93179304a98271416860c230a84876743ab215833fa08941c484a179d1a24858a48e81e349860082e743e5e0a513e5082b443da61fdb041d85d6c11b60b5b0b5d8291c2a8e15270fb3948842baa1e9d040e829242c9276210ba287f74e2c217dd0ee29f8c47d9a0940c8a4c7e14108a0c457120705262ed227a4c0a4c2bc43e5a8508df24c5e4c10a61e450ed6b29835c93e6e14284739263b76277b04ed82d9c4401d649a9cfaa924f5f6bef17c84b692413ea0af56884769263ffe0bdf0b7a878db54931fff71c4856fc177e0c570e7b82bdc189e089f0eaf87cfc3c7e0bcd2833bfac4c6ea17cf5f78a39c42c4682410f4d8766c6106164305ef853cc13e60aaf04798552c125609eb0ed585ee527121fff0f1b82e743ffe0a510f88821a415a27ac10fed8736c2eb608bb0bc385aec2bf6154778b8825bc2bdee6893ae382a1412121e092670826c595e21fc50ab88b3443d7217750ebe8295327131fa116da78e27db121fa13d7dafbc43d36159b34fb8766b3b133109293b7b6261802c989534485f443fa217890fc4857dc3fee1f7705e6bfac504820b770634bf3c439b608bb05047262618021fe1040883044172e0bcd2833bfac4142ebef10b1182a0c610616430f0b85ee413ce0a690568ac22410760ba51c8179a26150a4a66d344fea2461067afb5f787ea2618020b9d464487b9413ca15e50f0f8257c2e5e165f05e6bfac42b9e0a83412085ee418be0837053487c4414a221d9040eae5031913a48905c782f35fd6282410634a3bc3491321f5063487e4da1120845062282c7c3a5e50670b118590c2faeb089852889c0ba1131f934a8487d4c17ee15af059f82f34a0cefeb131ba828bd7de28e710b1182a0d04821e9b0b21830fc29e6154b049582cdcdcc20a513d6082b4439b61fdb041d824ec1176175b046d85aec3df60b9910f387fbc150aaef10484826c595e20989059487ac4133a0965459065427a01216370a9baf825a21185098542a0bc3f2131d9d0bc987a6c2b3614f30f79827ac2f36089b30ef8588ba2137afb5f788566c3de6089b0f11a0904186dbe0984008542539e2d9710e6d822eddde27afb5f7887a6c2b361d9b0a7987bcc13e608f304f58226c3b5616230b218275d041209d10ae88774417a21d01058482a14999d8209851ba102538120a8568386702618ca096505b282dcc2ae6220104b382d9c11b609db0efd876edf011840990048bad3f0130c01048487824ffba3d8b26c6825043b920b290aa08868ba0130c0105ce87e4dd7e283f10b8187c0c11060c830f57820bd20021cdb0a6d829445df61fdb0bad857ec2a8e58490b5c875d4174a0ba1168182503d7e31f93055685ab4195e0a9d06138789c179e175b0b6d82d6c7a8d83f18b2a9ebed7de21e9b0acd8766c29e61ef304f9823cc13d6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15590484a2ce62b42506ef99cc5d3dad91b33984ae8d48411c609950b3e87d54123230b8fe9cdcdbde831bd3991fb85563ba73ec195d1cb6863da7308ad5e346b4e71c72ae394f1cb4ea418be0c3f0ebb822b43a5a1e2d051f8577dd832da190f4dae8e429e6090b0aa582b2c1396179b04ad85b84150a62412620940bd99d2fbe962b4678e6a73e1cf504cb6b8e62fced3a90ac7638e618020b9d0eeab68e42ed21f5d056e822b42dc20a8579cc6e8e70eb2a358ed1cc2e65e4719a398fc9854743cda3af0e51cc2e7515521f34f91cc200418021d9d05ce87e4c3d86d5d90aee8755c17ee0b5d0a6e8754c115a1e2d0b7082a143cfe0b3f26d2a5f249882ec1972b49419c3fb6083b061d87a6c13361d9b0bad8236c39b614f30579827cc16b61d870aa38251c154e08a73d978242c2a960acb04e5827ac1436179b04ad8206c2a361dab0f01830642ab214e941ec826543caa159504ae826044e7215410b41825054e9208990ad760f663eaa0c15694c6f7663b3a1541050a87c543eaa0ab504ca82a0c4e72095ceaecc3004173ac9d90f72827942bca16e15a8c831447b2216d163d48f35393b30c0105ce87e4d91b297c93120940bc3fb6083b051d85d6c11b616db05ad8776c2d7614fb0a838761c2a8e15270a7385eec3df6090704a387d9c150e9469566c87a7564321fed040e85f742da60a490ba285c459eb21df10404832c46c9e1f6504a08a2ac1449acd985ce87e4c2a3a1e6d04b6ad1a42da60a490bac8309454b232f1148185fc42fba1d1146ac87d9391b3736f0ff882fc416b614db0bad8736c3fb60bbb0613826ec2acef7590628875441492cf5984b6afaa42b91f7598fc9873442e220a493a888d6534eb308ad0fab71d66115a080ec3acc2004182a1da30f4987a6c3b3614f304f9827ac11961dab465485e6451ea1f54d1acc20043d361d9b72ac853cc13e6098104f58232c3b568ca8c6acc81c43e89f5598fc987fb4103aeaa90b69795663b3a1e9b0ecd853cc13e609eb0465b3aa412b9e9598400854243f42ae590b44858042a0208ad0f1687d5c3b2e1e736d0c8766c13e60a0b05cc879835cb308ad5e34a99643ce60c0f0fcf87afc2cf24170d32cc3004173a1f934c2ca5e643dba09dd0b8187c0c110614d30e69857dc3aba08dd0e96878b42cf2a1c9054287f7db8b397c90fed820ec1876175b046d8736c16b61d870aa38261cf65ef5a90ac087e4417421f155a8c66166100215090ece827442ba20bd10f848203c3c5a17776ae4b68643d36099b0a7982bcc3ed61eeb04f582dacdeee50f704ae825545b899799860082e7567321769055b82a3c3f1e1f5d056e859e543920a850ac7bce667b727b2ed9ccc3004173a1f930f61a92642bba1f53046987fdc16ba14dd0ea9879fc3c5aec19059f8c934a0ceda190f4d8266c2cf2a1c90542853cc15e672152620830fc1216154b05658272c13d60a1b0bcd8256c1036151b0aaa875552f921fdb041d830ec2eb608db0e6d82d6c3b0e154704a382a9c114e7b2f0f01830642ab214e9694c89ce42d06a74905179bd842b5dd2998600876743d86095d0471859f42c8635210ad782944113229b7052a825042eea1de9041085475c9330c43055a6926610020c010ece82e7522321ee504f2857942aee1e1f04af8277c3c5aec190b2f8c935ab9250676d0c87a6c1336159b0b3ca8724150a14f3057987bcce42a0c5f04858552c159609cb0fb587bac13d60a1b0bcd8256c1296081b0a8d822ac2aaa1d555a8c829442e5ef51904ae8d48411c6167d049087865988217413480831bbea33c51953a46d46615a2b9417cd487f6c103a6168e28cc20042f2608530b418308c4e7216430ba09129413022c490e718788497f991198600ab86414ee167950e482a142a3ede19fa0087c1df0320a86d70cc3005143217d10fe8859e543920a8505bba9866181208bb0e6d830ed095216d0ed0cc5e4c3d261693223b8268c872d8a19ce0c87afd7831b2198fc987a743fda081d0b69829242e22bea948d46f0662cf20a853c98670671832ac18f60cee7a51031ac19c6d48777d90318c19e40cbd06618021f93055685ab43d3a167906138789df033175b0b6d82d6c1476e81985688fbec2da1c8198b3cb406310331d9d0af98da644ce9d0198b5a989049882502f0e96b2ba43fbab9e91926b37a43b461e930f4d853cc1216154b05658272c2f36095b7df4a36a599d1fbe98bec830543b461e9304cd8566c61060af30f79873d42a36089b53a487b4c2d064ee119028d2443b9e14e90b68875146c91cde985cea5f243fb6083b0bad8236c2d76152704d387d9d43d217dcdcf4c767411e615f30a79877cc2e361e9b0bf585a4c3d2634c7041e8cda343d30c150ed187a4c3d36099b0a7982bcc2f36081b7b74a3ba6150a2fb0fb74c5e4c3f2614e9139c82a0c2d0609530f9985b4c3cda1e9d040e8292412c64c20e574c78b519d2f2690f4dbf3a429e630830e7a8577c150ac568fe74c7a6c29e608f31926b33a439eab3e0e674c2a15c6918ce9cbe487f6c1076175b046d82d6c2d76087b0ec38551c29ce17bb04a3a51a51ad2b0e90a7987a6de4d1b0e98400876742f2608f30aa587dac3dd609eb050d85e6c649a095d43b49f3f4958209536eb48555416c616c50b3e824843a3187698bc987e4c3ffe08530f6985b4c3fda1e9d04b6ad1a4149208af0ee483094195208e304ca857b41362094ceeb4c5e4c3f264ac104a9b55a4a5258d699326bc9a460728568eab4c7db43e666510f2b4cbc0cd72e3a54e2b4de1043b3985698a84876742f26f2690f4d8266c2b3630830a7982bcc3de61d550f458552c159609cb04f585e6c12b60b6b04558226c12ba35210611be9a43d8a09c5066287a2412a63a550b98994e3f4d31509149c8e3e4107224250be48786527521da4f934c76742f2616930f4985e8c134626550a7187d8c74c5bc69ce8885e7c3c5a14f30f398747c13d63baf223b6d1a63f26151d6814651a618020c510fc8a9f241492094104b6afaa42b92) (ReplayFast.packedGroup 6 0x17dd7f62c7fb411860b74ef62c79b43f060cb4f762c2e752d8a17dd064c822e5fee217a56e3065b162f060be90aec69b1618020b9d6c22856e43b721ea50b92b8b143dca09e50af28787c12be08df0b6fb62a3c58b0c0105cebd31416d21769054787e3c3eba0add048785b85bf727ac0fa62c2e743f26e24577a285c0c3e06088306418734c3aba1eaf1e48820bd20021cdb0a6d8561c670e16d1041d8236c3df609470aec832d4116a1de9063687c53de8b93450b7082e75a68aa34505fb8567c16ba14dd0ad7828bcf5821cdb0a6d87dec114ef3450b8985dcd62524170f9a2c30043d86a644e9a2e45243f2593458fd0b0d15e289a345e75cb8513868b0b9d0fc985c4c2ee6c945045182a8c11a60bf70ad7905c440127ac10b42823cc39b614f30b038319c3e16a5a9449485dbcbf6e1feee4a2f0ca5df921ecef8a2c7e4d1a0a814548a4b85177f92220164ecbfca3028b0c0105ce87e4c3d8608d305ae853742b5e0a2f26209eb0439b614db0453a99163c069245044c825043bd20a850aac6691611e615f30a79877cc3d3617eb0f49946845bb1924585429ecbbc48b1f93055685ab4135a0cbf0b5f832bc179e1f1105ce8294439a21fdb041d85d6c11b615470a938251c16ea0cb506619bb83b08b1f9368c282ab42d5a09ad056987e3c2e3e095f065f85afc16a6ef850f4e8309c2eb60b5b19c3bd063df0b0c7306328259416ca17650bb987afc2dc28d05054e874b43c5a163f2833b68643d3614f378c287f6c10760c3b0bad8236c39b60b5b0a7d857ec3b0e15470f7d8261c128e0aa70fbdae61414a2b94105ba8590c19860c23052a82a0c11328c3158d46e616195e175962b487f754c0a0bcf67c087c53e30b16d10f8882f3ba30bd68504c28323c143e0a9f0acfbba1415e2736f769cb65c3dd0b1679675ca94144402257b0578bb4e3ad0b1f934a3c831cc18ca0b650bb285dcc2ae60b73798287e85e90a0c45043b82a3c3c3e1e9f05cf876243f3eec191926b8813f90b3ab162b46f2163cce0b6712a285d6c13b61fdb0edda4ca3e90ba5054c82b9214129ec4f0f242c2e743f264c414be487f6c10760c3b0bad8236c39b60b5b0aa385a9c128e0aa7045d8229daef20c0105ce87b0c44020b5d0a6e8780cf65e15596b828242516721e08eb82c30043d86089d058ea6c1412821f91044c82e85b1e19b05860087b0c3a221de90410b9263e60b1f936682822dc10ee1e770f7b82fdc2da61e670ab385d6c39b61fdb0a6dbb2a39a0b0b995d0263416184e1e275a82c5d6c2db60b5b051dabfe34a0b1e6705b385d6c13b61fdb0edd8b6e3320b0c0105ce87e4c3dca09e50af28787c11be16df0bae85b4c3cce096705b385d6c11b609db0f238329c3a8e1dbb5302825b43a3a0a490628855d34c0b1ec30f9aae2a42e69fa05cb5c87a4b740b1f93447c83114151e1e1f0f4f82e7c3b121f9f760c85b85c40b96f90e97bb01416b6175b0fed85b443e221ecef602c2e755ff21fdb061db3fe42eb61cdb0f168549c3ef60b1f6d0c9419c3d36099b0a7982bcc1216154b05658272c2f36095b62b48546c3fbaa7491f02830542fba16834774853a46409aff9f40c830039ff30801060087f6c1876175b0e6d855ec11761f7b045387824121209b10618b47e4128231810510856843ee214ef04c083164163e0cc50e71853a45e061e9b04cd8566c29e60af30f798242c2a960acb04e582f2c1256179b04adb15a42a36089b0f7ca9d247c0a16150f3c879142d064002e8fcc30043d8615810be087ebc18b21559477485e8c3c061d990f4987f7411e21e9b058f853cd8ad196f9860082e7414a2b08905688330c3fb6083b061d85d6c11b61cdb05ad854ec2bf6174705638549c3b4e15db04a3822ec3ef608b90beeb450411321f193b1385564128215130b9e87444184208b5055a85ac42cea0a75044e87fd43c120ccd0e78623e63f269f79046f85b7c2da61e6705b385d6c13b61fdb0edd85b845b719f79e7bc8253c2dc2c4f0e7bcc5b84173a1f935ebcb5de62e061f0304418320c3aba08dd7dbce5f2561121fdb061d85d6c39b60b5b0b5d855ec3b0e1547045d9ecbd18f20b1d0f16a72a5eb51bd7985ce87b0d8a52ec1928178880416ba14dd2620a5f243fb6083b061d85d6c11b61cdb05ad85aec2af61d870aa385a9c130e09470553822ec114e7b2f0f01830642ab214e9060087b0da702c679044c82504536e17c10ef48208412120c43044e82ad38cf308010f6185b0d18f2089d058e878b4167eda190f4d8266c3b3614f30579827cc13d60a1b040d876ad07b20c950aca85dd41302a7c95eec631e618021e093feeb51e62b421d98ca3cf9ee43f4297b94c3c82a3c3c3e16790542bcae330f30c0105ceb4ee4173ab07904eeb5ee360f30c0105ceb5ee416d217690ba787d7415ba9cf16fdcc736c3ef608a70f61859e47a6a16590b428780baf731679505c65ee615e2e958f3dcfbae50b7287b8e3dcc5b84c16187b9e5dc822b413be1e7f0467829fc2cf2c9d8e5dcc3004173a98f161dcb4ee613ca15e5046f85b7d8371c3b9fedc8253de671fdb98b3cb82e37b7360090f3f776e63f4e0c670bad8736c16b6162739b7b7dc36b73d97167248acc4e6de17112317829230b731f930fc282114151e1e1f0f4f82e7c3f3e08ad78dcc59e42d0a1f651dc3acaa3c37316d117a2a6ca3837392a96724b43c414920c51040e855d3dd7317130f39aeae39d730c270f1385d6c2db60a3b5bd465ae6f8de0ba30ad192b04b682265906116eae7f9720a8f0f0fb8ae3d573f401795c87c1c7102736ef95cfd0043e0e0c87563082a1bc5730c010b3c85b84150ade18fe5cc3004173a1f934c5c87b7413ba17030f818220c3aba08dd5c5c874b43c5a16790b7082a15b8b1b8b98b3c85b85417198b98b3cab4e53e7216df49548fcc44ef60a490b708e143c173736f505cf19c52f9264e904b687f6c103a3050cf9cfcce42dc20c0105ce87b0c4d021cdb0a6d822ec3ef608a72d9a82d7429ba1e030542abbc412b2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e9b0a79827ac12ba1683060a8c81370ab1ec3052882344dc5e1fdb041d830ec99c2175b046d8736c2bf615270f7d87dec114eeec546189d89c3c0614d917d873e57d12aae95052883004173a1f930fff82344dc5e1fdb041d830ec14764ce10bdf85d6c11b61cdb0b6d85aec10f614fb0afd8549c3cce15db0f7d822ec3ef615c70543bbb143eca0b450ea287d6468e2096f0b69829245f621f19044c854e42fba15ef04a087f742e7a37c7408a830842b461e930f4d85ac4efea14f30656878fc12561e090e718870b5d2b1f930fff82e943f8a1dc50412857bd75ca1cdb0fbd82c9c2b4eaf6504b78f3042f7e37c74bd2b5e95f12a08d10fed820ec2eb608db0b5d857ec3cce17bb0f7d87d9c1492eec50b6985924c4e61e390fc1875b418b217330ae482fa48d81f895860085e442e7238ab04a07a2563f260b5b0a6d85d6c39b61fdb0b7d87c1c1376156704688214414921d450fb2820943a7216d30fc1877631e2b1fff05efbe2a439ea1fa1052882a142a120b9d0bc987ffd502a0c6504b2b985416b61f5b0a6d87b6c2eb608db0e6d8276c3fb6177b0b7d831ec3bf609bb0ab385c9c11a28571058885efc14921dc96b0a87c64193215ef0bee87f7417d2762704ec825bc2a7237c7408a8214c2b46ca610f4987eb4581a1e9ac08ac5e4c12a64ac10fb185a4c3d3614f3049594a4c43861f6d065475856117208d9062c798561802d365710a8736c187609bb053d82fec11a21511058882504149208991cd1821d43d71e215860082f6c3ef6a41504688544591ca09410b5d87aec1132175b046d831642df61dfb0b6ca30c3482b1f930fed820ec2eb608db0afd87bec154ecd64d40ae205415e2cfe4c40ac2d6c3eb614db0bad8236c39b61fdb0f83877ec137608d10588829243f8a92e511c373f9618021fff79f285efcc25e6e2f212f8250416220899052487f1517ca1cdb05fd88e1c15861eb8c5f2c2f6d91c9f3e5860087ffd4b82eae50fe287714104a15ef5d728736c17b61f7b04b7b0d446f8ef1e50b5d87aec2eb608db0fed877ec3a0e08d10a88825041132692f062c97eac198608d9367e7c7962a1217930fc98292591ca1649046887f6c2eb61e670b6987b4c12a64ac10fb185a4c3d3614f30f458552c125652931810b0194185215f8dd72c30ec137615673bf77ab9785ca1cdb061d82fec190e23870468a4b963eca0ac30e6c85ae385cb0c010fff82f6c3ef6096f6c7285aec3d7615bb0bad8236c2db61fdb0f83877ec15f608d10fb28544590823470ec72f239411a21fdb1fc2b039391cb0c010a8882c4412820a49044c855c4bf56692ee072c7f6c1476175b0b6d853ec2bf60a8747b26bd9612b2d1410aac63d962f261f930fff87d94168a1d450b69829243e6608511a3887c642bde37c75f248254b96cb14db17a68736c13122f2ae9b2c7e4c5df61fdb041d830ec2eb608db0e6d857ec3df60aa70fbdb359718620c3377c07d59614d209f56ab2e0e95474a9e3946d48317c187e1d770ac78547c3fbe1ddf048f8565c150a9164f8b2c2bc4115a4f273ddb64596173216795f3285dcc2dc208ad35376f996147e1e730b70a59942dde0a6f0b82940bc4402a7a573d2659963a0a502f110083004173a1f9305378df1dcf4a1db90b9287cbc3b9e6e614bd2a019439b614db045d87dec164e2efb0fed820ec2eb608db0b5d87beda7025aa70f498266c15e60c2b6432a3ba418b217dd044c9d89c12828b2105a29ef8390cb08010600853a43bd214f904a087cc414420980e032c3065bf498065861d8bcac692216d0efd2c300429b61f7b3497831642b7a1de91ad182c63af4b200952e465e97348a1792f3d2f9b24c199a7a58fc9876e43e5e1dcf0ee287c64e2c20b450ea28b01c2da62f2b05248736c183a1f7b180768e962bce8da905bb60e9618021dd5761287815f34a16410f2085f443fa215f70ffb859e58b4a0c0f0b8282edb8b4b177342d2c22b4cbfdf9a5c0d28225c151e1e1f0b70b469487ca1f9ec4d2c5f742d32ba4104ac746962ee616797a0087c1d6a0a0a86c0d2c2e743f26caa50f6e827742e061f0304418320c29a609570eae823742dc2faa50b89859e4c161faa5853f85c143a0a1679725283195f6f1caa585ce87e4d894a15dd0eee87d4c2eae1d530ba9ab2942ee69ca4de52d8024a1622680ce52c22b5bb726008d652c79fc2e0a1d050b70859e5790aa4a57252cb5354171a4a58632b9213894bc8a50bb983005514aafc50ff0820457551a8a5aaee87afb914b1f935f9282ab42d5a1f970fc78257c3d3a0c270bad82d6dfa71bf25860082bc53a4a0a410ff08204414221d810bc0859e42dc21cd10fed820ec1476175b046d85b6c3b0e15470f338261c128e1e2712bd87e4c3c5a1d2d651c879b42a3a16d37f628295572819d25860082e75624a17130b828741418de16e17c9285da43eba0add0b3cbce63f24b46f716a69cdbc17e21ff105ad8536c2eb61cdb77126c497fc4ae12504efaf093c24b08ad6cb8a9894e6dede24ff12c3004a2620b9cef12debdc2ccab5b8f712c2eec184e1567646c87e9416a2175167ac8d653cc4b30b90faa6989618020b9d04f2857958371ba2586008310414821fe104088235de78a1cd0f912c27842bce17e70b8b82a5c2f2e16570eababf15784b16796e12f2765b2e2e0b8f612c54252f8a09e10b448579c2fce1717054b85e5c2cae1d577812856e43b721617060bba09614a21f115d54a7aa54689f025e7e2bff15b2e2736f5be2a82e42cca15655adc7ff174eb21e730b3c85b856f8aad38d7e2c5b856f89cfc58fd0adf152f72d7b8dbe2c5d954a0a2200cbe2c30053b8aa6c50be887f45b789fbc5b860a8d65f409dbc58b3caaf13378b0a850b7083023578b0a850b70a9863178b1e850b047cf163fb60c3b051d85d6c39b616db0a938799c18ce1e271e608afd33b8b0c010620829043fc2081106088284410920c4904ab85d5c2cf21cd10fed820ec2eb608db0aa38549c3cce1efb04a38285c173a1f936f6285b4d2d8a) (ReplayFast.packedGroup 6 0xdd0de494af2c33a1b16f31e30a5e935a1b14db0e6da2ac473220825166d754363b3a17930fff859550bea09230a918748c164616530aab82d5c3bee17f705a78767c15be0abf043f876fc14d216797ffa878142d4af20d0fd0a8035ac1a900d0442989bc2cfdd60d8f16822b43a7e167f044987a6c13361d9b0a7982bcc13e608f305b5876ad17e9f20de606878b4115a167f0449874142e0a1d9b0b70827cc3b56cbf5041f877d44ca9cc0dd006b4034110a15050b3f85fbd881a338731377103616b614db0f6d85d6c39b609db0fd38559c2e4e3cc105c9921dc3b25d00dcda8a40369e4ea5f531db680362ee6167f0b8282dbbffebca8162fa859fc3ce61e930f4d8266c3b3614f30579827cc11e60b6b0ed5befd4150afdf4fdfac78b43a7e8bf565fa820fc3beadc24e5fac73d4917d8bf58400827d593b2083f0e7a85f943e1a0b5505a08ced3fbeb9df50fd08d264eebd9df5f5a8b37d4e6de775ee6facce1d2be98df58efab65c573e1b5f58efa87c45c37195f5ba5ab21a43a7da5f584fabc5938beb1685697a617d63b3a17930fffb0bd4120615030e818795c13ee1e4f0b4f87d7c117e1fbf04df829a5d5ea15b90edc82694194a16af0fe7a1bd41046089b0f798566c150ab2f5063f8fc0c2add86f5847a873d5d04a17deed7adb985c2899af58b3cb4bd3d5eb1fcf053c961143d0ab2f4f97ac90942e31b2f58bb9b4bd615e208ad0b70b5d558681c2f58fffbd5942b7e0bbf042b8315c39ee0af7062787c7c113e1d5f0f9fad5542cf21fff0b70a50d42f7e1e730542821a554ea096505d287ffc15e2096f773a82f7c2deaefa95e42a5f243fb6083b061d85d6c11b61cdb05ad8776c2d76087b0abd85fec180e1d870aa385d1c2a4e1da70a738241c128e08c70553822ec3ef6157949ba74dd6649abc74c9bac300532ea7fdd62ba829243a8a09c90ba28332418121771047882504101a0cad0e8abcd54171a76271258715d618a21d71065487874143a3382ccbac3004173a9e750524831451cea0c5904ac87cf42fba1e7d0abe85dd416520c090bd0941bb3ceb1fff673a7b9d639eaf90938fd739d63a8a17cec73ac7ffdacea0b450be7759d618020b9d0fc985b4c3e8a1e1d26708a40c19521d7d0ac08a95354eb9d35063282bc598e9f2758ba58232c29e609f30ecd87a4c2d2614e30fb188c9b78ebfbc504658889c13e615a310d6731d618020b9d0fffacad417be16f54be487f6c10760c3b051d85d6c11b61cdb0b6d82d6c2d76157b0a7d857ec2ff60c070aa38209c2a4e15db0f1d85eec3cf61efb04a382f1c11761f7b0b73b4ad54e6a15ef055785d643a0a096f1be3ac6d57b6a8ee90aac85f7518f21d990fee9d89c2e7a15810ad0a82d5378a1e3f0516b42d37b6b0c0105ce87ffc29d208592670a16d42b021e99040c87f74157aa0b5425a878fb0b6b0b9d0bc987e4c3d861d9914db856f43efa1cfd1220b5ad3636b0c0105ce85e4c3f261ec3062c8256429d21f3d11fb879f42afa15bd605a820642f821dc16b5ac24241812aab50bba854a4149215c97a2a828cc12a61f330fb96aad63f2615b30594855341239b2b58fffad4d3a56b0b9d0abca2694173a76275e5a87cf4c0ddbcb5860082e743f261559062c85cf41532094114db83084156a0cb10b58828cc16d984b5860082e743e7a17e904de8256412828c790ad0828b5378ad0b58f5885c4415920ab4d05aff2145e05c0b5860082e743f261ec367c087c4499c209410eec879f42afa1f910fc185dd42b661f72d39ac2e7414a2cb55759a85f75b66b0cc30ebe87ae3d66b0b9d0fc987b0c3a7a1f3d0b9ea30c418b20b59044cac224536e0ac3055a828cc3ee59d35e69a822150f51ad359004a1f239a6b1fff729a82f7d6a6b1cf57c849c7ec12dde5358b7aaf2152f921fdb041d830ec1476175b046d8736c2db60b5b0eed85aec29f6154704138549c2f761e7b0f7d8251c134e1f67045d87dec150e1f65501aa68d5486a2afb21c8828b4149217114eaa875b4f832ca34cd1ac7ffc2eb2a2350be7728d6173a9d550eb685f742b922fb1065882063446b0c0105ce87e4c3e224ce167c0a5b143bb223f704a087e0c2afa1f9132c585b4b286bccd50b42a00d3486b0c0105ce8294455f643910412829242e229d550eb6824742fba15c90ef8832c461e20940d01ac78249e4ed2a8c01ac7ffc173297d5772a85aec1376175b0e6d85dec164e7971556a915332faba7d50fff979b34fab1d9d0fff82f7df1521cf52c1f880242d6a8ad50bf2a5b54118a17cf676a82abdcbaa75df776a82d5413061e83345e913ec79f2737b1fa085c6c29e61eeb04f599fe412b9e5d58400859cc7baafa710bcd87e6c10b60c5b0a7982bcc3de609f30f558572c3bd61ecb043582d543ab209d50a908d0e598821e832ce47bb574dc295a10f1173b57d0520a510412a205439b6bae4cb6ac7ffc3eca1f07064385d6c39b615270fbda16a4f2e2aad58be7a735417398ad585ce87ffd0ae21e670ab385d6c39b6177b0593a16a4f2e217cf4e6aedd4417d21e990bee7335614ca1e6504b2ad356174a1fff0be7830043a8a90d50e6d8536c127608bb0fbd82c9c8896b751382e82cb42b021eb14de264356180209bb053d88e1c14921e1d0628832a4dc5e612f0ab882b6412820b5b34af87b6baeab0c0121b5910bce2e64f270f04829242ae2152904a087444cffdab558a6db2d563ef60b2757b27cd563e8a6f2104e482ad326ab0b9d0fc98764c17260933243b85b4ddaaab6b0ceaac75b52351ed5585ce855743d7a1d99052c7d5570ae21f64daaac7ffc2b721db905dc87a94134a09250b9283294155e17cf0542b39543f42338769d482d6c29b60bdf0bad8736c3e221fdb04ddbb95414a216f50e687b9562f5215a9052473956173abc550432879942f5215a9052485aec3d7609bb212f85d6c11b61cdb0bbd85bec3bf614db0593a30c55eca1d3d11fb875f43cfa2fb10a6c832e378ab8f150f88b3e5418ca09655c2a85bd596c9f4558ece8568c3d26)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15951902826043dd215d6d236c200566721d9cc236c7e8417e21ff121e78736c13761fbb053d8589c2ace08e71100b7384100215090ece85e4c3f261fff760cb686459f61e9b04cd8566c3b3614f3057987bcc13e6170b0fb587bac13d60a1b0bcd82dac11561dab62d6bd56412ba1e9d04718265412da1e6d0faa829242da60a150ee4a68e43e6609810f448254412a615ed04eb82514129a1671127b716b610021509060a8768c3eaa1ed70acab123413020a490ee4820743d121e9d0598856b41119c1ade756b4733035b1fcd43667fab7659a0b36df56c23d5da5aaead7756c27d4166daeaddb56b3ab63f9aa6ccc756c7f35eac9f6ad84fa820db6d5bd1cd0f16827d415ead6cd061b71ab6440294cd33b78559b755b784543c687e843c5a0a3716da87aac2b567fc90a7987bcc13d6179b044daae343c45fcad8616ac6c3795b5dff0ae6bd593395b1fff6656b33543c6dccad8fff85b843c6df4ad8fffa12b43c6dd4ad84dd8321c2ace85715ce687d93095bd50d0ae685a1410d2693b7856a15c42ace676f29bd7c2b62dc2e1ccd856e87c54f99d0ad8fdcabd93215b16450436782b63b3a1fbd0bde8bd9c5bce9f2cdf96c76742f3a370ccf96c839c1299ef2d9d9982a1472f5cf2ddd66a78e411ea83a50f7375cb74e5adc257f649cdbb4e5b1cf5042fadf15b849fb2d8f82b74e3765b080127b087673365b0b9d0fbdaad5441027b2ec596c30052e1ad0cd0e6d822ec16f61f7b0593aad555de2090904aca23359399ed2ddd66877f43eadcd2ddd16a1ac42acdf52dfc168736c187609bb053d82fec160e0c870b138559d3c5a1fa70b3385d6c13b60b5b055d87e4d025a1f850422829dd825bf1b90beb604b7005a0c010be887f442c119e2df216b98b47982172704ed87b6c13ea17d74016658b78b9a0a48f316c764c17261fe30b09ba8b5b459ba2ddbe6a00b3b45b17d7521687e4bd45b0c010fc9859e5e802b7cd284f85b4c670e152704998318c3c66175b0fb29faf42cf6177b0512825642ab27f9f0b9c820643b8208d0f216c27d439ada42d8b69878cc6469842de41685fabf05b14db045d82c9c18ce0c015016bc0b3905b1df32fd7a8aa3e05b273b68166c0b62d8ac08ce816cf3043b260c137db8680b62fa21fd145e2600b64e76e1ccffe6cce1c2cf25672efe6c7f35aac99fcd8479857cc29e61df30f4d85fac88edb7cd85ad87b6c2eb609db385f69f37b66a0b9ce3e6f7134173987cddde6873d52b99bbcdcae687754166eb2cd05faacf343bfa1fcd58a86cf363cfedf410bb98564da5621fa704338319c2cce175b046d8736c13b60b5b0b5d82f1c190e0abb2fff65737359a0c3ef2e6c7bd5bae2f70ce2e6c2894c8dd85cd8ea1823b41365b9cd84d482ea4149199cd8600bc7348a9ac9cd9220b51e3139b1cdb78e6c7ee5d051b1cd8b82821bba39b1dfd48e6c7f35c199e1cde0e6974ec7981c1cda9bd974ecda5e756edf66c5cec1576175b04ed8549c3cce166732b77db36150a16793baf75b362e6e1dfd7d66ac5434d9bf5650a9b71b37eaca17d6c366fd594166dfacd93fe85cdb759b0a570aab94e7b359b0b370efaacb33559b0c010548832444b460a48d966c753c39bedccd0b3cb33343cfe1dfd6a8685f35b281dccd8bb9879fc3bfaaccd8fe6b5433999b17730b42af293e99b1ee73bedb8333a99b2fb15e9c653362ee6b0cd3d7d69337719a156504fa9a5d4f5f5b8cdba5a9ebebb19b09bb064385f1c2c4e70a7052462336c0de1558f866c5d94feddb0cd85b2964bba19b14db6388bfa33c19bb78d06398319412ca0b650bb2888042ee6157305b98799c12ce156705b385d6c11b61cdb04ed85cec2ef616fb0efd8536c164e1dbb4126823d5809abc4d5ea685955aa1a16d70b9b88ec4e26eb84d0f6b6f537ff1a273b6126ac934a05e0bd7049bb493412121e0929bd9ff74186209b1051b8775c2bae09051be3bc9d439c62f034e8685e8ca0ce1e9b04cd8566d5c9214f3057987bcce26e090b0aa582b2c1396092b04f58256c1856151b0455873d4980eea4d0a9287c942bf214f9060c9588bd49b8a4d04ebb61343dad8a4d86628fc054e91b24de29485cdba49b0885281782f5dd832ad34e126d40bc3a6d824df626b54343a6dbc4dea868535bb89b1de905f491edbd89bcc4d5626f5434126dcc4df026876e5809a165542fa85b5c2e6e09d70f6ba8724186eb84d939db6136173acb5529bdbe0243cfa17dd349785e0c3e7a153904ec78137ef1a804d6026f5434106d804ddfc6bfe37aa1a16d6dfc6c9ceca6f6d3816a8685cdc2bae17056b247de37aa1a0bd6dbc6f543415e21d376946820dc2dae878de5c6824ddd719bb8dbcff9dd7bb71b094b06158a18bd71b165540466ae37471a1d9ce5c6faa357b1a1fa1049ba0e35a752fd8d061b68e36e3b2642904ae60e37fce27d76fec6f65c44e75bd8d8542a4634193eb58d0eeab3c34c1dee65120776d636123e55774e788736c1176097b0fbd8319c12120c3164c6a26343ce6f18ce4c6f9c45e319898db5e1bc637f11a179ed8c6c31e43f9dd18d863c858bb231b1655049baba359d1adce10b9b7fa3616b630ad1d8285d6c16525d7ad746e1a359d1ba1c9061b955dd39e21cdb045d825ec3ef60c67424661a36eebe6fcf0b9b8c20c3ce6bef0f546c56e447620a854b86ab43439b69c8ce946c23d5461a1cdb0a6d822ec12f61f7b05938319d59199c8d939d9112ceebdac8d841b85b5c4e76948d0b9b87a150919948d8b8982a1446ea775ee246c2a452119848d8484be23618020b9d3fe7831e47982fb710ec98557429fa1e590be082063211b096d0ea285723411b1ee304a9702369e2e0800c046e8724c85dff0d8fd38299c2eb616db0a93823ed5ec9cf0dee588247b1e1b1e337d587dc372e1a1cdb0a6dbac332e1b0c870b1389784133a1f9345588e6443f6620dacd86c31e4185deb0dfb58b3ac3561b1f0b0b458969c29e61df305cd87a4c4d4e2326d186c26ec2c4e7d6ec186d478415a1fd0d84c187914a579) (ReplayFast.packedGroup 6 0xc759706682bf4656afcdd656e857ac3b2617b705798758c3a96152b1f869fad36a7b15cd669699f6b2a7b86b14b86794f610021509711e822b4181a516f6696b833439b60a37057e87bf4656a09bb0b138559d2e1afcdd0af5877ac3b260af30f798758c3a96152b04758562d95ba1dd7616eb52b4118a08250fe282925c26216490fb68575c3d1209050538857e4129a0ca1058c748f62a0af55d5154788f62b9aa23de6969df6b847b1fff0f1b608f639b614db139dbc733b87b1fff40ee8736c187609bb06438559d0ae293dd04df876fc10ae1cf77c1e610f6160a8000fc1ec5e4c3f261fff0b70ad3543eca08c50ee2820943f8a15ef0b69829243da616496dee85734125ad50d0f1f8cad42bd61deb057987bcc2a161f8b0ea5854ac11d6155b0ac58216dc7ba3020edeec3004e2e6cd2d0484878249b1a08c93b796cf762b82503ae9eec5bd417bd93dd8456af2c3c7bb09531eea829c43dc61ced04d9825342b2a3f0d23d782a942bf18ddd8fff859a417ce1fe7065b8223c2d1e178f04278293c2c9e154f0ea787d3c2ee6f4dd057e85a15a3b9b1dd8b7099d7ba3bb2bb5056b829a57db9a1dd8456a6375bdb981dd8a6d8ce1de399bedd8456929bbbdbb0c010fc9945bc2dc21cdb3d1f910bc9096436b058385f1c2c4e09090f0492835d9ba094129a6855c42aa6962ce56ec7714115afcdd62068764c4e760813323794f3b85bb7e07057ab6333f9bb1fa70bad82d6c4e76ff0cf66ec3004a79e17711e0d6337613ea0ad0fa6ec31a42d0a08ad746e82b5c2cf298dd04c7820b5a7521fa13137663763beaaca8f46ecaed4a2decd2d0e6d8763d2e1a1dcd506e87e8581b9a0dd857a9e7fb81bbd3a9165a6037610021d9d0fff85c4c3ce61dfd71ae859a43cd209690ab4875a417ce1fe70f9b832dc3e1e088f0b4785e3c109e0a4f0b278553c3a9e0b01042e831a43f9aef2cf1aee0d743a6e6a7b6a8660d77baba0937393db5433babb0af156aeab3342c6dad5d8fffb5575599a1e36faaec27c42a623af4eaaec31a54aba1fcd636669576173a1f93784e856e43b720bb9049285c94194acead772e857743bba1f2304518755c2eae1ff7059ba1b342dc215cd0542a1f33dcbbdb1d7a2eb42750cbac65d532ebd5958d5a16e17b66699763dcefa5ce32ec2785f4b9865d8bf3be977b4ba081748e67697618020b9d48e687f8410220c1104f38785c142e0a850b70823443fb6083b061d85d6c11b61cdb0afd8549c3df61f7b61307d1762b9acf2d7ab2af13439ae23b10f6b8279c17ae16d750e482a143c5a0c37051bb68653f9a1e9b04cd8766c29e60af304f982f2c12561f6b04f58286c12960c2b0ed5aba743f860bc34dce82fc43fe243cf0e6d826ec3f76c48d1b5d82923373bbc9d56ce8575c2f46c39d51ce8775c67ce1f192b1182de3473b1ce360ce70e7610021d9d58ce82574d7ae099578ce8cf9b5b3b177b0fbd85d6c39b617fb06038321c2bae08010ece85e8c2af2be9d0eeb8738d833ab19d04ae82655e33b606773126c67610020c15190287d543dd233b4e0cec2005811ae34104c06fa763b8a7bff0fb2875148d9dae9d8400876745d6a8a9d0bce8238c132a0b55050a826042bd21e2160468793467ce15d70f068583411f18a9d84008767412ba0c150ed182d542b2a098105a085d04920dbc9d86328259444020b1d0f338259c2ace0b670bad8236c39b609db0bbd85bec18f614db0eddaab342bae17a36432b53342f060bd8f84ee8275813ad09d8e6b827d5bf99e09dfab28735b413b8ead04f3702777d5a81ad478ea7c75de3a0bd6cf8eebc757639ef1de78ebd5935e3bbc4d678ec573583598f1d8bf382a5c2caecf2d4f1c85735b2e21ee7438edcdbd8d5aa4ccdd8ee6c75b63b1fcd602666c77343a1fcd7ab2bf8743fba0a850a9bb83343a5a1e2d0b6b828dd43920c374e8eb738461c59d1db7e78275c3daebaad063288804163a089d0f338259c2ace0b670bad8236c39b609db0bbd87a1c3c8e0c7b0a6d90f3c3b76aacd242cb533415061de90f8a82ad3fc3b0a850a9bab875c19a1e2d051b6b8774c3a1fa116da97dbc8db21eab3fe48a6c55719a61da42c82a0cd3b215d70b8291214a6e99a1d8ece82e7429ea1cf560d6857343c5aa6cd7ab2830dc2dae0a374236b37b418ca096505b285d9444020b1d0f6b8799c12ce15670eb382d9c2eb608db0e6d85b6c13b6177b0b7d831ec3bf614db0593876ec2bae17050bd19ae5c3d3614f304f5adfb412bac5690ade8275c2fbaaacd6856874f5c551b7ed860082e743fba17dd6a66b6fb43bd2c7cd58568275bb7db170535cbbb064a0ce1e9b04cdb4dd429e60af304858552c159609cb0bcd8256c1856151b17d8a9d243c8ac864e6f6e75b43aaa15556c768768c150a08010aeb85c14d72eec1928338b3ec3d36099b1926853cc15e6090b0aa582b2c13960bcb04958746c2f36095b061582dac15d6151b0f2dbb3b43bae33e75576a9d24d20216830f2285d04f39ecc410eac8e1642c4209210fec6abb6173a179304eb9bf3df8da1dc50f8c87b5c12a61f3311c38736d365aab5504be8961bd9db17930e71a53b5f8da926d04a9ac0b5988194ed8400833154e92c08d0b41b31042e823204ec76fa3b5b9c2ec18f476c76742f26dce155869419db4322cfb0f4d8266c2b361d9b0a7982bcc3de609f30bf9825ac3ed61eeb04f585e6c16160b6b0a8d822ac3b56095d0471b69b410a609a304008542546da098105a082234ca7217ad0611b82b43d11a36d84008788412426f771f3cb82b47d899d6d840087675f65adce1760c9419db4321e9b04cd8766c29e60af304f98242c2a960acb04e582f2c3ed609eb050d8746c2f36095b04a5830ac16d60aeb0a8d876adb8da9a6d04ae826543eaa0a1504c0857a5b4da09a30aeb8f82c3c8a14f919f3878342ce242b4ed36c560c68319a6d8400830543b461f550aca82605f8da15d74936c7ffc3e621ee90446a42b429f1fc6d8bc98214d7e59dc6d8400a91b4182a1da353a487d542d06))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32b55da17ed0e2d0aed42dda1c31a5c19a0a8576a1820dd4286d542c5a1c7ffc102e0ab7054787e3c189e094f0ba7b0ff42e2617730b42822b55a85ed438534ab90b5a870c697821859e42dadf5438634b9b855285d5438634aa50df2868ea9056b87f5d7285f9438b3c8279b7287167904f3b090d9c862374d4a1f090d744a09e6c4a1c30042fa21fd150407450e3d0a0c697328b5ff34287f52d3bed7050f405a0c00c0a1e6c359485fe438600b390c2cf217d10fe8a16935c87167961217390e2d0a167966817d90e8b9e0b5adb21c5cec1176175b0e6d8799c190ef554c321c76ec885e09db05b3a15c33487f4ad7521c7ffd877a17bee521c7675b7fa17136121859743cba1d3705ccab80b848708010eceaa10de08608e50a728739415ca16e5064b859dc3d1e0c1f05afae10c3b720b2f04e7bfe0c3fadb8438feba637410be1cf543386a10e2cd2168f5f58a3773e087e6830edca4e0d7f060c8f05eb854bc2d9eff83ee86bc8437f0716556bc1a3e0dcf06b7834bc1a660b1f0717e7493e8585b6f07090f50ee75e0e3c9ef7fccbc1f1e0dcf0716d777be8275b8f0709f54b868736c29b61f7b05938319c18020b9d7fe682da42ed29d03052c64e0e18020b9d0f72827943bca0bdd054b879dc143e1f5f05c08210439ba172f041bb3a0c39ea998304faa5c3439b60b7b0fbd8319dd30599838b70a0bf3d307082d602682bf4656a1d9305c9827ac3bd617eb0b51853cc3de61df30f8587aac3ad6158b0af9abc0b9d070c5f1ec8877d47c223f310b7085b43cd070c0105ceb5ff546061ee504f28779417ba0a970f3b87d7c170208410e6ea8a0c11ea1cf54f8168a0fc906e0cd041b85b85796209f50e6d993245caa1dcd049d8331c3d8e4231555e8597bc9070afd7b56a5c34651a1cdb05bd8319c3b260b930b518cad413d61deb0bf5853cc3de61df30f8587aac3ad6158b0af9abc0d3e070c5f5312820db5e0717e5041ba6c0c2cbe16130577bec0d5d7a16e1675e8766412b1fb038416880246212d23ccd81c20043b9aaebd100485d542b2a09810a988d2d4175a088cd181c3004173acd030bb4ab40c13ea16d6ce81c2bf4105ae0ccd681cb3842dadcd038400854242f2616555bfeabff59c0617e15d6682ff42bfa32b54801827ac2bd61deb0b0b853cc15e61ef306358572c10b61ee74c6e8265c2fcad6b104a98f3e4138a6aa0d701e400d43b9ce0385cca400d2c06e0cd4d7aa88f32c070afd195a827ac3bd614f30f798596c10b63dd528b7a877439b609bb05838321c2f8e16270ab3a5c358806436b38b9824243c12ecdd0aeb990bc2f261dd57e869283412a6503b0f99855c52c59c4038fc989cec3ac20b5b0fad87b6d881a175b046d8276c2ef61fa70ebdb800b200717d96b9e7800e2e4e1d9305c9a4d543eca0bb3051285b4c3c667ebcd7fefdff42fb2a1dd049b7dff757fa16aedbfec23d52a79d7fd858b8323c143e0bd77dfeb34b4dfb5fbfdf06682bf494dddbfdf1feb4ff42dc21736d5fec2e655979cbfd8400832058779f3fd840085a058779d3fde1de85b843fade3fdc1fe87a3d87fbc3bd046760ff721fa08010ece8595585fae1fd0a728739429be1fd70f6f879cc3bfaf6cd0442830b5e3fa1db90597ae2f410be086f0e7a82d54535a1daaf8feff2b4139e1cf55afa8217bc3fbc3bd0fab8203c18fe167f0bcf85cdd5dfa9bbd7b666bbf745fa0afd195a827ac3bd617eb0a7987bcc3be61f0b0ac5857cc6212200904faa5c3439b614db0fbd82c9d119a081f0a82ae3350379a2fddc66b833385fb08e5433e60bf63b3ab4fd062e829743c9e1f5f0fdfbd3f5877a0c7efa7ec5c4d24f9b4fd85ce87e4d62fa98fd0aee877743e4608a30eab8753d477998fd8b6b820ddfefa775f057ea43f581fa08f54596643f610021e8161de87d3b81fbc87172e6b19f3fefb171378bea37756efaaf7cf7bec2ee5d679af7d8606bddf415ea7bb6fbbee2735b199b77d8400830043b3a0b9d0bc9826249e4e0afd60e6a25f504fa0b99656e910bc86d67a3f7e6eacaa412121e090ec982e4c118a09b126c694d343ac60c630510856843da609590bbd85d6c2a4e17dd0adeb1cf429ca1ce50b72873bcbb5e4baf04a98f184ea15897d8558b09f3e2fb1ef579586c5f61002be7d0f40859a42d1e1d4f7838bf9f7877a8ddcdf3ef2ef5ecfa08e50f47a37d410be1cf556387d9f7acfa09f56b64759f7c4fafa7d433ebc1c58cfb0b9955de619f7877a09defd3ec5c4d24fa0c5f0efa99184f74228d549548c2442da21f112b30649f61732c73cf13ec775508fadbbce13eefb341211827d8ba2833241212173b0f9d822ec1576175b046d8736c13b61e6704d38589c2cce7e073b7d611f618020b9d04f2857943bca0b81042085d7597420b9961dea0ef580fabdbd04fa9f1f380fbbbbd04c4b9ef42cbe1dcd6a8682bf5f9620b3b045d87dec3c1209590f8c873c3cf7badbd0bad82b1d157a08f137186eef6ef9e8abceddeeee35377b0afd04faa2cb3577bc3bd665e72ef6173a1f930aee877743e4608a30eaba8ef639be87cce1dec595501b983bd84efbc1c55979bdbdec668736c127608bb75906b6f63f261fdb0b9d859ec2ef616fb0f838309c3d4e1fa70484abbc415920cc9046485a743eca08d10fa6874e42e7215933b7d831642c661dd9040c606f6100215094216827c43b6217b120ff6baf62dc26cb0e75ec57352e1a1cdb049d82cec198e1ec70b70993245caa4231555e873c455f6085141866aaf693fe0b71205762af6106e0a690528827d42dc20ad15ca087f6c103a1fed0bad85aec149208ad23576b2f6150accbd8fffb5cf4101e1f570b3f831fc2f7e17370534b62f3097b22015494bc333717b1df56d7a762f7217a16e17866af2b415faab550e6d830ec14a28cdcc85ec20b5aa1a32b504f5877ac2fd614f30f79877cc3e16158b0af9a3cf662122009421e87dbbae7bc73d043287995047ad4ace39ef70f5847a17730f73824dc3a6eeb3d840085425ca7a15d10ee8874056a7a) (ReplayFast.packedGroup 6 0xb4f45a167c4e18021fff7589879041712178904bb82bdc2fee1ff70634b0ef4181e0a850bb9bcf8c2b728942f589c7ffdc2260bbf062b8227c2abe1d5f0f1b821a5d4861e850b70859e50c8695130632825956c86d4ad04848782439b6585d42e16544e1802444b21b59c5cc39b609090f04830edd9ba99c30a94855c567ba67fef889c5e4c3b4a3f015046b070bc2278e1304f387f5c166e93e30adc876e43a6e08370beb831a5d4258e138600829a594260a410ff0820442d2e175761de8235df2860a850bb9bdc03d42716550542b004b94270b990b3cb084c11ca1e1f056f85b7d877af322e109c59551826161f0a6f8737c150a84bd6dfe85c4df6858c138fc9b104c3f0a084505cfb470d877a8b62e209c2a14173a1f9368098248c3e4608a30fdfb0ef58b8617736b91a1f33a02793e30edcb004d577a09aee009f0ef5798617735fc16ff8e10021fff0640827842bce17e70b8b82a5c2f2e08570b2b8755d27c615b90edc8585c2caacbfd55fe66f8e3ffe1f970a7b87cfc2d7e93e2f9f1c31a4115afe430e6b64f8e3f26b9e3055685ab43cbe095f61de87afc2ee616850634822b42d3a0c270b1385d6c39b60b5b0a9387dec18ceffcd0b1b6e78e1002e9e34cf1c7a058245e9e38ecea078c2cba1d9f056fb0ef42cfe17730634822b43d0a8142c0f1c2005edc60c810b8bb0ef43eae177353acbed0c3dcdf6e38ecea6b8c18ba169f0634b0ef418fe1773045687a15631ae682cd71c7e4d85c61f8504228587c3c3e0c6961de87e7c2ee608ad609670b8e2caae8e36271b0ef4150af4e304ef85dcc115afb43041b7d38f71c617737591831a4115a237565217138fc1c61dfd7fb187b7b71c7c5c30634857356d85e8e38f3bbcff4101e17730b42b1d6418d2620f65217838f01c61edf58e6a8d8b01c717137fb1c5dcc115afb430feb67d8fcc46c3630e6bb048c2a6e1fff4711858dde6c61ee761dea2d8c2ee60b370beb820dc18d21e8564e1bd4b5e9998b638fcfa470be6c715cd0b2ab0ef54c4608ad0f3f68d8e3ce68d22e1b1c30043ffefc630639879cc7baa085b0f79877ad32c61e41065b82bdc2bee1ff70607829a572c615cd6a866e58e2cf2168544a16658e2caa8ddd6a868573594c60a6960b1b798c3eae1f9f0f5fa470b82c71f930a698734c2cae84c2ef31e398c2e2e0a970bcb8755d9c858e638fc9b998d8cc61f530469a130bccc71e1f04afb430b8cc71f934d31b430c155a16ad56d16698e3f261f850422b470b94c71fff0adf82efc113e1d5f0f9f85efc10d2a7c30f42b1f0bf8c70c010fffb5e8c3c821fd1041885e243f120cb7057b857dc3fee0a690b2ab0ef5eaca0c0f0ae685dcd82861e850b9d822ec1576175b0e6d8276c180e1da70b138599d9f46e42d0ace826758f921f93478699bc39f475e9b2f868584c3b9a1f76ebd1c7e4c3ffeaba30a698734c2b7e0a6961deb030c3c0a09f541516ae8e3f261fff42d182ab42d5a178f04af87cfc2d7e0a690b2ab0ef5eaca1ebf0ae685dcd5b47169d06138589c2eb61cdb05ad8549c3ef60c670b42bff330b47eea36091a7a8c14d2c9a30b2abc8953c71c9a38b2ab0ef53c4615cd57e187e4dfd461f85042282e7d6385fea3c8e185dcd6e46ce42cf51c7ffd2d45eea38fff823d5759ac2a30f02b048d4d4696a385df8227d9a45a6a3853482fd43beac3bd4f11857355f86caa305cfb208b954791c30bb9a4a8c3ea2d723612164a8f45460c3f76a168a8e2cf2abc2e151e348d694582a38fc987ffd1a46b4a30e69856fc14fe0a690b3c85a158f71b4a3f191a8c8c3f261fff685187e14108a088f0b0f8787c113e0b9f0fcfa048c14d217730ae6bc6e3a1471fff4e91829a5be4608e50b4785b7d664609deef91f9c8c3a9e1cdf0f3fa048c2ee615cd5b91ffab5ae4716854b118ce1bce4708015d91822041902b3230fab6ec8f56461edf0bb9bac8e115afb42d591c59551bbab2237991f9f0d2385b323c09185dcc2b9afb42f191f0c8d46471669509170c8e3ffebd2304fa8227b7a4709f50fffa748e177e084f0aafb348e3abe9a42c691c5c4c3ffec3bd0472825dc2c3e1e5f0aaf85d7c39be1fd705348595413eab1230ae69f0dc6e8e871cd891d30dc39ea085f0b3cb5cb342471e8f45a17048e2caafe7cc091c7ffc2caa9e23704e82bdb3c471fff45a1b588c2b7e8e2385df8227c3abed5c2eb11e1b354c459623fb21af6e3cc47095776116988f877af5656026b1b342dae1ee75366858dd011ab2237066875951385b2238ae6a888d877a08ad0bcf6888f877aac4d63aca9d64115a1f9f7b616708e115ac2fcf611c30043ffe0c41052087f8410220c570baba108d4847c3bd04568235b0847c3bd046b8279c2ee60a690f42be50dee01c8238fc9a808c3f0a08450fcf85f5c2ee6e9c2d011f170c2ee60c690f42bed0de99af52d1ba3a00b35f871e970abb8787c12be16df617e820ddcf8717737da169f0e105a85f4e3e1c5b842cf271732425a190d406a9cad0fb26af0f6786cbc3e1de87afc2ee69400d9e1c5955877ab15166e1af70d8b8617737756a8c0b7b870b9f0fcf85dcdea5a1dcd058f7370f2b861f9f0beb85dcdd571d5c38f9fa690b2b87c5c37f5685dcd9485c5c3846ba470b0b8714db05bd87dec164e99cccce1f6f741491e9c38534bc6e353871ee342e67270e150a89c3d96185dcdea85b1c38fcfb470e2ee6f1b8c8e1c79fc13be0a7f59617070e2a1217931f808591412a63cf90f448756413661629051c7db0e18d2b6c38b9ba17d4656a167904f5877ac2fd614f30f79877cc3e16158b0af985b8413ea8f3d20b86cb0e18d217373e77859e49c4eacc37066a53357199bcc38adc876e41772acbd0ed76b30e2e6e16791cc08736c29b61f7b526182a15c3f9a4c385b29b2442c5d84c386398f75410b61ef30ef5b430c14fe1e7f063482a15a31adbfce861ffd0c2d0a15370534b030e2cf216e1251e7fd0e173a1f9343a1857743e4608a3059b829a43d0abdb90fd385d6c16b6736f0b3ca1f330e87)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1fff58a9826143e2e0c77060f85c7c3e3e0a9f0acfb0ef42f3e17730456b450b62a7f4930ae6afc4c3ffefe530b4ba908c18adfe538fffb394c12ee0af761de822b4181dce538fffb994c3cbe1f3f61de822b43d7de6538fffa194d38461d5ec329c76743ffea29371298597412461d9f0edfa4f8c2b721db905dca1a4c135de2538fffa564c137e0bbf042b8227c2abe0b9961deba90c2d0a94530fffa914c125a1e3eca29c7ffc2cf21e36d229c7ffd20060aaf0edca7d8c2bfa1efd53b8878dc13d615eb0ef5821a42dc214f3057987bcc3e56165b0a858752c2b96155b0ac585b2c10b63dd565c987894f3f61d590bc987ffda6a2d59304b782415fa1a09531e7cbcbd45665cb938fff85f3c3ab21fff69a8b564c12de15090bc9bf43412a63cf904e28accc147224250b8cbc44d538617c90ac87564e3ffed3dccac9c20043b3aba930b0f8737c12021f9d49f1856e43b720bb904d285c94194a0b2f04e787f5c14d216555f49822b57ae27416df49eba4c3dbe17730b42ac7735d271dfd0b70ae2f410be086f0e7a874c42f46bb2d1b2cb6e330d27165561deab2f37527f2930b4f82e7c115a1f2d0fcf877f54c45f293845687cb5877a1e7f5e61a4f8b45270b9d0fff85b741206175f043f856fc3e5aa6230456877f414fdf4938fc987ffd7fc6c8930a698734c12ae15f70baf856fc18d2153761de82a158185c8938fffbfc4c29ee1f8f0f2f87cfd37c615b9063482a159785ff13cf89afc4e3d1e) (ReplayFast.packedGroup 1 0x8014cf1820042a121fff4aa985a043da20a890ef3822dc10ee1e77047b873dc3dee0bf749f1856e43b720bb94349826db2aa7))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| pos 22 ||| neg 32 ||| neg 36 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 76 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| pos 22 ||| neg 32 ||| neg 36 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 76 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 15 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 49 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 1 3 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.holeEC 7 (by decide)), ⟨(sz.holeEC 8 (by decide)), (sz.holeEC 9 (by decide))⟩⟩, ⟨(sz.holeEC 11 (by decide)), ⟨(sz.holeEC 12 (by decide)), (sz.holeEC 17 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scStep1C 7 (by decide)), ⟨(sz.scIncC 8 1 (by decide)), (sz.scIncC 9 2 (by decide))⟩⟩, ⟨(sz.scPropC 10 2 (by decide)), ⟨(sz.scIncC 11 3 (by decide)), (sz.scIncC 12 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 13 4 (by decide)), ⟨(sz.scPropC 14 4 (by decide)), (sz.scPropC 15 4 (by decide))⟩⟩, ⟨(sz.scPropC 16 4 (by decide)), ⟨(sz.scCapC 17 (by decide)), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| pos 22 ||| neg 32 ||| neg 36 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 76 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 103)) (b8 : f 8 = false) (b22 : f 22 = false) (b32 : f 32 = true) (b36 : f 36 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b76 : f 76 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b90 : f 90 = false) (b96 : f 96 = true) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 44, 65, 73, 85, 90, 113, 153, 155, 169, 180, 193, 207] := by
    by_contra hno
    have : (pos 8 ||| pos 22 ||| neg 32 ||| neg 36 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 76 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 44 ||| 2 ^ 65 ||| 2 ^ 73 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 153 ||| 2 ^ 155 ||| 2 ^ 169 ||| 2 ^ 180 ||| 2 ^ 193 ||| 2 ^ 207).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h180 : (2 ^ 180 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h44, h65, h73, h85, h90, h113, h153, h155, h169, h180, h193, h207]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b36 b42 b45 b56 b76 b77 b84 b90 b96 b103
