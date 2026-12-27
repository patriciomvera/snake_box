import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 10939834499) (leaf 13087318147))) (.fork (leaf 10939850883) (.fork (leaf 13087367299) (leaf 10939949187)))))) (.fork (.fork (.fork (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387)))) (.fork (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))))) (.fork (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427)))) (.fork (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))) (.fork (leaf 39035280089091) (.fork (leaf 78624276406403) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 1122313)))) (.fork (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247))) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))))) (.fork (.fork (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157)))) (.fork (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40134926016521))) (.fork (leaf 40134926082057) (.fork (leaf 79791760533807327459983364) (leaf 84122371432583))))) (.fork (.fork (.fork (leaf 110510650499207) (leaf 110511187370119)) (.fork (leaf 84122371432581) (.fork (leaf 110510650499205) (leaf 110511187370117)))) (.fork (.fork (leaf 110511187435657) (.fork (leaf 1138699) (leaf 14844279480323))) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149)))) (.fork (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709))) (.fork (leaf 42333143932933) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252))))) (.fork (.fork (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136398098442)) (.fork (leaf 81000834017453136196747268) (.fork (leaf 86321394720901) (leaf 95117487743109)))) (.fork (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669))) (.fork (leaf 112711552868493) (.fork (leaf 119691183188135269071143044) (leaf 1171471)))))) (.fork (.fork (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 25840603766799) (.fork (leaf 25840603750407) (leaf 81605370651179753903570950)))) (.fork (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 96216999387271))) (.fork (leaf 96217938927759) (.fork (leaf 120295719893927177397289094) (leaf 1187857))))) (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 114908697059469) (leaf 114908697059465)))) (.fork (.fork (leaf 114910844559503) (.fork (leaf 97316510998665) (leaf 114908697043081))) (.fork (leaf 114910844559497) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (leaf 46732801187861) (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436)))))) (.fork (.fork (.fork (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317)))) (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 99516339626117) (.fork (leaf 117110136283269) (leaf 122109330011298504530632850))))) (.fork (.fork (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))) (.fork (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 30238650327047))) (.fork (leaf 47832447049751) (.fork (leaf 47832446984199) (leaf 84023517438318590189256710))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118208171532423))) (.fork (leaf 118209782210711) (.fork (leaf 118209782145159) (leaf 122712686017380005652349062))))) (.fork (.fork (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (.fork (leaf 18143619768341) (leaf 48929945346069)))) (.fork (.fork (leaf 18143619768329) (.fork (leaf 48929945346057) (leaf 18143619751945))) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))))) (.fork (.fork (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 123317222723171364021371016)))) (.fork (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536))) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))))) (.fork (.fork (.fork (leaf 2080612379) (leaf 1946378259)) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 2080595987)))) (.fork (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 3959644179))) (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (.fork (leaf 18143888236557) (leaf 51129505521691))) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))))) (.fork (.fork (.fork (leaf 33537051025421) (leaf 85837127663781805736230924)) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805)))) (.fork (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843))) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 17044242358287)))))) (.fork (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915343)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895)))) (.fork (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303))) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))))) (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049)))) (.fork (.fork (leaf 87046200935750735069642768) (.fork (leaf 106113677910161) (leaf 123708011454623))) (.fork (leaf 106113677893777) (.fork (leaf 123708011454621) (leaf 123708011454617)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123708011454609) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))))) (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389)))) (.fork (.fork (leaf 55528088969221) (.fork (leaf 88255274414894044026257412) (leaf 125905692565637))) (.fork (leaf 125906229436549) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)))))) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 30239321546759) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 127005875364007) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910))) (.fork (leaf 22542605918217) (.fork (leaf 57727112241189) (leaf 89462576903014139050622984))))) (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 24741897609229))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59926403964965) (leaf 33538124898317)) (.fork (leaf 59927477723179) (.fork (leaf 33538124849165) (leaf 59927477723173)))) (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059277))))) (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 1433647) (.fork (leaf 61027123585067) (leaf 61027123585063))) (.fork (leaf 61027123585039) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 105015105904783) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670))) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957))))) (.fork (.fork (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085))) (.fork (leaf 106114751783057) (.fork (leaf 106114751766673) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))) (.fork (leaf 1482805) (.fork (leaf 33538661834789) (leaf 29140480991253)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64324987412517) (leaf 33538661720085)) (.fork (leaf 64325524299797) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676))) (.fork (leaf 134702859460787) (.fork (leaf 134702322573477) (leaf 134702322573461))))) (.fork (.fork (.fork (leaf 134702859460757) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 34638307680279))) (.fork (leaf 65425170161715) (.fork (leaf 34638307581975) (leaf 65425170161703)))))) (.fork (.fork (.fork (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 132384387839312852956790934))) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))))) (.fork (.fork (.fork (leaf 132386453901671256282153110) (leaf 1515577)) (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553)))) (.fork (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 66524816023605))) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115288719541) (leaf 106115288719513)) (.fork (leaf 136902151184567) (.fork (leaf 106115288703129) (leaf 136902151184565)))) (.fork (.fork (leaf 136902151184537) (.fork (leaf 132990990575935767857922200) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))))) (.fork (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))) (.fork (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))))) (.fork (.fork (.fork (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 134200063987519584241811612))) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))))) (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (leaf 140200686117023) (.fork (leaf 4362592317) (leaf 4362592313)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362592289) (leaf 8657575999)) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))) (.fork (.fork (leaf 8657575997) (.fork (leaf 4362543137) (leaf 8657575993))) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))))) (.fork (.fork (.fork (leaf 12953575613) (leaf 12953575601)) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217)))) (.fork (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433))) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))))) (.fork (.fork (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 1613893) (leaf 46734412161093))))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013)))) (.fork (.fork (leaf 55531042086981) (.fork (leaf 97926681115943859833552900) (leaf 125907840344261))) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125907571875973) (leaf 125908377182341)) (.fork (leaf 136617030286625992909299906) (.fork (leaf 136617030286625992707948676) (leaf 1630279)))) (.fork (.fork (leaf 47833655336967) (.fork (leaf 98531217785703672605851654) (leaf 98531217821735768159698950))) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))))) (.fork (.fork (.fork (leaf 127008023044231) (leaf 137221566956385805480247430)) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 44535120453701)))) (.fork (.fork (leaf 40136939708425) (.fork (leaf 44535120437257) (leaf 48933166948361))) (.fork (leaf 57730333810761) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)))))) (.fork (.fork (.fork (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128106595147973)))) (.fork (.fork (leaf 128106595131529) (.fork (leaf 128107132035209) (leaf 137826103698209809360273604))) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544))))) (.fork (.fork (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498))) (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 51132727140421)))) (.fork (.fork (leaf 44535388872717) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939107644646129676) (leaf 121509793800333))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139035177055746581992079500) (leaf 1712209)) (.fork (leaf 62127843418185) (.fork (leaf 62127843418129) (leaf 62127843385361)))) (.fork (.fork (leaf 101553310987325458780586000) (.fork (leaf 123709085556937) (leaf 114912724066449))) (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 140244250521373594172883144))))) (.fork (.fork (.fork (leaf 102158438020455122562727954) (leaf 102158438020456222074355730)) (.fork (leaf 140848787191137255437123730) (.fork (leaf 140848787191138354948751506) (leaf 1744981)))) (.fork (.fork (leaf 46734814781461) (.fork (leaf 64327403610181) (leaf 48933972254741))) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))))) (.fork (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 121510330785941) (.fork (leaf 134705007206597) (leaf 121510330671253)))) (.fork (.fork (leaf 134705007206549) (.fork (leaf 141453323878914215296663700) (leaf 1761367))) (.fork (leaf 47834326425623) (.fork (leaf 65427317907527) (leaf 65426780905495))))) (.fork (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038389123694614)))) (.fork (.fork (leaf 135804653068487) (.fork (leaf 122609976533143) (leaf 135804653068439))) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))))))) (.fork (.fork (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882133)))) (.fork (.fork (leaf 48934106603545) (.fork (leaf 66526426882121) (leaf 48934106505241))) (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 48933972287513))))) (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526426767385)) (.fork (leaf 103972048137830297584173128) (.fork (leaf 103971162662587912732344344) (leaf 103972048137830297584173080)))) (.fork (.fork (leaf 103972048137830297584074776) (.fork (leaf 103972048137830297449857048) (leaf 123709622509781))) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721)))))) (.fork (.fork (.fork (.fork (leaf 136903762043081) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026697)))) (.fork (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (leaf 136903761928345) (.fork (leaf 138003542139035) (leaf 1810525))))) (.fork (.fork (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718491165))) (.fork (leaf 105181121531399715726983244) (.fork (leaf 105180088500219139439820828) (leaf 105181121531399715726983196)))) (.fork (.fork (leaf 105181121531399715726917660) (.fork (leaf 123709890928845) (leaf 139103322218709))) (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139103322218653) (leaf 139103053717661)) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 105785658228184424664186958)))) (.fork (.fork (leaf 105785658228184424664121374) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (leaf 140202833862815) (.fork (leaf 144476007394360208863641758) (leaf 123710025212121))))) (.fork (.fork (.fork (leaf 123710025212113) (leaf 145080544100153216701431968)) (.fork (leaf 226) (.fork (leaf 7181475939) (leaf 7718346851)))) (.fork (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181459523))) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403)))))) (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603)))) (.fork (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331))) (.fork (leaf 15772442819) (.fork (leaf 16309313731) (leaf 16309313699))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681061) (leaf 134705544192197)))) (.fork (.fork (leaf 146289027247455171178430628) (.fork (leaf 131407277777123) (leaf 135805324288227))) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 131407143526599))))) (.fork (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 1908841) (.fork (leaf 66528037642341) (leaf 62129454227529)))) (.fork (.fork (leaf 62129454227497) (.fork (leaf 66528037642313) (leaf 66528037642281))) (.fork (leaf 62129453998121) (.fork (leaf 136904835915977) (leaf 136904835899593)))))) (.fork (.fork (.fork (.fork (leaf 147498100659037338362216616) (leaf 147497805479605312215908520)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004750229731))) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661))))) (.fork (.fork (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637))) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 110016824868412175078228012)))) (.fork (.fork (leaf 148707174052606756505026764) (.fork (leaf 1957999) (leaf 69826572574767))) (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452463) (leaf 149311710749391465442230478))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 149311194236051052899713198) (leaf 1974385)) (.fork (leaf 62129856913489) (.fork (leaf 70926084153425) (leaf 111225898279995991999184976)))) (.fork (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336))) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771))))) (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603))) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))))) (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565)))) (.fork (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 112434676557187077582389332))) (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))))) (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785108) (leaf 151125025714356761367576756))) (.fork (leaf 2023543) (.fork (leaf 69827109511255) (leaf 69827109511223))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440148023) (leaf 69826975031351)) (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415))))) (.fork (.fork (.fork (leaf 140204310192311) (leaf 151729562424653919393988790)) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (leaf 136905775456473) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615723))) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833451))))) (.fork (.fork (.fork (leaf 8523833403) (leaf 8255332459)) (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 17114833147) (.fork (leaf 16846315739) (leaf 16846315707))) (.fork (leaf 16846250203) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261)))) (.fork (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253))))) (.fork (.fork (.fork (leaf 139105067049149) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243663455)))) (.fork (.fork (leaf 69827243663423) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415)))))) (.fork (.fork (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313)))) (.fork (.fork (leaf 70926621089857) (.fork (leaf 141304358772929) (leaf 141304224555201))) (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779))))) (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4227337))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4292877) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (leaf 4227345) (.fork (leaf 4292881) (leaf 4309265))) (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733))))) (.fork (.fork (.fork (leaf 4260119) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))))) (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4292893) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4292895) (.fork (leaf 4227361) (leaf 4292897))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137))) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))) (.fork (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4243763)))) (.fork (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))) (.fork (leaf 4243765) (.fork (leaf 4358453) (leaf 4210999))))) (.fork (.fork (.fork (leaf 4260151) (leaf 4276535)) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))) (.fork (leaf 4227397) (.fork (leaf 4211015) (leaf 4260167)))))) (.fork (.fork (.fork (.fork (leaf 4276551) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4292939))) (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789))))) (.fork (.fork (.fork (leaf 4292941) (leaf 4227409)) (.fork (leaf 4292945) (.fork (leaf 4211027) (leaf 4276563)))) (.fork (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))) (.fork (leaf 4342101) (.fork (leaf 4211031) (leaf 4260183))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227417) (leaf 4276569)) (.fork (leaf 4325721) (.fork (leaf 4227421) (leaf 4243805)))) (.fork (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4292959))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4227437)))) (.fork (.fork (leaf 4243821) (.fork (leaf 4292973) (leaf 4211055))) (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4227441)))))) (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445)))) (.fork (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215))) (.fork (leaf 4276599) (.fork (leaf 4227449) (leaf 4260217))))) (.fork (.fork (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453))) (.fork (leaf 4243837) (.fork (leaf 4292989) (leaf 4292991)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069))))) (.fork (.fork (.fork (leaf 4440453) (leaf 4473221)) (.fork (leaf 4505989) (.fork (leaf 4424077) (leaf 4440461)))) (.fork (.fork (leaf 4489613) (.fork (leaf 4407695) (leaf 4456847))) (.fork (leaf 4489615) (.fork (leaf 4424081) (leaf 4456849)))))) (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857))) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631))) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4473255) (.fork (leaf 4407723) (leaf 4489643)))) (.fork (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))) (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879))))) (.fork (.fork (.fork (leaf 4489647) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4522421))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))))) (.fork (.fork (.fork (.fork (leaf 4424121) (leaf 4473273)) (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4489661)))) (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133))))) (.fork (.fork (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903))) (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755))) (.fork (leaf 4440525) (.fork (leaf 4489681) (leaf 4407763)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301)))) (.fork (.fork (leaf 4407767) (.fork (leaf 4473303) (leaf 4424157))) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4456927))))) (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4555235) (.fork (leaf 4424165) (leaf 4424169)))))) (.fork (.fork (.fork (.fork (leaf 4473321) (leaf 4506089)) (.fork (leaf 4440557) (.fork (leaf 4456943) (leaf 4489711)))) (.fork (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799))) (.fork (leaf 4456951) (.fork (leaf 4473335) (leaf 4424185))))) (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803)))) (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))) (.fork (leaf 4555259) (.fork (leaf 4407807) (leaf 4456959))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489727) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))) (.fork (leaf 11543085067) (.fork (leaf 11677319179) (leaf 12080021515))))) (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 1597451) (leaf 13422362635))) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13825064971)))))) (.fork (.fork (.fork (.fork (leaf 13825564750) (leaf 14227767307)) (.fork (leaf 14228217940) (.fork (leaf 14362001419) (leaf 14362435670)))) (.fork (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979))) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))))) (.fork (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204259) (leaf 11543085075)) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))))) (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 13825064979)))))) (.fork (.fork (.fork (.fork (leaf 13825630286) (leaf 14227767315)) (.fork (leaf 14228283476) (.fork (leaf 14362001427) (leaf 1794067)))) (.fork (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))))) (.fork (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10200834072))) (.fork (leaf 10939990040) (.fork (leaf 94568200896536) (leaf 95667712540696))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216)))) (.fork (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096))) (.fork (leaf 113259898847256) (.fork (leaf 116558433779736) (leaf 117657945423896))))) (.fork (.fork (.fork (leaf 14698086424) (leaf 123155503644696)) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432)))) (.fork (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11543085091))) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678)))))) (.fork (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363)))) (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))))) (.fork (.fork (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995))) (.fork (leaf 13825761358) (.fork (leaf 14227767331) (leaf 14228414548)))) (.fork (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 1794083))) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 876579))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (.fork (leaf 16643981347) (leaf 16644333688))) (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 100067101294636))))) (.fork (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 109962706092076) (leaf 112161729380396)))) (.fork (.fork (leaf 113261241024556) (.fork (leaf 116559775957036) (leaf 117659287601196))) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 11543666732)))))) (.fork (.fork (.fork (.fork (leaf 136350985551916) (leaf 98967723868206)) (.fork (leaf 100067235512366) (.fork (leaf 11677425710) (leaf 12550783022)))) (.fork (.fork (leaf 11677491246) (.fork (leaf 109962840309806) (leaf 112161863598126))) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926))))) (.fork (.fork (.fork (leaf 11677818926) (leaf 15772008494)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646)))) (.fork (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))) (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 112162266251316))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 117659824472116) (.fork (leaf 123157382692916) (leaf 12080472116)))) (.fork (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836))) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166))))) (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 116560447045686)))) (.fork (.fork (leaf 117659958689846) (.fork (leaf 123157516910646) (leaf 12214689846))) (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950)))))) (.fork (.fork (.fork (.fork (leaf 136351656640566) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907))) (.fork (leaf 13691740236) (.fork (leaf 13825065019) (leaf 13825957966))))) (.fork (.fork (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 14362001467))) (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 15033172027)))) (.fork (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179))) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 942139)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))) (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502))))) (.fork (.fork (.fork (leaf 14227767363) (leaf 14228676692)) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 1794115)))) (.fork (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))))) (.fork (.fork (.fork (.fork (leaf 942147) (leaf 1990723)) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379)))) (.fork (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 113263120072776))) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 14698479688))))) (.fork (.fork (.fork (leaf 123158724870216) (leaf 13422649416)) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 136352864600136) (.fork (leaf 113263388508236) (leaf 116561923440716))) (.fork (leaf 117661435084876) (.fork (leaf 14698512460) (leaf 13691084876))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13691150412) (leaf 16309125196)) (.fork (leaf 136353133035596) (.fork (leaf 116562057658446) (leaf 117661569302606)))) (.fork (.fork (leaf 14698528846) (.fork (leaf 123159127523406) (leaf 13825302606))) (.fork (leaf 15772270670) (.fork (leaf 13825368142) (leaf 16309141582))))) (.fork (.fork (.fork (leaf 136353267253326) (leaf 117661971955796)) (.fork (leaf 14698578004) (.fork (leaf 123159530176596) (leaf 14227955796)))) (.fork (.fork (leaf 15772319828) (.fork (leaf 14228021332) (leaf 16309190740))) (.fork (leaf 136353669906516) (.fork (leaf 14698594390) (leaf 123159664394326)))))) (.fork (.fork (.fork (.fork (leaf 14362173526) (leaf 15772336214)) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 136353804124246)))) (.fork (.fork (leaf 15034179680) (.fork (leaf 1794155) (leaf 1925339))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16644792440))))) (.fork (.fork (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 15033327712))) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xfff2f32213041c960740077383bf90f000f07bbc1092e47ff97969118c093b0391039fc1d548eae03ad5de087b71781d0b44077a039801005125e8fff2f1f2104009420721074b83aad1d5e0eb62f2022b580b680b6a075d21cf90ca80a3f027c02f6edb243a6d0bdd56821ffe5e112f1ca303cbbc03fce1ffe5e2203fc039ac1f3404f82eca973a50fb08bdb0c4fa3fd91a9e85b005b3816d8196c0fdf47eb21da50cdc051e091454d2aef417864bb2c04f82eba23edd0ed885b42e730ffe85b582da8bc2607d907db846d6d58d58181ffd77821ffe05f207cf01ff01fe484f82e74b76540fb485b4a9a15de703f31780d0efd764e0ef4040147ff977d908200e970755a3abc1d6c5ddf039f37654b6c63a6e1ffe5dea03fc03fcc1f340f9b2eef81da5bb2a0fff2cd1a10f03ec41cc01f9f77820fa377821ffe087a0390839281cd68e6e039d013e2eba41005125edd91428c815380ef45db44208012841d5e07580497213e0b9d285ee05ed8627d1d368eba4353235391a9e86a96ccc21488148e0caf032c832d81976085703a323a290cd20cf2068b81a200cdc0d77065d154d4245017bfb1b1073007ff9764cbb5807f8027c173a5b64761920fcc5da947d35d94aecd2172918ce8ad62ccc2e8dd0d8086c1071797651182e060c07fb93ce009f173a6bb2c07d907db813e2e7e43f2c09f174ee09f175a61fd604f8baf504f803bd03f2cb9d2d86443a801f98baf40fcb0200b73a5bb04881e073b817baebac3ffcbafc07fa07cddd7d87e7dd7482f703ffcb3921f621ffe0e6a03aa01fd11fdd75d2b3921cbabad28734075383bec1f2e07cc07f501fd8b9d285ee2e740faf877983f380800dd464204839581cb407362e74a17b81cb6dd47432b016d0b33088570c4fa1a99195e0669058701300b6c646eb6d94145181c8c85220523839990e6287284727a16928a8c2f6c39e43f2cba7a8e8f07b303d9cb9d285ee07b522f6ed8f574e91f1c05eeb9d304004497373f1102c08c70232023281d2c0e9a6e74b74301cf68b6a04bf966616d0a8bdb0c4fa361d0d8c875c4353235390d880d8e032b01490ae6cd7320657819641c74070e2ba9abe211d168d0b034401878adf60a36179b228990e8889ae053f2875828f02f6c313e875c4353219580b680caf2ccc219a410ae048e5b67225bc161c5b28b4dd0f8f2e75373b00f8858de42d1173b5236a989f45af016c80a3c0d4f47d7353443eb461e08da43e38b4c761921f1c0730b9cb5ae3432a5c8d832a5b548457972450ca4065402a202a2c2f7e86ba46bba32bc196c0cf2068581a800cb40d4f03a8173291de645be42d1053c50fd08e5f074f83dbc0fc961361ffe5cbb07f901fe81cd60eaa077f03e6c0fe807d847fb36b99b97885a2b5d3573ab39304c01d009729d1cac0e5a039a039b80e74073c4a780396db6c65b2802da039191cccd99868a301cc50b496c120b94dca142eb03ab80fb4d9d51ff75c9c2e4f36ad2d6d567351f4d6b6e1d1e0e96075381d680eb88e9a42da02c38b6c65b282c7e47fb874f81d400fcc07e4b9150faf6dab36d52d71d7064b7b085190779853c509800e5f2e0e16b69ac0c5b0742d103e3c125e8c676e30214a40a540a5603e103e1d0cac051e051b028e81d8c8f4e479db719c70e4511907b922d180f748c4e5f71558b03dd22d181ee4d11a45bd016083db41fa10cac0fcf0497b5be10a3c0a36051d01524152e5c3b445d171058b789170036201d810ec286ea06ef81c001c14071905bd15b9d0b1445a6626803138090c377c27275c395c3929ec85a984fc82dd430e1ae18970dcb7ee85821d97375c279a96ea01e7e87aa6ac4b0e1a2de2e9c00d8806d603750377c0e000e0a038c82de8b848bd6622ddb0e982e521d810ec2d6e76b742dbd1189c0bce9c3f0ad6051f0147ad8cc16041cbe5bde428c83bcc29e284c0058701618b7c2d6062d83a16881f1e5c0843e116ea03db41fa10cac05ca4633b6fe508bc57264306017480ba857204360814780d8038720ed95bf5028f01db0b7503b2e09145bf203f0d77b82e52319d4b0259ac6d3ea152409f4060c060d817480ba85720451b01b041ebe86e00377552c87d5358144b0369c21ffe5bc76b0316dad1dfc8b0e1ddd5bd60779dbca820023ffc101e0e56072d039ad1cdc5bc36b0316d50acbedb631c8d0e9f2db581f98b7300e9f03bd03dbc29e284c007c783f3c1cbe0f8e2dcf03bccb562daa92dcd21fa10cac5ba32dd396ea09e4acf55042b83c5d13ec571d4292014881d9687aa45a5d39492c0daa19d3816e7d091438729dad563556a62e9c070e40b7aa84b0ad62dcd23c290b6963c2b5b685a2b61b040047ff816041cbe5b8e4205039fc1d1e0eaa45875b7383bd03dbc29e284c00587016181de65b842d86b58303e2416881f1c07e8432b03e3cb6f20fcf0a7933b5908bc2d66ae6b0fcf0a79210d84b1e5779678bd76e8200220581d2c075a03ae36aa10cac05a2b00d0f8e2b0303e3cb6c8875407f596d52dab41d42db0c2da8087966621f56db5d6ab301f9adacc53c50fcc5b542a4ddb298a78b5258b45d6b6e1fdc5b261f5f0fff051f96d1d0e680efb03e601fd11fd40fee07d7b637d0b6258dd0fd50fff2d97a17380e6c07be07cf83fdc172c07f843eca2f6c2e48b57026b70357d0d628caf065b032b819ac3a1f42d302c38b6501fc21de614f145ed8397cb5a685a207e7dadb82d71454eccc41cd01d4e0f76b6390fff0523814881e8cd5511eb50f662d318f8787ff81d50b46a1fd20b9487e8432b016d0b61c8bae220e21db1b3308e2f4812368587c7da63ad82a2b580ea00fff2d83b5680755453c51f9f6ac61cbf6bf60980573f68a9945180a440e665b358731874f81de8b5b4875007c781f980fd08c6747ff96ba518f407fa432b016d0b330dad303b6214906d0ad74688395ae32d3196b4c1ffe5ae04292076987ff81fd1b4c63fbe0fd08fff2ce4b672c0b681da61f1f637e1ffe07d847c501f681f5e0e9b07dbdaaaad53106d4b59014f147e796ac515ac5ac96d5983e3ec6f43e1ed5e43ffc18ac5abf47b381ef10f845ab162df016d2cce43ffcb57687fa42605ab8ad5c96ad8a78c1300a78c1fa11f9e4b2a42da5ab182da07e8ac6e95599586556801f1407da07d783bbc1cb604f82c6f2168ad53d16f874d56a887d5c25dc10d4051e248dd7388457c5be87b781fa1b0b606561c9e96a4923e80b4b026016a54ae46851eae7d05190291155c87ab41300b4fa26132d4521464148e476a67788760ab91b69e1394ea09e451d068a40ec0d425461b95f646d4e86c41f3490d4829214470ae4685492d3a8984cad5030dfb0850a36051d03d5961cad5890f410f8f074fda6da8a34d11ad050fd840ea05a43432b01f980e605a6247f703ebd0b69637e0b948c676d2216670b1b8d9a5460b8183018340fb7442b968bd24503a374360214780d82070207178b6b518bc85220523815d01ebe8f4a6c42211a411b60b2a1fb705a2b3915a3b039701f681f6e0faf03ee3637db41756e20fd0da252d16168cd1fd60fee03b422daac6fd68c50b4566eeb33807e62c6e3666108781db2125e8946039c039dc1c8e8b6a021e59978200a24bd24500a3f1ea69682cb41a8440022081288128c0738073b81cc9161c599742600215c83a055652b540c37c1ccea0e0ab630fcf03f358df82d159bc83290195015160a8e0bdfa1ae91aee86bc4657832d80cb80cf206970353c0d2c59f3075d039e80fb8d9cd42d10ea6db0c6acc2125ed9da425081d601d6e0e9b42da1666110ae04c0021e01cf9b1de56a824a2026d909b4b17e0743a1d1935d03a290745229d89a621d0ab3aa072e2ce6a1688836a61e2125e85b42ce6a25180e700e772ccc2e876ba2d6670b33d619615ac05b62ba2d998acddb55a4245045be2cde01fa10b6805b205af01f591f5c851eb3650a3fb36159b62cda83b6975368b6ab0c139fa30f156062796a28f9ea6515ec66dc44a29e720c5a53dc0bd5958ac1f90b34ad60607b781fa11f9e0656ae6b58df6ccc0fb787ff83fc80ff407f42ccb87d887f583fbac6fc3ffc0f788f7e03e158e987e7963801edc0c6647ff9656d173c0b9f0304018240c140c16039c839d80eb20eb603e083fcd0980562903ff21958ae6c0ed7428f14534a28c07f259af03f69965485ea2cb3a2a680a440a47081a23d790f4886c4047d0236c0df8459b0577a247d158e066948248b3692e90ea5915de8578436202b1c155c070a02e4a2dbc170c45bf0b1d0fcb07ff963d10ca40ca60653819500a820544054581518151c17bf435d235d91aee8caf032c832d80cd20cf2033f0342c0d400d670344019681a9e593a472b01cb00e9258e90f7904004a78b64480ea0592a44c3013101c960f0a6b9b03aed0980392068a681488abfe1df209800f8e072f81fa10800892e6c89a231c08c808ca039115cd575e605220523839ed1d16874458c2a12390a22b6d41af50c2b8398584c854f02a681de65907446301c841d2e58e64c4f9191009f43a1e1f1c189f03981586013ec58fa2c6f31ff90eb8baf31d4a945189a2239ee0800892e443d821f81cbca5d60e4d04f803980397c29e28750b1db581719b8d822ac7483bcc1f1c0e9fb1b50e8f03ba03d9ac6fc24bd1ffe04a00755b4c354bca3aea161c53c60fc80f6fb1b90bdba96d58650a79161d9b1a63eae091c847a047b824f9610b54e20a3c58a302601455ca28087e842f50627d0cac551906a7a1aa5196c0cbb0337032e8245033712c53a1005125ed14628a6962a4ae6aa5d21b3ea13e813ec0578436201b300d9c06d0036d01c281c7405c960e4a1030106e5823117f05220523d88aa8a3145341f76d71c0fbd08570260161e918ac06562ba2a1488148e54a42c4b12ca9a2a651469a2d189f46a7a32d80cdc12281d1bb454ca28c588a1d4201f7937e63eeeb10cd71c03d6360543d143d5db02a1e860800892e6b3411c217fdc0cf3467b219640cb80686a9f107e845ed95598a2a63f1e09800fab6c391455ec354e8dd1b0ea7b20362038e8200c36a72c3401fa1a2a81d9a17b64b2a421e335c832a585b85ed87e88bdfb5be5aaa635deb0bc11b58afb0b0708da821ae891419480a880a8b0bdfa1ae91aee8caf065b033c81a1606a0032d0353c0fd087e607e78627cb080b37123220de6c62fc09b65c1b06ba041c004c0ae4d583642600984c6302379a04db26aa8706c57264d7420e087ff8130096548b5a6c1521490148e476a43b0325117428317d09b145c24200a172915560556040d9582c3b2425ac45741488148e0746474536054313e4d2b64a2019e92f7e0cb672710cba4d2a25818353235391a9e86a9465781964196c0cbb0334819c019e406a00344019b819755d86125c8c666bf121498149c0a4f03950395c1d1c0748077381ec41ef40f7f031b01ed1098057e9428c814900a440a4703b121e991e74d46a021b116f9169f59beacd2d46a2b04916f90f708b4b2b35076287798397caf90851907c715f440e60051e026015800afac0e9b8b8f05ee22bea1d4061cad66a0ecd0e76075b03ed90980560003f9358240a3c57b51fb50c666bcf22e780c100609060b039d80eb20eb607db21300af68560003f934dd4ac1245be47ed22d2cacd43b5e125c852402910291c1dae8f5e43d234dd4086c52af22df34a49195c865a4657832d80cd20d0b0337048a09a98d73ba5230f8e063335dfd17cc05f405f5039bc0eac0eaf05cb01f65098005ee283da357d0d6086b1465781964196c0cae067f034bc0cf4261304db213699a7057264f442117a6e9c3ead0bdc0e9f2bba90ceab3515801870c2d2cad6a852229ca07aa857b0e7e94b0226132b5401cc00ea004c02bb3148d40eccd6b542910291c9ae23d5a0a48566a2b7a3580009f4c38e0800892e47ff8eabdaa6a048e423d023dc11f4093e440ba16a916e40a5b8df304014497a2ba80c648e2f471b21b041b1c06c006d78da1508cc08ce89ad36d90d81073007ff95d050cac3f2a29e28f6f0587573cab540c37d07041301a3bc2359776c1488148f34ae723a3ac9ae37052474675663462b03f3ab934319d6d0ab6be43602361d5f1086c10362031281c5e0e3a18330c7e877983e3809f00f6e07c781deab8ec18041c3e0e2f607556f88ce554d2313f092e6b0b821a8723a045a422caeb9cae10989f43532353d195e0cb60330019a40cdc5136483181299d3dc1001125cbcbd12c792cb919e48cf3467b232bc0cb2065c03308335eac7c17299024319e1517039e15ac567b2b730397cadd2d6ed6b0009ec8add6b87202f5511f82f70c396595523a97245152ea84b59d20b0d44e237873b1e162e566a2b5e15b450e6c075603b5217b896548b4b03f8210d8ac0027b2247521b100dd40ddf0380038280e334bc61cbe0766421b03a7c0bdc4b2a6b5ea2d2cac0048ea436201ba81bbe0700070501c646fd2d69027340147a918d5aee5954215eb5d42d2c7e3c397cad6685ee259521d991696548a1f8f48ea43620361c0dd40ddf0380038280e3256746b4015a843b353c5d2f7e86ba46bba32bc196c0cf28dd90b4b02f715a5d6fd2d69005bd15a540f54874e051bd39485bd01f794b02560507e3a3a7c24515a2a0b948c4e1b7a31699090c566e9e8f051e291a948c509b489b6450d137212f7e86ba4b8ed3d983ab01da9169605ee297887f082c08160891d486c406c38397cace605ee9655056e2b382e1ca76e52ddea12d487c20042f380c300c372941279b82455601aa450f73868ba3469195e0cb6065747c8ab2821de80fd0d65aacb9040042049581872dc3e38ac0c3eae15ac56535bea123a90d8806fc0388494d85870e8dd270923aa0ef40ef32b18958d0ac7887b103e701f401f4e87c4432a02f6809f056411c9b8ec782d495641ab22858222ca8f8b83f421950ac0c0e5b027c028f8236b581e9e4d2caa0aa40f8a6b0307d4856b1589cac4056282b15358a57486391a74863b6a0ca9455e74863b1e0914562303ea02c3a68a419501cbe561e4200b58742e543e3ab0d42aac0aac37d42f472dce05edd155857b5528aab3a627d0d4c8d4f4354a32bc196c0cbb0332019b81974ff7e747a3e2e1f14b7d48ff105ee05a347fea79347fe856b55fe866fade5519760d7a2f7f0b66a2390b2ba91542b40ee50c56032a02f681de60c6647ff95751181e06080304818e40c740739073b01d641d6c078403e081f480fec07fc05cb831a818dc0ff36aec03b5d12fe55da22df216889efeb11f6acf9404009f1408213e40b07ab3b0a3f02d490a3809812caa1ffe55bd42f901cd81cde0756075781e040f7c0f9f07f503fdc0ff0d5c52adc876a84bf822bc8b7c85a2188e33df9a02004f8a04555b907ff83f290fc956e2115f44fe1f56bb4207b7813e00ecc873003a855a982302319d1b3c86d143608362c1c6e0e168e7d0fcf072f83e3cab42077a03f312ca9ab3f3df20b4408af8aa91006680bcf1eaaca8315d1adc86b8536e232bc196c0432a10905a202d48c47da2383b5ea92a1e2a0b52e8fea26c84980253144de4d7c3138121555fe0b948c4e0485155fc70e4092b688fa36a95f4c8bce6d8105ca436021b095f3e86c106c3017441b540e2f06ef14f6d12548a0f616952056ab7097190ab135ba6f8c0c0e42fc042c99adc7192160c0977a2570b069363555b02d312370919a42cb062da3169743e8c3e0679232bd441c48a10b4c0cda4657835b818b68c5a461f27ad865b019699b8c627d0d4c8d4e46a7a1aa5195e0659065b032ec0cd20cf2068b81a200cdc0d77065d048a02f7e33712a9a8123911ee047a1842841b5135e8a5b050f0a8f8200224b908d808d6040ba24f9134c25c844ff89af8200a28b90a2c842a1355551d2a91154810cac54dd454dd14f872b03d9aa8ad53781f4e073caa2b0774077d95464a9bc3c2a0cac54dd6897a2a6e687d53e81ede550c428c828f8aa1c8656a9fb2dce44bfbd75aa6d15419153654dd2a6f03fbea80d53f4a9bc0fef076d225fc780885ea25953190a69d45cf4752c86c4a25f051e07b7d4ee866b8123911ee047a040ba24f9132c0a5b0547a286c50355368a9c08a9b1fb3a1b101b0e06fc070d81c6467903a5642f501fa10ca9533ea9ba07e8432a54d38497a319d16dd24420ca40550032b1534c1fde3c0442f5514085edd4cf82d2336e9568336e85ed8ffb83f203e381de60f6e2a5da39681d2c074c07b383e7c0fa454be03b2228fc09f054b605bd07c98245025fc147d528e147c0f6f03bd152940ea152ba0b5048cd21658100166e246f320d0952b040bc397c09814556918c84ba025c048a182040cda465791d083a801301fc8c1d991f1e549e0779010f28aace9c00ef43685a2ab549845b502d7c7d743b290b5c3b3e16d41d9a1de60f8e072f916f9160e512924b403a7c2e6810aa289ed134862b03a7ca71a86c4036d0371c0dcc0de706f5838381c4e0e3a039014f9d1c5e8718471b21b041b0c0d8e0360036980dd206ee06f9037fc0e08070c0376036bca8d285ee1f5705ee0f690e5f07b7813e00ea00fab47b703e3896548fcb02e52319918ced429430401824182c441d076ba10d8169e051e07ed2e8e50c78062405c513f2d0b7c04ae029f01945a88805d84200b09e508180412a88132e745ff012189ace1e6a0b94860102e881868a72685690300216480b4284fa0479012180aa28f5e44fd846748b360a1703d234abc9e5404da44d310adaa122215c086c2faa0ecd37c40ecd05860633b4fec18fc8649031202e280800c41d16a00963ca46a04da44db3501d9f9685be029f109e50ca2841205fd0205d5c6a09a6291d34f64195e0d5f2131092f42e5217090b14093f0c5622cfda726856805e78243d0a78194618ce863c220e8b500125eb6d54633ae8e40c900c8f291a81369136c84d004c794fa4a3f08c4e27fd09f61cb4c5b8872f81d401edc0fab47b7817b809f00fcb07e703e3896548586a79906325848d398835d235d91aee8caf032c832d819e4067806a7826d909b49aaa289f09a782e52319d219ca581130994e6c0c62863045df94e61179453b803b322d3c1f8c8618063f22e282274853e9f970c6769d803d59a76653b118fd0b8a029e113a83230c678633a28d8928817bf289733c5c9eaa4ed51c39210e81176079643c621b0173f28a6a03608322c0c3206de04cfd160862703d59146d4e520b94860102ec2a8a82f8d2512908c10050c480b8a02cf22cfd10ac15a61b0e06d60375037681bbe07000703838281c360719027c01729a67a85ea1bf4818c50c648c4b0627018380bb08c361be514dd10bdc3eda42ae04014497b4d7d08cc08ce039081d201d36875243a323a2989ac191e428d01cf90d528b4f046d832ec6f9906720bdc0f6a072d81ed00fac87a9479f21468a684189f43532353d195e0cb603348342c0cdc534b07652e1ca88fc24b911b612280247211e811ee093e58428296c505c215ca23e0eca4c4fa40fd9b8c397ca6128857299403da80f880fb603ec81ed01d364b2a47ff816188b8e0faa6792a96042f7eb371035d27d0c2d643e38a1e40fce0497231994c268436042f819610cb206680344035aca61a530e452582938149e093a031c01d89a2b008ff03d3228d80c44289a4b02433a0802892f42330125839f41005125e85ca697921198119c046803a403a5c1d5e0eb6074db13580e7c851e297a01d496fd2cf9c02ec2312e89042d3c81cee502a37f4bc20f7d47820b0c0f6f28f003e389654ad400200a172918cc8c676940a18200c120c16031d03ed91dae8b4f07ed2dfa5a50c09fb07af316700f349e9b295e94059186e515b086a218c10bc206241bcf2285d18fc85480477038dd0e388e3b4208a1b041b0c0d8b037a0373c1c4c06e42796271da6a401e91a54052af04db21369a5248cae4657819a41a160d5f030322fea6b34100119e48cf3467b232bc0cb2065c0657033681a1e0686066b848a09a98cd3f6f970541054714a44a5248cf24679a33d9195e0659032e033681a1e0686066bd287a2be04008657219610cb48caf032c832d80cd20d0b0344019b83e33353270648c4e0318218600b7c5b720800840142e5348c514340c4e1b7a31699121c0631431822f380822841207b70963c102ed23504db213692148042629319499da4aad2649eab0faa478b2c37d0995111618ce84de04fb149541e54ce5c2103229d80b1409fa4283113400c32455f18fd523a4657819d81a16068e03488355c1abe513e52e32353d0d508bbb065b0197013348d770685013f82f7e2a1f13cda1819181cb8ff1be78c6545fbc1a980d74513e4bdf8e4f47dd433c9195e06ba0bdfd20d8200224b918ccd1f847ab32510a422852605270293c0c6c07b443b122d3c0f70b7e966a403ce97fdc47084679233cd195e0659068781a180d68508a42360245c102e89a60a23258f0bdf94834a40a3eae19e4867a4657832d80d4c06b10607240d47dd41001136c84da5bcd226980d4c8d4e440ba32bc0cb2041803488347c85443db84b1e51eb03d4a3c3d9dae97bf435d235dd195e0cb606790353cd74d25102f7e51e71c35878c8679219e9195e0cb6035301ac475ea1e32173607d943b5341ed9654851e05a78357d0d628fd74657832d86fd28cae033d026d909b4d1cb07adb471070d61e3a0802c5a6448713970082287984209119b820023d6d9a9009a615328f47820021228a3428b9b03df01f65a0f6d11c28ac0357d0d628f5b4657832d8146c0cae033d026d909b4b86b02688269841c0078e5c3901e61102eb194276d826587a3c3e380802b8720495a1259658c08f204850121008d2058a0208b134008240474020d0c2400b0c0f6f259533c955f2cd15d46530329c0a820544036c236d90d820d8b06cf037280de806e428af945dd13ec0a6a13272154560aa22fa125c8c6668b82293c0f4c8788507525f28633231dd0d7486bc67a8b2510195e065c027601e711e1e87aa433f033ec09900bf65a9709f613af0c66430431898633ac4b063f417290c320a679a8b090a8b4d0bdb051f1343a59541959d79c13004f64e8de11b608fa6d9d3a9643623f6793d913d29746e06c4037e0386c6780fb126d4e86c406c381bf01c363a376d6d4d3a96550bda9e974d98080106a64354a32bc19760cba932148e2a25f08466dd304006899892ea4083af5849f2112912be082a6dd33f67780b0f6f03f2041aa792c96042367241619b4866e4657832d81abe0d4f15873af5a4adb24324c9c17982d04c4b061e437ab6ff30b17072f83dbe88bc23ac186ec0e20fcc5018259b142210bdc50f92884a1464a21a0ef3a04105ce03ab03fe9a0432caa726ed0fe07e714081080084c204c30261c1dce0f0a451f42af82e701d581ff4cb2a432a5022862b014906eb8b99f2878a17380eac2e2ca0f70400685a21308130c0987077383c18100e086b02c301de174008adb28629437914740a3603b8341b83b950abc7402b1941ccc833c919e6867a6828832bc0cb20cb6024b234a80d74066106978351c0d620469047585efc0ee0b1a546072296d7a143ffc1656312c279da2d5d1b5486d6435021a850d8206c40657832d80db006ba035885efe841d2ca91f9c0e9f04972172918cc8fff03008984d08680cae432d232bc196c0cce068581a801ace0d7705aba2caca0624f264653815102f7e8a4f049b0237ca1140f3a44758bcf1186e04965b70236b9a0f285e006c582f2c0e2217c66da80c2b63230ef32814231580a4941ea195d3c8a0c0c8bfa1d430dba19f968b7b031209ba53db4f290633417ba839436a91b5e86c106c701c301c6e0e366fef4b2a47e583f381edd41aa5e788c4a080f21b11d1cc3a7c1ffe5032454585efd4b1e06ba46bb235dd92880caf032c832d819e406910350019e01a9e09b6426d26aa816ae89a742e8215926cb424bd1b548dab46d7a1b041b0c0d8e036c037fc0e180e37071f0365c1c6c0947458b09ba4632ed03a447513cc484d227499cd705ca4633b3e70592c05d8463f2311c0b9063ca9e4a8a3a051b0cb3c746286c407ab21e815e788c4a7473502043ab03fe90ca80bda2595228fa792c1952792c31990bdc4f7c6595218e80eb207fe451f4f7da80850019c910e3a86332182018cc8c1603d22e1bc78fd402c18ceb87246c3a1b11d1c42e2870e486c246c3a9ec91b0c06c4045b836e8215f3f2e9fea8eff078301df19ff4865602924fe9878522f681694418905bd0778a7f8215380a484fcf27f6cfada7f593f359fd407fe67bfcfc9a7e7a195870e4843a043781b010d848d8746c521b190d820d8603620362c1b1c0daa0381038bc1b740e3f036d038e86d4e87010387022dc08bc0b169f590ffa67bf4fc9a7e42195a7c8424bd0db45c7a17b52caa70e4843a043781b010d848d8746c521b190d820d8603620362c1b1c0daa0381038bc1b740e3f036d038e86d4e87010387022dc08bc0b1627d6017ba7be424bd0b948c6767cca24989f3805d85848b3e4416f637f01845a31f90b90063144b3913a82e52186862f42caa125ec4d644738251d16f605c81800215204b753ddc497d3e381edf2cda10ae4f82452583a3c0f7c07c103dd23e1d17b40b4a22aa24659e8cc46d49654b2d60fd132d30ffd32d11ff506549e4708af22df33d5910ae2ded9eed04822e3d0f6e03f303a7c8c8407e845a502d380ef407665c392361d0d884f644523116f05a9807a0678b476887e323f1d6d4e8581022f022dc219ccf5512c793c5c0f18879657aa229a8808c1dea7aa525a279d4b7b40fcc46429e4d06ba46bbb2510195e0cb6220f879282d4c57d836d01c281c750362125e86304717a1c650d8206c4036c038dc0e140947606c216f83f64bd899634984e76bc16a2469417a817b60c5e1ffd3af3045783ead9dd116fa0802892f436001b61b5c45ced597417290c03283214b608d602472e9f028243a7c9cd40f6e07e74f20833705cd2495c3ead1f973c6e0cac4b37259b3175a73d13bb918ac4f070ecd46787d7f49441ff70df8c181c86066384233c919eccd6e4657819700d4c0d5b06b9042cdc9553bed0b0c3a701e02a1b100dac4eff27344efc854b82a687acc0b7a62eb2d4c276a8e4dd0a420a4607dd296044c2607a047ab2df8c181c85f89cbb4ed642c093b79152e0a9a03b3325840fd0b75c16a62f0150d880fc6436b02d187acc3f1e0eccc76b22a5b93782990deb16ec206246f23380a71ed4ed04d6c243004c2609f61ec3078ca763243004c260766633c0fafc0fd08fba429236c1a7620ecf83f433b0c3b342d1876741490726eb1941b609152d219ca58103cb2984c61be078c674cb3ac49d568e3a438f21b101b1ce7ee0dacc99e036201e818b0cb7e35b5d04014495a125911d608ea03d02df8c0c0c8bfa22c321b101b0e397d4208a1b651b0c0dcf18cea7038200a319d9ce08fc6436202d181b0e06d2036b01c001c14071907e3a24ad092c858a18960bfa85f2cc4d0023c21e810db08c7e420e010686fc606c10535030391b94dfaa0a9c065627398de911db48b2b259b317185a703f19966c1d9a125e86da06f5838386332251e113c22fa1f9c42079cc70c6755a310fa40b928b7e2f034e6007d5a16a43f4431580cac0f6e9cb74d6e8e110a768b2f4de442c083f2c1f568b4f05a5939485a98ba7088711c2d23259392d150e04ba09142df74d65d38510bb2380c465b033e81a340d7727188136919e48caf26f783d590b94852216a62d9ec354a05ca5b3d8f0159c5c85d8436202f380e3218c609a004d116a6217296cf63a701e02a17610d8806ea06ef81c001c14071907ab214880c4c0fc74200b1699090c090e0208a113087de8549054b89e6d09fc97a20800cdf14268813488ae04d6e02e8226d986b4b08504170e0e4091c88f216a62f0159bec86c403750377c0e000e0a038c83f1d8b4c0c4b03ce23c3d1eaecd480c633c054362137c89be03c3e6de83f1e9adc136a13ed165618cc84d1053702a3d9bcc0c7753bea2fec245e181220400a5f4b770fab45a782d2c9ba8b5701f1c848a119b4866e52e2a32bc196c0cf206a7813699b4e17421f97372e0800c57608cda1e390830082b04fb1165577dd3654136c84da5f1c936899b4e05d0435323539195e06590334819d81a2e068e03488357c1a3e06ae0607336d49b5215c208008c66420c0205d1574c35a042502fd80bfc848e44cd21931d27c1001084c2b2e08008bb705dd81330379ae8f20800b7d303032b8d41abec64b0657833bc0d4c09a742e821098177615c219e4867a467b233dd195e0cb6032e032ec19b40ce6068f01a981ab606ba068d01ac419ae0694060721819216604004497231999adc85fe45db01930192e05704547a2b2d0848084b0247212c89c9426d909b489a661190cf2433d232bc196c06a6035885c902e8516707af41001125ccd3c436201ba81bb407191bf4b34f49a900f5e44fd81e91134c4d43040ba19610cb48659065b01a200cdc122826a62245c11acc39e091c8504423d0296c833c1729186e0532086a21785bcf4263c132c07a4461bafb584d3023dd79b429d9c1941c80726ade8215ac4d0e9a6704004523814881e8eba091eb7112005874d2f829904449db753475153407e85d79cd289bcd8cdc462fc1e725f0086c406c381bf01c3633c01b5b01d991f8cbec402d20fc783f42ebcc752a3a9643620da9c0ecc8fc742d20fc6a47521b10752c1fa21d4c85a40ea306c4752d0c56027c03f2c1f9c0e9f2669a1538153e1006471ba38e90e3c86c10362036381b3c0daa06c3836dc99b8858107b701005125ec4bc25080118908c2bf4747dd21d998c964bfe02d313030981c8caf06b7130550d528cbb065d0cdc4136c84da61ad213308ae0041216af078ca66c82c3889783eea161c0f6e25080fd1d0eccc64b7d7f4c7c05871330d0b4c05a807b703f191f8eb6a745bd09ec80d880fba436b01be80df9310e99528b171b53a2de80d880d87036b01be80df80fba47b712ce00ecccc466627b310c1f8ec60c64aa0188009a20a9a054b01e8196e84c568f314b6e2650a361d4f6406c419ae2be01153525861f74cc9146fb21bf11bf486c103620362c0db02f8046d702a681edc0fc643b32bea9fc64319918ce8f6e07e321d997ec23f8c5f8892dc10f2c8a9a052311da172222d3e03d0217256dca8b8a061f8c8c863f4160496f08af625e322c5c6d4e86c406c381b580df406fc07b71310c98884c4f66232286809a20fc743b3245f892a8460c43d022a68152c4b74262b11e61195c8658465ba32bc0cb2065c06b701a201a15313a19e4867a4657832d80d4c06b1081aa614a5bb0796a6232134414dc062013e8218b10a24850013ef076663b4460c82d30fc78200224b918cc8b2b25bb01e5997aac64b25ff13030981c8caf033481a281a2e0d2e06b7130551a9c8d4f4354a1964196c0cbb0334019b81a560cba091402bcc66e2435a44db24290132c082e0264810601056048e424021260219a853146438191057f519110cb0865a432c832d81ad60d7798090cae035346448679233d9195e065c0353035a80d740d72081a8181121268bfb094f831183164319909a20a6e1bdd048a097ca8cf24679a19e9195e0659065b032b80d4c06ba035f0346866e210350547a181117f60c77604d014c112c49f4109b4b371448d032b90cb08cb74657819640cb80d17034403428151eb37544ff09f787ff81d9916accb7064aa01a810d448a9a054b11da10f408caf032e032b819ed1e62125e8f6e25dda37d90df886c1036201b600e1405c95d474b2ba5dca9eca595d2cb096568fc643b332dc115340a96052311da10f40ab46061312e2c97188caf06570343c0d744b9f4679a33d90cb2065c035f01a881ae52e0e18cc8c6763cc0de690f2caaaa02e4a2e2818fc8c7f063ba30fc0a70062c6486835bd0cb2308506ab40698355406a83532353d195e0cb60350035b81af60d77063323ffc96568b2b05ab21d9996e08a4623b421e818edac6e696e28b7a1f7504fa1c88c7d884cb8184822ee9f4296dc3eea0802bee7125f040142e52f0157808ba701b3d81b100d9206d2037e01c001c14476742c502a5c153404fa23048cd71969c05d85328a2f2c0bcc055e02d021045109e0b7e05bf82bfc221e22fe080285ca4633a2efc0bc005e102bb22b380822844c020f22df816fe110f0477a22fd6f3c97b245c5918790b9286282e030f6e4b03054e6f43054e0803238dd1c74871e436081b101b1ce7f25ed6c91f136d05a81f8d31641f8d47fe4329015280a9c0a9f08032195819540e37438e238e90e3c86c106c301b101b1c0d9e06d5037d81c3e0dde06c38386c1b6e4a7342c092ad913e40b0725781202c1d3e07e847e581de8147c0fce2581a3dba488c3db8919a42cb257c12bf15f7c3a6495870eca44bb85c1c814b24669570b12c17df0e5f474c8493e62b60f8ec3d04215c929a077a0200224b995c488c70232024ec0eac075903ae3254094a439ee95b207fe07fd03e1893da848a04bb8b7388af722f295a20a3e256223ed96244b685076ba25de46e45c910fb28d5f4358ada14195e0cb603b5228f8195c0cd6033d025ddd0fd2b047d5c1ea5928a3cfa125c8c665b42828f895708526052701d8912ef23c60ecc897792374ab462df494d874f813e0125ecaa1477501e101e16c5be0777b06981dbeca1e023121185147c4a1c4bac224ad0954b58295148857254c12a688b7c3a37254b07dca2df0e8dc7db516f8746e1f668b7c3a371c3901ed01d948a3e20d3b0b2c919a46f323a092a143d4c3f382240bf7003b3228fe53ad29fd24508cda52e2a32bc1add253a0b94c8dc0248ae87d18b488f2030f0146109a8324e8ac10f6e1531bf4786333294d0c100609031c818e80eb2078403e902e5c18d407fe462ba35b9195e0cae066d129588b7c45b707db2e8dc94200b0e158503b5d0f34922804f748dc84f905cd04bd724ee1d3f294612ef23b218ccca3845f302f9c18ec078107cf83fe9180e8d5f4358a32bc196c0cae066d033580cf408af22df01f65746e4a1003b5228fc09f0fe6e09f04a0b07b7128c98b7c37d4929b4a1b4785b16f81dde8b0e20d303b7d218010bd135612878147c39fd24668fe6c7a9840a303af23bdd5a9c1dc608780a3e1531875ea50a2e8dc8afa07dc5c3903b295b9d2456941e848a22df12735161cffc60ecc87e8451fc91585e50bffa4fba3ba80f640f86650101d8912ee0a3f248bc8f4a4fd8125962583a641cbe925b008d2c6aa10ae368503da228f9ca052754935449eb47c79276493cc49b524f6b26c8147d25ba1db4b6850fb90f8f24ec9279d15ad273e939ab9322486125e82e68499064b8232bc1a4c86a6065b01ac4181cc9910fd10977028f0f5548af722f610ae496224df821a8938449cd5e2112439e9d43bbc1d9487dc58960bef874c8397d03d4a3cf90fac851a7fcd10aa575dabc543f4410050b948aab02ab01f190fa8c9b007c5242a95e2abaee1ddebbe40785af109e8cd258a4d542c29dfdc1001195c0cc6066d1234040bc960493408a8e0bdfa1ae91af48caf065d8199019bee8c2920ab7952e69092f46d5236ad0dac86c106c301b100db0070606f5916484a3c2a28146d263a5cea17420cc8069192e104005dcb0e53d726449704348a34990d288caf065b032ec19de06a60358833dc181c85d045db81365108e269e19b4866e466fa32bc196c0cbb03488357c1a9e0d7a32e50ae6649705729ca00fe343ee41470147607a6480f0f3a8657232e9195e0cbb06af81aa5d7ac96052f5c24bd0d80a1e04a95a1b040968c4a2232c086b1e5e85cd07280b91d1d7917bf852311830092cc02812570e961b428e9a98c90c5b8200a17290c020aab02ab02e98175441a81f15456c7c7706ba46bba32bc196c0cf2032d48d398e803d5d81281eb21adc8d6f435c232bc0cb20cb60657033680d580cca03588e8c0754d24720800845a646a04598665019b81ab40d5e03588116908b290911d180eb3417ee05fe18150400422d2f3e422cc2fdc607515ec836b22f266aec86109250d175ea548ffa16589cc8919a3a4e7f3742cb4bd73a8c5b3db3c098260fab993684008657232e9195e0cbb03488357c0d5265c24b0249004657819906f2ae8c219b5204e1a2e8d1a468da32bc196c065c0657033581996049164780492849723199149c97c27c382a3e0800845a422ca20a8b2b428fc919a247e1bd6070a02e4a24bd18ceba34488f21941399c1b100e3206324318a30d80c3263221adc8d7246b9a32bc0cb80cbb0657033d9eab41059cb0c353dbcd419507ec2f532125c893e444325908334a19b1195e0cbb06b98316d5434a20e125c84924248a235c11e6093e466d232bc2856174290532262125c8b0624149226184901c2d22ac212459148119b61ad032d83596066206651229987fcc10b046b824f90894095f08b10400641ec7ff8200224b9105c082a0235026d94b8a093e433d2257c196c0cca08b10400643a219a50cd48cd6466ba32bc0cb20cb6032e032b8198c0cef03530356c0cc20cee0665033d86f3609b6426d32158686a0400463326bbc102e899a442382edc08b086044225217f90c989686080084924248b2185195c8658432d232bc0cb20cb60679019e00cdc09b6426d32141105c084a102a89a782002e87d19e4867a4657832d819b40cca2428320f411b51ffe0800892e44250205d105639fe08b104004497212490922c8384657832b87f368cf3433d21964196c0ccf0665120f4127c847144af820a822c41001125c84a602350595822c41001125c86640667033c87f3689b6426d21961105c084a032c811c5198e04984b7b040044972eabc900c481902492124511ac046c20810205d215a8cae44af812c0195e96820cd28cd7465781970195c0cf662ff257774610c36030cb7ec86afa3599195e0cbb03333aa68200a17291556055602bb0f8a8264026d94b8a0cf2465786bbc195ce5de8204205e115e45be03bd03a7c1f9c0f8f8fc3092f421e015d92f468df646fba1bf11bf48a9a04fb01b041b0c06c406c581b601c6e0d97036801c281b5c05c9424b2255cbe3d1be10a320a9a054b03ead161c473c07e583dba3e64100518cead3e20d60172508228b7b055f85c6918fca65105c5056aa3b2813e08f8c843c0ecd06a6033d379a97c02ad180d880d87036901b580df8476723b42b5b58596456c03b3229180f40a83e07dd224bd18cc8c6763c603f1d8f300796569f0172517140b8b063f231fc0b800b7b1436831dd128e8fc6461f81b6118b486c106b723678195e2d6c0353101103c641001080284ec026889f41132c04c8040ba1e31107c263e535304119939a18801adc8d6f435c232bc0cb20cb6069b034f80d4c0d560358901a80b100fc663ba81e59206a04d1030229f41132e424e0802ad3e20d60172508228b860b8d22b1c2cc42fcc0a5cbfd20a481fa20ec285221db53c810ecd040162e6c3ef8245013e08ea22f8043620361c0df80e1b23ab81fa1541ec2cb23798c5f63a141488678036b61f6203f1d6cd63f1a10ae3a3746c3a9ec80d8836a723a283f1d81a44746429107e89b358f57a16591bcc8e80383462b6379ba0510c9cc7e3c172516f65e060ca8054402a302a381f96472247c3214900a44076243d331cb110ae3a375a1a09ec87b9cbe010d880d87037e0386c678036b61f6201ee16ad43dce2f7e86ba46bba32bc196c066906790342c0cb40d4f20da91c4910ae043c026d2e8444db4be010d880d8716b3119610a420a4603d823d2d8e0a04da44db22699842c10010802b17d026c21344134c3a14079ba205d0fdc841220d60411822304a9a2e3813e08ce2c6ea63758fab83532353d195e0cb60334833c80cdcfe6e1a9e6aaa161cd1de8d6c8ca6065381504151c0f6e063323f2c18ee86ba46bb235dd0d788caf032c832d80cb80669067901a040cb40d4f067d91b400f2c84fa8ce50fab420022c387410a5d21b3eae8c813ec06c4036601b400db4070a071d0f0140b92c1c942090205d8d7427d05d151aaa8200210841094049187ff0c666339213e813ec46ad463b01f652e48c57b8b8b468d42c083db80f2c8fab52e90ea546cfac5c543620f0141f748fc743c622fd88c96464d21242181166e28bfb0657219693e488caf065b029f80a7209da033f019b81aee8f76125c8c66633fa14980a500936031b018e00f688f2643c4317158c9617637bdb079647d5a2c38752a45c547e3a696a1244357d0d628caf065b01a980cf46aaa74103eae1f568b0e23272215c08783a3746c3a9ec80d8836a7232f2319917cc0be7063b03fe91fae876a432a40f287b7119608cac87665531909207f3c1950836a3b6a0ecc879647e3a3f1909f4366b488f229d939bc3dba321c1a658c921a6a1abe86b14657832d8195c06a6033d0cdc4d55519050ca81fa20fd08fcb2165918100800840142e5318388c003df5075fa3cad66e2367b1d380f01116f43c05479721b10834206c9037e0205d107c041142af011304ca205d842ec817844fea041e4234c19f82e521725167e859e438421c25121c048602f302b9c0d820d860bab017611bf606fe2307392563048fba9b53a1b101b0edb9274e03c05436201b580df8ffc28be4c6011efa8796a2ff8a98c3b34e49513ec078c45fb117dc2d008611030945f5860f818401f8c87a062e436a7862da35b91ade86b846b9235cd7ec28caf032c832d80cb80cbb066d01a980d740cfe06ab01ac419ec066c1fcd9173909f409f603cb21e3118cc8bf6030222fec21268c775b372132814be057c139d3a430ecd0b7f057f8113022e23d4f0aed08eb730f051e051f45c385870e8c83b341fa129e407665d190fab98440598856b03f3a2bec1619e02c45c1780a844c61af09bb09d31006432b038dd1c74871e43ff21b040d880d8e051f828ec1b540d8706db83b5d0f48c4fa74c905ca46270dbd10c60863142f30c2d10b4089fa461b858a8537459382a0048a1144ca3b419b70c4e226936f482c30113a1f7c1345148414c80aa2b19717fe8c02d14ee053e22b1ade581b54b35543608e2b8497a1b400db40deb1bd92251d08ac0a7a195688be87e5c571a2b209b686afa1ac5195e0cb6065741b8a2b98466d14fe78be0992112681f7455429e304d202e830acc2bde1a9a19e48cf64657819701ae40c5b462d230fd441ce82426d424bd1256b1948353118c19e50e37438f21b041b1c06f406db9155c2a8d06720cf424bd097c097a128f04c022a7216040b0c0e5f1cfd0fbaa2a08397c84103eea125e8b6b18ca0b8312eb0903459a821b1012ce0d87662904014497a2bd889b28519228f2207c0820046604670233c094004a103ac03adc18ce8a3e028f028d81d74873e43a32195816d6092a46d5236bd0d820d8e0377038dc1c6c30b405bf060717d343dbc0fcc05ca4633b1439175c0baf063d039dc8a1e86562288814783b642dac8836b6b6147c3ffa89ec8a9f032b032a819564507451f07d48200a24bd18cec4f7063f238e90d880d87227e211000883074289f0adce5c39228f8785c1dea25e428f87f7c5cf45a808a3a051f028d80e600f8f02e53137c89ce8ba705d581dc51e1697801dcd2d5d1e02adb050d880a9708b82113020643d5a10de043a03bd010050822ad5d74e10e5f039801d4226ac1490495413e00fc80f6e89950630426a382682e522e280c48059e4318a17997a4512510ca4054e054f8195819540cab2259a215c1ede077a225ea3e3e25e41f9a25a424bd1c6e871e4b89a1b041b1c0d9e06dbc17f87e79006874f83e3c89520f6f07e78319d0fcc07e843bd1127c63f43dbc894c41920ecd44a403bd38728633a361d0d880e3a07e7adba871ba1c792e26bf474360836382e0e0d9e06d5036dc730c1d9a889888572226911c91d1e0eeb07b3810d84c268ec646572196919748caf065b032ec0d540d5f06bb81aa42f7e42cb07c3a149087bc84fa04fb03c9d0f1290c0456d0174185a00b7a1ee50f8f03f303a7c0ef40fcf1d380f0150d8806d6038c810d80868085f1309a32b90cb48cba4657832d8197606aa06af835dc0d5217bf216581fa1887087664ad02149015b436a907e32db0513ec440b0f1942b685ef43ee074f910291ede2d5d07c781dea22249b24bdfc1fa10fcc0fcf02920e9c0780ac41b1c3901b10887086d2036b443683cb213e9fa35108c2f7e07e842920daa4092c8fc65b60a2a5c13ec117043c621130113644170819011e11eac84fe43d906ba46bba32bc196c0cf206a79ac69c392faa96d68ffe8717a1b040d80387276430ab60264826d919e48cf3433d232bc0cb20cb60353035580d6242d00ba143e1454705efd0d748d774657832d80cd20cf2032d0e87c3b345ef4e53c24b9195c8658465781964199c0cf2033401369136c90a4026881201610a049808e3171608c50c56032a10b2c87c00b7a87c90708470b21b041b1606d184db0e9f03b3303407e35062c3b3412281edf0f5a72f6c3da437a24091c394e5ed0de88deb5cc706f683f302de88770435f21e703f1d1d3e43601f8d3a9943620361c1d3e0f8f21df09fd418b68fc6461301de870e40fcf03d02291816fecc92868a4337077b83f6c1e5cb87254190a97054d013e813ec439145af8ea650d880d87036b036fc1bb40e9f21bd09fd418b6860e07c790e85184c0ef707ed8e1c9eb3410050b94c39b44c5026380a141dc60b948c675c390f599092c8c1b02e903d2908e8099e0a150400449730ded118e04640465824dc1d4c87515ca330b591adc8d6f4657819641a7c06a40353034ec6d3c85d0456b9721a1bc30d14866e3cba4fea0c5a462db0dac0fd28f2e478d230f80ba0a88361ad232bc09924f160800c2d60797a1741232ec35a465781008156c069108590571a1ae42d6a1ae8397e0c542bda1add0d153fad0d4a1a9c10010d4c86a94657832ec19e40cba23312d5d0ecd0400449730b2c864a432c43b322d98868c88c7046581d450ab4da021f8c840042ad0184418b68d6e46b9232bc0cb806a6067b0349c82f804da4de685719c06232d80d620d77094f8316d1adc8d724657819700d4c6b028652076645b30fc693fa90b580ecc8b5f1f8f0400449723ffc101e0806024d012701c8c8b6605af81cc51cccb1ce216b235b91ade86b846b9232bc0cb20cb6032e01a981ab60ccf069d8351c19d60d1a067b012f0136c84da42e8231991ffe055a030882edc132e0604446f016450b788634032238f8872f90bd116d61d9a857e42ef432a01d705de05efe85a2840044972231c08c808cb049b81d711cf68b6605af81d451d4cc2d646b7235bd195e0659069f01a900d4c0d3b1b4f217410ad85c8618cc8c5b462d2ce59183ec9ba85941fa218cc8bf21b3721811184e47868590be625dc6a6134657232e9195e0cbb06b701aa418b6a7bb02ed134183b12e6911f0c8b660657819500f7086a61517b396824503dba158423e8288c1001099204ca20830ef3855b04fa13ab0ede87e58397c18ccc27b45cf018200c12060a03ac83ed9851c07fe42d902d781fb487f2421b0100181f04293040ba11f00ac80b36469f3081069fc2368156c05905be4a4fa469d41001125c8654189124dac1adc8d7349fda32bc19760cae066d019b0245004915cb201fc916b640be1fb5424521338fab8200a24bd18ce86c0036c01b701c6e42690208a251d18fc890b215d04614231211301136040156a8092fa12a2217810ce0e9f07c701001102e8cae432d232e9195e0cb6065d835b81aee06a90bdf81fa123e3091a83120e9f07c710658849a07e860684247832a1039c83d007ee45ad8fe7a0e6c200832a40bba0c60c5b8200224b918cc85b205af10899102c08c702320232c09320937074d21d451d4c9a491b672db490cd2866a42c1032bc0cb20d3e0352034ec6d3c8ad7058f24e910c8216420800c209455302a9c155407c843e221f29842484b809142336919b68caf032c81a441a7e0d4a02b8a1231b4f410d8125c85714348a349d195e065c066d0335dd1b5081e102c1609cfd410d87d5c29d828b507460ee432bc0cb20669066dbf9084972466d385a0cb60337034680d6212280248a124911ec3964449f232b91974894e0657832ec151e8cf2035481369136c89db544f0a8e0bdfa1ae91aee8d7a4657832d819760669032d0462119bf02f283b4c0e71f8d0fab47e3304f9097004ba0856b0408406c41771f8f41961f570a9f08032e5f02305061d150e04ba1bee9ace8200a24bd0b94a5d212b00da9c2f8e841144ad022fd085205764577b06a90bc0070c4c3b0ac6866d033580cf4fe6e151c17bf435d235dd195e0cb60334833c80cb4e87e115639a008c305b46c870967128f05f015d717071e55040142e5218040e38abe3722308da09fd906719cb470b435964f9e0d4c8d4f4657832d80cd2066e27cf418b4bdfa1ae9832035de0fd0c0d082f10caf065b033c81a9f05f226b0174283100fba42c13a00857b417b8200224b9385a04914249223d8105c046a757504614231222a8946c5c802e8505e482ce3f1a162e0b7a1f8d0400440bb04f908f804b809142336919b6866e465781964196c0691069f8352881aa46220800c14b425d048a119b4866e4657832d80cd20cf20348834e81a8c065a069b8353c82a40817426d210988254174218cc8fff046d02ad809209aa202c49a998200304f9080408da0249219a519ae8caf032e032b80d4c346b467b379b82003042c8252866943352335d195e0659032e032b80d4c0cee067b0349c102e89b6426d2c604084c099a42ad05718200224b909248491446d8235c40aa1a9620810d1ad102e90ad4657832dd09600cce033b033c80d140d17069d01970151e89b6434e014c513348589061381568ad24100135de04924248a235c40aa41021a35a767c40bc1001125c884a047981369127c990f19e504004273220ac4e5432b90cb48caf065b019a40cdcfe420800892e43022d5c01abe86b14657832d8195c0cda066b40da8200224b9151c17bf435d235dd1af48caf065b032ec0cd2065a066f81249817c1246125e8c6745af28c382b20da790b1815c66868b7ba245104004497302fc18b68d6e46b9a4fed195e0cbb046d0235c195c0cda03360205d127c9228313b0611258308da046b93619cb20491a05c902b2057435b91ae693fb4657832ec195c0cda0336048a00922b96407e322d6c7e3c316d18b48c3e13d684b05245016ab26b140a21d57a7a598258c5b86b7235cd4ee68caf065d812e0195c066c5571092e4308014b817e60c8a45b9afb4a0472361d74e006c405b79014d7c05017480cc4073457b01e81184c327346b7235bd0d708d72465781964196c065c065701a980d0c069a067b101d50800892e44638232a014c3ffc62fe16120f40b27346b7235bd195e06590353035581f74b17d02e8217e00ab8bb06148c39254803238dd0e3c86c106c7036a81b6ee992153e0549054b82a681d3e4040436b21b10780a0b6f027d027d80f2c878c47dd22fd80c088bfb20230a9b90c2204ca02ae2a2b860f8297cafcc2968099010225d0a27d0824b224ad08d208f22011100a00f408c261939a35b91ade8caf032c834181a1e06a60343100a509f886201ff40838114dce90262fa282a08e808e618d821b041bde0df6638f0401457b0f0156cf63afd036201b480da806fa037e100300f40901e1d3229bb44c108db6442b0213c1b1631db5f1e05768200210051ffe04fe06130c9cd1adc8d6f465781964195c0686069d8351c638604784208a1290107c0856040ba15d9132c0aae0505a16450a5c16f27ee0e90e153e0a977b090cae465d232bc19760cf20354b17e852d01320505c3ffc1cbe3fda5feeac5d5168e0b0e1fbf173412f5ba309ea62fd84219c53c61ffe0fca4200224b97f18885702600fefd08c808cb04058c5a464188ea646b7235c9639c2f560657819701a3c0d3e035301ae81a4e0b364cb90aca9fc78f5314e643a4e06b721ae11ae48d735fb0832bc196c065c065d832b80d4c06b10693819b0181cadcc1fcfa10f01d36072e07c503bbc1f548f6a07d781f681f6e3a7070e53f9a5fcd8391c0e7cfe622450e87e1f5cbf901d95076403af03b181dac076c03b403b2d74e0e8de2450d03a62ea843c66b33d557a33073003a80fdad4d5810c01ea62c83062ea8b4719aca3be81f2c07f107ef03f980f74097f1fbba2a7c7dfa3e450fbd2f8043620361c0dac06fc1fb80fa01f88c1538200c97584495ab56471bc3e3c0ef43f2602603f638497a319d0db40b6e20d50f6f07e7bf5f86b72e4ec35c45cf40fcc103443620361c0df83f4218ba8f5311adc86b846b9232bc196c065c065701a980d620d2706072fd1c200c3f461cbf3f45958507969506079687d521d384c26647e7e6c3f3e08030fa8c7dd438dd722206c10797a3cad1b3c3d6217bf87869f99a401972221e5a7e5a0c0e42fc03a7c5eaebf2366b306b158e7032d81d4c06b81ea68fc8c767c13e841c0bd621e5f3a4142908291816de3f1443582c73863a0865903d121af8184c3d3e5d35a2a1d8d5c30390bf0376c1f8f04ec1356043007a988b471f7581f7962d23efd1d20a1484148c07a25b72aaa64636a85b805f9814b865be303a4c208bf60d148f545181c86b04358a1964196c0d56033d08c9d080084d2040ba1741082806116cdd04014497afb411534312c1f6c21210120c0411538b8251d0db086d94360836181b540da706f98c70c24b4319d1256972e46d522e280d820c7e436c36d89d20a40d1152c0a46036201be00e000e0a070d816287d88bec01f75040142e5215e16d1a2bbe7d780c0e482982fcd8cac10050b948d5f4358232bc0cb206a606ab0f9a40bb0a65142f302f2c0ba08aae0563216790c2205f8020602e2c6cdc05de531f0265c78742bd81d3e3e3207b7824bd18ce8f6e1f228fa6516dce9c27d043e835f442fa247c420b7a1d21a3c690a420a460d1483d5d0f42b808426881321f30c2de83f5424bd18ce8b6e05bd0a83079742de876742c5c0ecc85ca5f2d29ab07a988b470b9e8f0157808b67b1f108e90d0d880521052301c001c14058a1f3403c390f449a291f21817610bb21742184c0f5642688f9801e3684c81e9ea448d3e8417297c8605d842ec8174134521e32125e8c6745b70f8847486852105230a8300f24879143c32309809903d3d452d0357d0d60ba6b4657819640bf4ddc2152e0a9a7bc1040142e5299450bcc0bcb02af0bd542d041b908d641369134cc35a195c8cba4657832ec19e40d5f035499578b9e8f8bd1edee9c27c548a4b05bd03dc90b50f81a16f43e1d03dc0f8841e34be220797213e950646969ec3424bd089c09f61f03b17b82d43e15868ba3469195e0cb60657033580cf4e87e125c892f46332f8190a4c0528049b018d80c703dfd454d0f7b40f10af7f5ef711719ea6ae7f4749c0d6e46b9a32bc19760cae03363d9f8497231990a4c0528049b018d80c703ded7be904fa5a79092f52f881e21089c39170881224fc9cd4e4907bd4af9866e30fff02e821a991a9e8caf065b035181a5605bc0579382587c7031990fcc3dbd4304018240e72075903fb0e9c0780abc045b3d81b10678006d6037e01ff916f40654051f018b11fb48d6e46b9235cd195e065c065d832b819b40cf603360f67c7b083b5e1cbe0e9f06332f67517cc0be707f50302974e03c055e022d9ec1abe86b143620cf00195e0cb6036b01bf01ff48cae066d033580cf40b7a051f03f5d7b3e3d840ed5122802d43a1f8497a319d16dc3a701e02af0116cf606c419e001b580df80b7a1eb9a43004d583d83432a028f87b0abd4d19b8827d81e349a297aa307665ebd84018200af5d413ec07904d148f54534b40eda4495a45c108980411442b02bfc2bb4147879423b6a7ae204fa1e6f0654027d083811e5c8a3e1ea40f5881e5ebd66075fa48a1eaf41005125691704242170b98e702d1c181c8bf25eaf3d4d42d4035b91ae6b9fd0657832ec195c066c743f1193085e8efd075849afa2f7a17bf75ab04614214841182d40316d0c22bd5e195e0cae23670cda466da19b9195e0659065b0357c1adc06ae06a7bc759d31ba6b8607217e817e4c49a7a46a5eb5df5832b90cb0865a465d232bc0cb20cb6065d8357c1adc06ae06bb81aa42f7e189f0303230390fd08a3e1c952f989e8c2f47117b63d1943c081ef81feef3de1e160f8707ff3cf7832a3d1483b503b690ca80bdb051f0e474797a1734022d211657a0e8d5f4358a32bc196c0cae033d3cfc8303230394b1e3cfc4679233d9195e065c03530356c1ae4f1ce0800902257d8a20ac108e205e79ba3cb407df01f891f7e065405ed828f8797a391d0b9a0eb9c7900377303d52148474829006471ba38e90e3c86c10362036381b540db75f7d05ca4633a17c817d605f6031f03fed0f32865405ed828f8723a3cbd0b9a0116575ce089f1e4003c790f5c89f30290829d809e88dce46e7a1ba10d820d860362036a80db2befa19b4866e466fa32bc196c0cbb06af8353c1af4f28e79388cda43372337d195e0cb6065d8357c1a9e0d7a1e508f29917b60ffa313f0c665e51a2f992b0c5efc793a303a147c0fef1e4ca1b11e02c65552e2c5cd078a43c970fd1051917d931b68497a319d0ca80bdb051f0eb68723a045a422ca1108113e3c8005b70f01574e03c04436201b581b7e06fc070d8f1c90a423d5a759cb7c30679219e919ec8caf065b019701ab606b106b901819181cb92a0ba1092b43c62f1b913e61e5a7482854a02a6040191c6e871c471da1c790d820d8606c5836381b940dcf0372036dc74c83c5742af046b0157609bb04cf84e882e5299444cf005d842f089d787fd2195017b60a3e0ced2357d0d628d664657832d819760cae0677819e80ccc37716ecb3c2442f9039bc1d5e078103df03e7c1fd40ff703b523fe91f7e865405850676974e00d5f46b32da14195e0cbb1df58f01119b4066602f505cd008b28451051f25739e0883b690fa80fef073d03ae81e160ffb07c383ff80fc48b0a1d380da147808bbf402f5042f42e68ee5a77da3bf10b9a0efd0125c8459483281144127cbab908318ac38ad0438e9dfacea3174e01006471ba38e90d8206c406fb0386dd2b415d91bec86fc436081b101c6e1006748d25eb465d269508604199123268caf03532b0e83372ef9485ec3fe90ca819da46afa32bc195c97ae238cac3a125e8c67432b05cf477468a4b0294814a81cac072c03a483bac1ecc0f6703df03df80f8207c203db23b191614097f02920eb200aa2bbbd52f5a32b90cb48cba4657832d819760d5f06bb81aa42f7e189f0859bbb19da822a2815163bae433221999195e0cbb035303598313e11931d7a83c9d13e61e2608b484595dba83c9d13e607895d532eb50195e189f06afbaf582e52ee65175c0baf073b83adc0fc2876c4585025fdd93cc1300fcc0f8f772911931dba84599dbba2a6c12fe0762039f03b1c0ebc076a076b839181c8e106a436c21b691b6e86c10362036381c5e0e1b1d4b2bdf90e3c33c0042b818c976a0b368051b07619d9f81de9db7c24b920ca04511d5c8627c217aeaf20e60ed9e0b948e1b038c8bdf9678006260db206329d7a21729748cb67b03620cf000e323a8c5d510215c7496076203b503b5c1c8c3b50428c828d814742f7e431921d85748e1d8276868a8e0b9a233690cdca5c54657832d81abe0d4f0c4f83039176e47227682897f0ecd3b3f072fbb318200a24bd103e041002330233809400758075b83a790e7c8b0a02920979449541cc01f1e05ca4633aec81175e0c7b03f0a1db11614052416d6a38bd0d8206c01b4282dfd6d5cec491dd60f7e03db23b19161405241d640e5ed762a3ae70f1309f30793ae475d64c1d990a48304c0200a172975ec898b026301e081de4bae71c8e8eb240edc8459476fa227c13e63afd04f321521a3c437391b9e86c106c301c200db2071c71f307e674651a80181d0ecb42923a32835d235d91aee8caf032c832d819e40678032d0353c313ee81e75b497bf435d235dd1af48caf065b032ec0cc8065a066f81169759a1166723a045a422caeb50313e380a0ba10d4f4354a32d81976066e065d3acd92c7b2088200224b9111408874baf3ac208b306f446f5a1b040d8806c01b42ba9684972419408a23ab90c4f86b2c2b409063127d25c5127d040044972353d0d528cb6065d819b81974093e4831881783532353d0d528caf065b032ec0cd2066e065d3977822d21165111408874bb7077607b303e780fa20f8b4763ae92dd4643b6916d41f72125e86da03853684837e367d8497a97486cfa86c4036d01c280b928b8a05c5b7fa85850d9ec748cba70036201bf1d2b424bd5184319e1b0ea7b2036201f791c7405a408030da9c7ddc9c1033541001313eb91d035321aa508b28caf065d819a419741656091d0d874a95a1b100db40e3a6d870c6646afa1ac5195e0cb6035d01ae18dc42919bba4357d0d6086b14359232bc0cb20cb6032e033680d0c06b8068d8bda8316410050b9485784577a2aec0abc36ad0bb10501151f0cda53c8232bd3c3cda1516140d8743623a4683131b64836d01c281c74e3e6161c37b364313925726d04d10a290a3f05ed32c082f73a00821b017b82938971a18ce8e3a4dc33475080304924bd884919bde111e84bf89581b4fc1b59cbec1001125c8459422d211101116975e107ee8620800ba2204db21084102e8414041339a2826b06ba03554838266e23a1909b50522029201ca56f36391e740c26da09e289de4849a13284dbc1001084232776bd504005b678e8181db48a47029101d810ec289966aeb0b0e724132086ecb04004248a12491094082e102f375508010f8e0779b9fa84af8454851f273286d5036ddcbec13e1ceec24bd0b948c67436021b091b0e86c64360836180d880d8e037a0373c1c1e0e26071f81b681b8e0e3a0387031f90bb08a7b1c9a8311c0ca2b96c16e08947874f8e7691edce4fa737639a51cea09604727a396072870400449723199149c0528031c0bb7415cc857242ac8465d195e0d5f0607218195b988d4e4354a1964197606810357032e80bfc93c4102f0ca6065382a2c736a0f6e13650c6682fc0156015cc8691469321a51195e0cb6065d832b80d4c0d5b0358833dc18149aaa0bfd055829910cea068baa2685798e4ac2e8416f93d7436790da086c1036201b600dace49a0e048e064703a1b041b0c06c4036001b601b560dea07073975836081b101b1606c0036b01b445ac2125a2284125a0802892f4231211851154084f04a3a12a8493c17e17abc2d99c9345b506cf424bd18ce8529029505518248ae5c024941005125e892b424b2be49bfac1001125c88d6023613618497a24fc0a68caba18ceb7a0431e029ec6faa170a0800892e423e135b82120817820022b990ae4855802ac828e8102e842602e821a99195e067606790357c09b28c0e45fb099a9ca225cd119b4866e4657832d80d220d5f06a79970832a0e41d7abce4c822cce4fd4c26055870cb390770cb0ae652c0a6138348a3499195e0cb6035301ac48944c6519924c651988c2e2814f606240ca30664466526471195e0cb60353034996e6417e02bf431990bb405fe4325062c9bb6849698ca321a85f9013293bac1b101b0ee1ca68ee25d21b3f102d833223329195e0cb60353019e92eac10050a680a6a08752443c0d88e42e08028e3a558521b1010ec043827bb0d87023021189109cd0de72040c0e4a4ea1ac51776542e176c0bb709c08ae686332321c0c800bf3028222c6c55d4db0c2e4c2a3d13b617fa0fc838f1472b039b80e74e2fe1d3e38eb1c740c744181c8bf671cf0c0f03e081ff1c5f4c745c5ec10010ba086a64354ae015195e0cbb067901a380d220cba026d226d970d604d002648205d09a4042602b822ae9169c0b4f05a303dbc719807e6717d05ca4633a306c1fcc8f5f479b23ff95b5a876c4485029d81c5e972f14570e5f1c5138a686072174117ec0400435321aa5700a8caf065d833c80d1c0691065d01369136cb86b0264013247072881745a701098157415c229e2873007c781de9c3ac1005125e8c66446301198119c08cf03a403ad863a20c0e4303217e82804258f02e823a1d0d4c8d4f4657832d819e40d170337035dc09b489b65c35831dd09a004c804e381d190c980e8a4290029d8151e8a2b44b7848a00ddc873e4360836a8495413001d3e0fce70cf04014437810e8208c132014b409b658cf0a07820021369136c89a633df31d11c320e0142e8430390c0c85fa05fb0100108028c6642e821a991a9c86a946578196419760cf2034701a440d5c0cba026d226d9099004c9040ba83a8107c042604250e0410ae08638032482ae9169c0b4605a78e0e41eac8fc743b32dda5219c043a6dcd383603d8214807a5c1488148e1e721eac85200f4105ca42d482d3c169607fe47ed21fc96de8b7e946270c245179c0c374f3704004353235390d528caf032c832ec19e40d2e06ab8357c0d5c0cba026d226d9181c86065c080205d0992380f17ef04d20bfd0400420c020ac57dc19e82e40466e17e404ca224b0c0e430322fc8849c10010d4c86a94657832ec19e40691065d013690ae4afae379b37bc128f06315bfa06328318adfc03194239db5c4172918ce86240625b36482e52319d0c34061802ec2311c63f42fb84ebc17291c3607190318a18c91896416a1abe86b14657832d80d4c067a6303092e43532353d195e0cb6068b819b82450569a0a681546161c3e2a09f0043603032bad5be342fec1eac8a760f2d0cba23e9046c102f05ee0f890590424929d5c69dc1ac56f76c746169e3f1a0d4c86a94657832ec0cc80cf2065d3771939c0c678b8fb799866d219b9195e0cb60679019681a9ede6e5abe5d62125e86da03740251d14f4045609e92fea5fbd0e2f471b21b041b1c06c0036c036bd7d543f9d1fde0eda589610069b71229e93cfc1ba81bb409fb0a15337102e82100109b497206aeb0a676f230cda48e4232bc0bf09ce60b948c6758790c4b05fd40c7e4495a18641b548dab46d7a1b041b0c0d8e037481bb01c6c09fb03192c2444d90142a18ce86d846dba1b041b1c0e2f038f0c6003184ddb824b43c5d13e63cae2e68c8220cf80cfe5a972fbc125f376b125f0b475eaf2da804738947850d0dc240ecc8e5f6eb1040057b5a97ac4d7e269e14ec31af02a8a24ad228437ae6d4e86c4036b01c65b54c3e381de6370a6ea704c204c304d888e40dcfd095c092f43cb229d809f4319404a3ac94c0db086da436081b101b5406f40819212590aa288ea6359092e449f21290125c8c6642e821a991a9c8d4f435421aa5195e0659065b0197019760cf2068b834b81abe0678069f834ac0d380cba0303219280c980c9707e3a1e5915e60a76027d0cc9166a0b2181b87043391f568a8f530982528129604da457da269d155e056465c1052c052d815454ddc1e822804c74a6dec07664633a24286258172e4495a31f91b5486d6436081b100db80deb1b712dba914ee0648022e055185c58dbcc3b3431397a4424bd18ce890a1896024ad18fc8daa436081b61b6ac5c61b71425dc2474319d62589b864f641046184c18b20dac06fc6d59092f530b0c6786d5236ad0d820d8606ff83818162c2caa0d8238be125e972e45c5817004a3c2819177414121cf6b6ce5b6622a2db44c2479151412420cd28cd6466ba32bc196c065c035301ac41a4e65c2125eb67118cf319464a706c10377051882e52da150d8caf8846c7018992ad4251d090210460b94b3c01b590c49c2bc410054ca2b3c0055f82bbd159e10466d0a049658e6892b824b2239d6dcc24bd18ce86da0385038e80b928b7b02df366f9b42b699863323ffc166c8599464b05c48497a97944ba4367d424b224ad0d8806da03850172512ae04b4128f05660567017610ac01046151c17bf435d24f3d586cda08200c172516fe5b7e08720877082306111b360c5b83620386c0e32cf22125e8c6743862386d0d8206c4038401b681c7405c945bf82df821ce251e09940bf20bbd11742e43040044972d5a9151c05400543812e8097035701af822318118e046404650232c0e440e7f074b03ab80eb40e8b5afea215c086c0e9a45870d8d06c8e86c417c0213e81d0cb3754344219641a9c17420df80e1b038c8d9082e84cf00577c1a991a9c8caf032c8342c1adc068813550bcd10eb884d619e42a3f4148e1d120b9485d91b0d040b56c2686c40353235390df80e1b038c832bc0cb205d8469d035b80d102651535502899155c075c430f016416780060e18bd04fa12f9a3a19099404d119baa45f13e841729205a86c4037e0386c0e3205d85328a2ab86c0605114687a32bc19e40d3a1af8a7d085b78d7bc27c4074443ae2291d9e4412410cd2866a466ba32bc0cb2065c0353034ec19ec05d059b989b685dd0590872fb5e79af5230a81a1c8591465d869e826b017411854282e125c8c665ad92293c1cae074803d903dec0f80063803d3223e86b8688570217010d866e2891b03da232b90cb0865a465781964196c0d0b06b701a200cdc26aa19ba83e191e4c84fa18692291da00410016b0025f24268826980ba0b574040ba32b90cb08caf032c833c81abe06ae04db22edd4a9c1001125cb5721ac481eb81ebe0ee603a301ca40f50093e4d3086b3868180cda466da19b94b8a879243d8232bc0cb20cb6027d033c80d220d5f033c0196809b4b436040ba4621084c08db02e821e7117760a4702b88d10da06c1001125c88fa049f280d819b48caf0334833c9abc410010d4c86a94657832ec0cd20cf2065d0124109b488da04d30817846d0bcf4b90410b810cc42b618cc8c76039b01d582e4898c924510c6659c28d4a90be40c76039b039bc1d5e0f9f07fb82e5818d60f5b447d0d50910ae043619b8a1f65195c8658465ba32bc0cb2065c03348357c0d100d0a048fa5c9111b6065407a3a27dc1ff48a4719ba87a2068001e6208008491501b019a919ac8cd7432c832d80cb80d3b035a01ac419ec1724426d226d90ca809a61a030205d0c2c08da020c02dbc2c8cd41c6a12350b1a918d0d00e8c072969530857021702198086c33714657219610cb48cb7465781964196c065c03348345c1abe06880357035dc1a14350c03a301ca59e4c23e99e7c395c0e90d2a610f407216953040044972d2c5085c0866021b0d34111f434ec421f021f8093c2609427d0393909a20a6e04ef21a050d048659065b0341c0d12276e59baa13204fbc24b918ccb3714657219610cb48cb7465781964196c065c03348345c1abe06880357035dc1a14091f446b8236c69a68a4f19ba813e8793427dc2f7e338d215b072803d3013e813ec336e19b8a1e491e1e8cae432d232bc196c067e068b81a641abe066e06bb85efc697485390d401f248633242b514bc0a8f429d031dd47ba85fa04ed06049a1487d8c686804fa0df501e49358a17ab359d092e5a132215c685234744725039681cdc073a024d012700e5088fa0248a19a519ac8cd74336232bc196c065c065d833680d4c06ba0358833d81ae617bf026d226d9672c04d1039e239390ba0899705db813281c9e8c0e43932291c0b0205321a3b8cd890b040e5e45bfa7838200a95800870d0de686807ae07af83b980f501bea1a3027258682004004657033bc102e88da02492335d385a065c067b0d0d826d410010922a0360334a335919ae866c4e16832bc196c065c065d833bc0d7406b1067b0349c1ae617bf026d226d9672c07b05a1b0205d688685d045238265c3ce410010802883e021301741176e0bbb0607215c40b0207a952b0021d8208c10010804269e080088fa0248a19a519ae8caf032e032b80d4c0cf61a0904da8200224b96842319a0800892e46332cf4868228a4e052781ca80f4c88fa0248a19a519ae8caf032e032b81a1e06a6067b0bcd1134c6aa267fc3d5a195e06690bd59a969a0007a98497219504ec63396449f2235c9fdc100111b604925506a19a5132c467e15ac0b0e5a790400447d012450cd28cd6466ba19b1195e0cb6032e032ec195c06a6035d01ac419ec0d73026d226d9134c04d102e825c80132e0bb702650205d0e4c8e4a072d039b80e740e4f4727214c82f7e26aa060721cf10b020a4713b48b5714c4aaea2085c0866021b33c9848fa5efc11ae08db0856a27dd9c6c397d9dfc172967802f7e431922bbd0af085e905e385d88db305ca8200224b918cc88174657219610cb48cb7465781964196c065c03348345c1abe06880357019b81aee0d0a19cc22938149e0eea03d903dec0f8007b443d3297c15f0088fa03620247d144c88db030f03ce9148ebdfa672a88fa1ead175018b7092e448fa235c11b609f70bdf824f91eac8c6659ba829bc144c8a8f4310831dd190ea54e0800892e44638232c0eac2b0d4334a19a9195e06590353034ec16de0b1f458f217702e8429b809a2bcd217740bbb0b21040042170219840bc10010d529bea465d810b810cc7a720b948c674313031280bb08c2f18fd092e43da03a681cb624fa1fb485a40fe533590767216983f4c2d1c0b503b3e12ee11b309230c67581f217090c7806466665092f56d5844790d880d87036901b581c5c04964495ab6e4663084014497a319d605cb330448309bb4090404b4023c217250834070946c3037986662863c06470c2443154b65c535c24bd18ce8947436c21b650d820d8603840383c0b928b3b03270b8e990d0cc490b02111e43620361c0dac04964495acc58125ead5702a8a9a213c8c24bd12ce094756ac86d883f421950652a8ef31962a24bd66060947436c21b690d8206c406d50361c658ccb5608028c6756d421b101b760e3a03900447916f4319742a40cb5561e42f62048302e2c658c896e46d522dec0d820c7e43820cb9c115408b60208a23a9971c1729189e065145e785a182e5217610ac2b7860b102cde18cc8d5f4358232bc0cb206ba035f031dd17e6c52e16943f1e1f8e8b4a1f570fb645a507f283eca2d283f841b610db486c10362036a8092c88eb0475040c83ce44140200ccab0147c04f8196003db9823c100118cc8aa6055381ec40f9c07c4456f2b8d50d228d264693a32bc196c065c035d01ac41ae49c9e63361546139e154618cc8b9e0304018240e72075907db2315d1adc8d72465781970195c0cf60693828f8080084f817d70984c09b48817421305728200231991d3e327645cf02e7c0c100609030501ce41f6c8fda588f8315d1adc8d6f46b9232bc0cb2065c0657034ec1a4e325303f022abc0b208ade457321088104e205e147c0ef3027c326b86332316d18b4ab184308030f89ffc10800842145208008c6647b70c93462ea3046455302a9c0f9c07c443e421f2915bca6e00348a349d181c8caf032e01ae81ae40c5b462d219013ac41618223cae0c4bac245c57d8417642ec410010802892f5918a1b041b5404964495a11a4120c048404a3a1b690d880d870208a11d0646a8aa6055501f110f90879e45a7304a982323ead169c3f1a18feb73e125e86d8036e0251d080285ca448302e2c1256afde46d521b041be40dff0382038ac0b140b3e42f48c871085215a612dc90af63350ad6074fb2098497a2c385f009758570621b101b0e06d6137d2b55c1b3ca688223f0ea658b48bd5862d43f39902410015ed6a5eb04d325648200a24bd29e4111e43620361c0da406d4036b01be00df406fc070d812591256b1cd18e42c70c20640411423c21204090808560427813f8128e8576436ca36d9226e8d8606c5815201b9e06e408d603bcc1edc07e8451f019501f8c917e07ab21e591f8e8b47053701345307c181927f8465e1eae87ac45a3a6e08200a23a8082288560593857698e1810050b948411442b316d8200a10301074265102bb215a9120c090a17cb29fc93244309818ee8c3f0c590a360f610c66577ea31dd168e2dc70fbd2fed125f092f4241029d89d44382d8cb42fcc64543e191ee687b8432a02d1d822c100109840986026201dc14fa08a0653820cf38633a29ed370cbe4c633c29dc314c29e8632c154616f6c02e5f12319e5b9e319a125e893f62f90bba0ba105044685a1a19195e0659065701a9819e6c6060c120c1603d22c24c7af41d580e88aa3653bb1058953505d0830c8c7e92f5826d9132e17424e3cc5e61616118a0bc018ca6194b0c918b18c5a8a78cc5c41fce8fae45a707e998b701f71168c1fba1694993615de857642f00ac682df316683ae21d45168e3a9a1f8c87e845a38fc798960c5090908315c02a8a53c562aec55a1bd6b1174362011c80dac125a161c9c5e62948a7b188ca11c8092c8daa436b21b040d880d9a0368312f83080c8a8633a3ffc18fc85c007fb21f61625c0b4e1fad0c674495a36a90dac86c10362037fc0e080deb02a8a53c5626210074633a1940167e85be0b150c67464f1007844b30b68633a170463f438dd5ef686c10242036a8495c2af82ec4c4904fea18b218cc8c3f4d950c6643040182431641ff91fb48b4e1f6d0ffa43eca2d387ebc319d193cc452080286f4481d8deb8200a319d61f2092b46d521b590d8206c40360037fc0e0806d006f5837f808228551432802cfd0b42858a421482b380b7c0601045f2118511362c3e0802892f4242010450d8086c106d52d6e83862386d0e1c86c10362036381b5406da03632faa87aba2d183d6424f914de289a1f8c8b461f8f0f2f45a30f2e87dda2d183ef42fd8181c8d5f4358a32bc196c06a6033d1ae9836210328200297ac102e8996136d092e4633224f9149e07b107bd03ce9610a281a60c894f14200ac2c108180472024b236a90dac86c10362036681c6e06d006f581545616a892f453d82568115c22fa200e319e0b9486260318a2f38517c24bd18ceb07f1847218f060f68c4717ea0c0890aa288e6029e029ec092c8daa46d5a1b041b0c0dc60374836f81b9606ec0389026ec13f6095a05bf8c16d0f8414116100289a21a0172a146c0a3a0f39092f58432d6e984287a08200a104527be12261a7c8caf1a75308218cf040044cb82658820c36a90d82c0ca22e6342e0b9485d1183d8170183b424bd18ceaff6464f0c0c42a8c100518ce8c7e471ba1c711c7486c106c301b101b54071606c3840c85e90892b57aa862a861782f7c3194b57c092c86d64362037ac0aa28ef307ff8c1507e54172918ce860104eb213a1191e992a09e426ee60728581027c03e381f9c0f6e074f8bcc4a7942c287dd418497abc309818b691740b210e9f17988fab8497231990a4c0a4f03dc23ce9184ca8ca18ceaffd1805a1918318417c4318cc0d8633c125930f2285a1b5490614360819401c6e401e1bd686c4036b2d6e8200a9c78223cadab036201b480dac3018424b2bfcc08182db908f1092f44ab816f8092c8dab46d7a36181b1c0714071b2bb18200a172918ce8d87036b038a80e322f484208a12590c6085d106472fa88497ac0010d8806d616d4024ad12ce055146f5236180e0c170a18ce8deb071d27938497a1c651c6c86c406c7037ac1b5eb5be125eafa65add0614548d092f424b214200c608e2f436081b000db026ed128f04014497a241809080947436c21b690d8206c406d50361c36bc1046125e892b46d521b040db00dff03820251d0b140b8b167f04014497a1bd11bd48deb4360836180d8806c0036c01c500dac0719024b224ad0c60afa80208a1204128e88e604738c3b824b2bee8495c9bb411cc251e125eaf972065090a0495a5cc0517414c8285424f914de4082203c99ea147cbdae0d880d874df50400421a02b99083026da092caf96125708ea023a0c3b82e5236a91b5e86c106c701c301c6cbd160b9486c0436321b041b1c0e2f03872f458d298cba82412f6c8200a24bd0908bdba0ca02e3a125e8c67424b224ad11d4047204a3a259c0aa286480b8505ca436021b190d820d8e071781c3836cc18c6161c40d216169bbe0e322f4845ef06318200a24bd1c6e8e3a438f21b040d880d8e06d50361c1b6e04964495a1045120c0472128f25eb09b5092e4297040810c28050e05378141108dc24fa125e86c046c3a1b040d880daa036d01259125688e70483094797998c66861f2efd824204118497a319d0db40dbb06f5838e818fc8a7b05c5042bc0aa2a71e128f05ca470d81c640bb0863145df863087ff82fcc17ec0b77044790a78de28490861b823ac0c608496471b236386d7c28a914fe289e146e14465dfa86345c4b092f4633abc590a52052a052b839580f7c0f8742a8a19501bd48d8606e5828f818ccaefd431a0b8955e382e2b5e0b0bee02fc02fc80f6c8789422709d6872faefc8200232b90cb0865a465d29af5195e0659065b032ec08440d6e068f835dc0d522df30ba1191c0607252751abe8caf066d01a985df4bb0e5c28b8761f96bbda0afc3efe08009734136aa105822d4bacc0fd0865417672bb7d5dd88d77465b01969309c29bc49f4bba85d6a984e18ccaee345f78176818ee864a170f8c5782e821aa519760cba4c272e75176e0fc688c6069182e821a99195e069106af835b8325a06065767a31990c682787428e2e0a851f2a6e9760030391abe86b14657832d80d4c0d26130982b995d84117f5d5d2dc84dab06110bbd0cae432d232bc196c0d5f5d6d10aa4219019694daa0cb612d18c0e86572b8e432d42c5c115e2e2e173c01fa10800892e463323ffc0ca80c0e4b8e252751abe86b04358a32bc0cb20cb606570336819cc067c069b034f80d4806a606b50333c1a8e06be069301ae00b1005d045dd817700ab00ab709f32315d102e8a8a053f81508147e0a3b028e0212c084c042402b2011c05bd40c4642dd0a8a0192c04dc5bd907e8432a0b9c117de0bb602ed02b995bfab8d60800892e4497a31990ba086a646a72353d195e0659065b019c00d220d5f06b3835b819ce066e06bb82b990ae48606571fa18d00c800bf306430321c4f0e8c5756e5a2a2814fe051c020b020bc09522e0a449f22cb8165e04ae0867012c9113e046146cf21b040db05c7a18cc8c7755372192814760c2e18af0caf065b0357c1aeeb8be0d228d264657832d80d7406b10bdf860696f68b8ac3f44b4fc6afc195018ccae14170ea18d05c4405d0553709ddc3534b8790bb40c5b569f8d6e89a0a6138633231dd4f0e8caf03530a20c0ba08c5b48c51055835d235dd195e0cb606af835b81a9e1293181d102d48a1092b86332b8000ba08d4e46a7a1964196c0d6b06bb831196fa42fbc0bb4150918af0c664348a349d195e065c035d035c818ee864a18af122518af0c6645f78176815968c77461f0c57851f07e889ba812c849f424b918cc8fff031a03229188c8b764824212602e2410050b94849646d5236ad0dac86c106c301b100d80070c0364037981bd6041142ec21545233a107a5b8e31de0a3c0a3e1db5192615cd0ae6455d24630347441302e841ae91aee8caf065b0357c1a9e44a2125e85ca43008171812d6279f04dd278683f30c7e8497ab6a0128e86d846dba1b041b1c0708038f017255aca319e17f4181a0b94ada218cf092f4717ab68088fc10051b0e06d60495a125909024136182e060c0c61092f438ca38d90d880d8e0385036bc0b9284b4125704014497a172918ce911e436201b480dac06e2071501c644d50092b424b212040968048204b3011e10b92841c038421c250d820d8606e3037381c6e0dcb063f213a91376ad730318218c5177e30ee18ce8c47064d826ac4f5499ec495c255c24b4b5983f44100508c2a6490208a11e0109e12520a481d9a16f60594063f2193831849be8495c25984a3c255c497c226880a42dac3f44319d561411035a8d06c106cf26fa8497a5d6112568956137d2319d0c90443e0d8006d8202908eb05b3175882c10fba8200224b9139c89ca443d84dc93b48154532a886f644558362d518414783b344d95309c1c212048aaaa080285ca4633a40d12f382b4603620361c0dac06ea06ed0377c0df006fa037e01c001c0e0e1b0388038a81c5c071916482b40d09bc2d16431e0aea114d4081a05d382eac1dde855145bd829d8578eacda57bb040142e52319d18fc8a7b02a8a14c80a682bbf48878118508c4a76d44558273c1316098e05d58ad94777c1005125e85ca4633aaec113de2cd55674031f914f605514bc982998128e910f036c21b650d820d86070581c201b9e05c943270327c0c608c3758c305ca4633a18f014ce061905bd815450c648a7602e00b29021a889fb02f0850a870b2aaa91b162ca44368a54d8633ab2550c780b7e05bd8b3390b80b2920b948c67555506da80b928e5b074d03ed81e7c87b403ec83ea92ec0864815492191814b40bf602a8a1b610c608536053b01b04179604c8031523678167604624495811081d9489ce433f233f9195e0659066d01ae80d1812284b4504014497a172910340ba705d583bbd592c276902a8a251d14ec06d84860abc783240c678497a319d18fc8a7b164285518497a319d57e02c3a063f2192414f6055142960b12558f02c7c4384a38591b0c0d8b06f301b4414d684ac08c5092f42e4a256c0b8caeb20802892f42e52319d2f260a6604a3a443c0db086d94bc6011890d820d86058b036581c16070806e78172516de0c9f162e817094efc898b026309e78200a172916f4089e440d01068106e0b2a4307018700bb0a65103ee23ed80f6807d908da83ea90ca80bf62bf304014497a1db81e2caaaa02e4a256c1714110f0230a118911560411441b89a54bd1c100518ce8c7f05bf01de816f606481549219180b800551436c214d814ec06c104fd836581b3c04624221022790824041a041b820d8142e1758160e0aeb513deb06a0bd40578236b0c665600229680fd086541608230581dae8fda42642765832a03e38581607b807ebaad386130316d1ade86b8432c832d819fc06b10b920ab4d09905d26080087a407a383ce81e96874403cf0393c0f388f3f43b0219504b228bf6021704d0440bc137857da8b7b57570c67463f2ae7114f60b1702a8a14c856588eea15c3877186c30262c098c0bab06e783898bd241005125e85ca4633a5e70568c2bad55d82aefd0c782ba8453502628098c081a05d382eac1ddea76902a8a29d856b60c6742e4a2df80c8c0ac6031825e8d0b3818aa080285ca4633a31f914f60551429a0443c08c4a76d44e78262c174e2b3a061d863083b703c5955546daa57561e325636251e5738aba855d28eef93b6a36792084aa4a080285ca430082068174e0bab02f8015e116fc2b1a0b948c674300831f956a60a7b02a8a14d0221e0461423129db54c9208ab022702e9c17560eef4563017c00ad42bba080285ca43008accd131604c604c701dd80f020784020702e9c17560eef43b723bdd0b62103443620377c0df406fc0388038b80e3204f815b283c2d0be0065405ed815e156028b272eb10c67432b05e70568c0b7b063f2ad4c14f62b3a028b2b3f838421c250d820d86036c0372c128e889a09d1092f4633a31f914f60b8a02a8a17250a680708488781b0408c286d84e170e37438f21b041b1c0d9e0384036dc815415a82f468b260318218a918ce8a7b064d8193813ce85c948608dce958504018562eacb20b6205b40fdd0eca42d88ece8497a319d2068979c158a01b1018fc8d87053d8aaa80aa285c944ad81718221e094753b681b6114d686c10de52b0e4f4b0fab42d88fc695860fae954922dec0db08f1a4360836793d842f582e84a76c73dc9ee00b621fa61c6e8e3a438f21b040d880d8e06cf0361c1b6e9c0218ccaa681569a18d00a5c0610062da35b91ade86b846b9a32bc0cb20cb6065d832b819b406a60343034680d3406b103360a8d855c20fff03b32397c24502ab848fa0161083741001125c8bf30afca2dcc0ecc8e5f09140aae1127caa1c048fa11b0085c205e552e079655522ace865b019b891443ffc0ecc8e9f072f8aacd195e0cae066d0a8dd245006b846b9a32d8197606b103360aae123e82a8d0303218114ae81612080093fb4248a9dcd08d85ece18ce8d6e062da30980c240fc65370a31990c929b2a0e108e1643608362c0db006d14e010e37471d21c790d8206c406c7036781b0e0db703bd03e3d380430f8187e1eb20d32869a4657832d80d70a8de125e8c6742e0019204ed2251e125c8c6655372184818b68d6e435c232bc196c0cda035d0346824500c77432481930151e8a5a052d824f9095c0f8f0497a319d0f18879643bd098944eda8d9e4360a627863329b2918cc864a4fed261304cb89b6952b0a98854c81d9a132c205e1d3e179e2e0f0400449723199087c087e1522a32bc1adc0c5b43090174125424ffe0a5c0610062da35b91ade86b8465781964196c0cda068301a181a342a36072f8a8fc3b3416e0645431990d0006ba063ba2fec0a7413c2125c92280547a29b80a7204fc049f2235828241a993d2c1001125c88c704650504862da9c1428241b44230c1ae1196c0ceb068d2a268ba28c66838621b0470fc606463346554302424b918cc8fff0527024d8127404bc4be1092e46332293c27e424b912bc4d8a18cc8669466b219b1195e0cb6065d81a980d620d7313de8c5a9433a3e39505c6f184db45c593bf4a5e818b68d6e46b7a1ae11ae48d73465781964196c065c065d832b819b40cef0340034181a1e06a606ad81ae819fc0686068b034680d620cf603360a7b509f05c920800892e46332a73c53ae29db027e013e0525c843e043f0202852348a07537a029f818eea64b134f040044972231c08c8247e150e29d2543a83a2d0a401d1209f812284503a91a850d0a6640ba085d9027c01001125c8c6648112269809a20436042b82198102e887b043f039281cb4049a07272396d29e0299f14d0a18d00a7029a60547aa69c0e4c8531427f029290de086f1436081b100d8006d04edb0bf213970a87048d81230141609f7144d0c6652c98c7782e5231990c400c3f07332a60863bc1001125c85ca46332231c08c808ca073f83a580920891f442b81500144c84360310030fc0ba08e9a4753231dd0bb20b0e02d702fbc205a94f6436202ab80df80e1b4ce1040044972319909f0293f4463811901194075614a481d110a400e8b42688a53c123e854014a9232bc1abe0d6e062d230fc52b60c77432009eed0c088d4e432c81ab82ff435d91aee8659065b01ab81a9e05d042ed017f83024343c51068c3f144d06694336232bc1976288346b9a7a0943682819150e091f4334a19b1195e0cbb0353035cd3d2c100151f629384b922a2010d6284212a170400548c0a468525c9228433729715196c04210433181a82002a4a50842084a0c9c09b682002a481195e0cf20811221982f3c081752cc89a78200232b819de081744d3a2198b64c1ca10a40393e0800861003090a0e420448421043301001125c8c6642e8235391a9e86a9432c832d81976067806bb832e8134e8c77440ba50080a74043e043f129c85438246c5034269809a22880147aa18400c24a1ce0800892e5460a1500150e04ba025c0a38d195e0cf2081122198215a887b043f039281cb428da1c9d0d0606878a20d13ee0c3f062d228991ae4848c2a09092f4633a33c80cfc0d6e0811213904d540857021b01c991ccc8e5b4a78016b84f608d9e4368a1b041b1606d8071b838580b928b8b3edd04004497231995136887b043f02018093428ac062d21440187e0a1f1441a32bc0cd20d17048fa2a3d285606424d950c6646b7235bd0d708caf032c832d80d4c2883467f034581a3405d0431a014e0151e85da26fd04005449031691adc8d72465781970195c0cf650ef0400463321440187e0a1f1441a32bc0cd20d170248a2a3d10cc0642040ba635863bc31990d4c06ba4f4d0400439b05c911abe86b14657832d8195c067a040ba21988114100150de24ba18cca83e063ba30fd3fb4231c1194281a1a1686864657819640d4c0d6f4f4b040044972a141102c08ca03ab0a16509f0285d141da855826c233c9195e06a64f770c5b46b92197019ec9f424f9e84d853d2033c926ba416208008c665419a10240e6c283c427c0136119e48cf64657819700d4c06ba06b90316d18b4a7bb4e3f06ba54140d7793e7a13e009b08cf2467b232bc0cb806a606b927a59417a13e009b091232e4927e753f883e3850489228466d219b9195e0cb606b70353d3d2c1001125c8c6647ff89fdc18b68d6e46b7a1ae11ae68caf032c832d819760cae066d033981a0c06a6035d01a180d3406b10336013f04e140a075383a31dd150c0a7e052d811b0127c8817447981245236611f4041f812c9192e06044303240d42c2418493fa43169231835ba0ba0a7d20d4d10c10db127d04633233c919ec8caf032e01ae81ae40c5b53d98c5a863329f3d09f004d84679219e919ec8caf065b0197019b40d5b035d034680d620d7209140316d18b48c3f13cc0c778657833c809f0136218cca7ba027c0136119e4867a467b232bc196c065c035301ae80d620d72062da31694f760c77432504a48302430782e843d3d0a401e7a16b605ae0fad0c67471b838f93acc184138fc9871171654ae205a93844edb0b7b221f0c6643372337d196c0cbb06a7835e823a217424f42316e0a700c3f081ea723830905d0861f8c5a8633a37ac1c74273e0aa306ea06ef827e828b419080c800a8f4302229b82ff431f90a7c1546223e1bd218cc8cda466fa32bc19760d5f06b7035e82670181a4e7a319a09e889e642f40bff8497a44dc128e8a7a0896268193bd0401863321a000d749bc608c284624455970b89fe0606937a86ba860725a404e5424b91adc93fb465782359129419e826c4100508c2a64904558411853d011580aa2a67d08c30c26046da70786332336919be8caf065d835b81af40c5b462d2307d3ac4194463f430f863bc1964335431994c2284d84679233cd195e0659034001ae819fc26f0063ba297d2df4319d1b5486d6436081b100db80e3706f5825b90aa285c605350c7e86af835b8181c864018b70d5f181d0e3a200f092f436021b040de8095b0aa30c664679219e919ec8caf065b019700d7406b106b901819181c8c5b462d21928912c31991a1e06ba0289230fc63bc256c497c10050aa2853204dd013d10850279e08028c6745af8987008228472024b236a920c285c0036082e28c45c11584a3c18404de8a70518b70c5b4505235bd0cb21a1a0802842a042789ea8200a24bd08c28462445581158ba94100508c28462442781068208c32bc685c28ec0c20052e140f0c7745fd90b4822704628b988deb8200a24ad092c84812031092f4633a259c0a7c092b46d521b041c6e0b7b18fd06b15363a32d8187c5d6608008d6e435c235c9195e0cb6032e26b582002357d0d628d664657832d819760cae066d034980ccc9ac618ee90c40ba105e10bb10c6646afa1ac5195e0cb6035d01ae0231231de108e11662e681166195c8cba4657832ec0d220d5f0354865bc56f432b819b40cca06938205d2154173402b92109022cc35b923781ae20a38062018b510b7061d90d48200a24bd4d288dca46e5a1b041b0c0df206d5837dc0e1205c945c5812d00928883a02bb299442b5410054cc609bb1327099bc4cd086c10386099d009d284e8441ba6788497a44790d8806d60495a12d012ce05c942a8a385d1b1c37ba0dec8d8b0da309670aa30a3e051d0f4b82e5215e14ca20bbe0bb1040142e52266c107626510bb1092f437e237e90d880d8b0385036b9332c24bd1b540708024a212d02e4c1005125e8c6746e321b910d820d8b06d501c201c7605c9425a0171809288c7e420e01068191e275e0b94857642f305789320040183eb22d1c7d742fec27842f182fe4225c2314100516d404964495a172510740489459d0576820d010702744100518ce8601131281045112e046246cf2367d0d820d8606e3098a51b96071204dd818f009d089d644cd84e682fe424bd18ce86d8071b90088497a1b011b0e86c10362036780db40462444d09478497a319d1b0e952b436202e280db40e3a201110930c090400421a23ad84fb0edb84fb0f1b862d235b9195e0d060687827dc289427d839341005125ea1e00208a11d0092c8daa46d5a1b041b0c06d8037481bb00e28094744fd828590b7c05c00284a133861d427d83a0c8188288c27d83c4424b918cc852607c321950547c100110b40431102f0c560e28022bd2acc36a90dac8daf436081b101b1c070c071b81c281c6c6daa0800892e465703368323a205e17ec139a313e09b64caa991c86fb21bf11bf486c103620362c0e180e37038501c68db5411e814de14460bdc15c219b4866e4657832d819e40d4f0c4f89b682fd09ca822a0129822c481884b5c8caf0679013690c04189f46a72353d0cb20cb60340833e8821c19f00d000d0606b507f45136e09f7047d0277d0a248bfb0c450d772f7f17bf151f2597125d092e4330019901a2e04584547a12a0225419610cb219e2095004a60547a4714247417f817de181241d4837a08a81162195c865a465d232bc196c0cbb06790357c1aee06a904db25efc0ba08bb7181d0cae432d232e9195e0cb6065d8357c1aee06a90bdf9128833226471195e05f8232f0400463322e6c17cc0be706052357d0d628d664657832d819760cae033d01998102e89b64415845a85f38c0a82e521b19437e8d8e05ef82f780e1c1762125ea54a02a8a57b80de886f643608362c0db006d104a3a6551125e97fe42550462827b08bf54766851e0433010d8085c25364260839281cfe0ee6477501dd80f020784027d027d81dbea4010edd0400528121308130c0987026201c901cfc0ee7077f83c180ee48eee427d027d80b680ede476da8fdd14dc208303bc22fd84a2c8caf033f094491aec8659066381a040d10944e198c068006878940ca36424b918cc89cb44e52223814be0c7745fd8277d0d028682432c832d819b606894879047a0a230400449728efc49ba24bc443d810f810fc049e039b01ca13dc20e5b427d027d80b680e4e439328fdd14dc04d104ef2820c0d008681472f232bc0cb20bf60679019f81aec04e6426c25efc0994128c2741040044972205808c808ca049d81d581d168e9a427d027d80b680e8643a0a8fdd14dc04d11041814450e9c8d0f434422fd8195e065906790357c1a9c0d760c4f85efc0c089f7309b10400524d03d6c0f4c0f4f03d4a205d09f409f602da032b90cb48cba43c923c3d47ee8caf065b032ec4106067e06af835dc0d5207aa4bdf8627c17ec06044f922424d14fc09da026509ca82002319948348aa602aa01ec40f9c1e8743e2213e813ec0a6e0268816d00f14a3f7504182dbc1f168bf6123a2343d0d108689465781964196c0d1706970336c1aec0682057f248a02f7e0a8f452f81384af3491242f7e243b5230a336919b6866e465781964196c0d2e066381a040d080afa44fb818080a22a45809e312281212a2fec48ae8caf066301a003fa29016423d08a784972345c1a5c0a8f457f2297809c2093e44efa11e80d028511432c8341c4fbc24b90d748d7746bd232bc196c0cbb069701a1019be0afe44fb82238270a14462f7e2430466d232bc19e40d1706970136115fc89c604df9e658497248a0484a8bfb09e02181114bc0d5f449f232bc08f47f4618cc8c77452f82a3d1a2e8caf0683035a83fa289f7047d1e3a82002205d195c8658432d232dd19748caf032c832d80cb80cbb033f0345c0d320d5f066381a040d10066e067d035dc1a1406a911ffa3f8853701344f86c24b918cc8a4e0294024e835ae84d128d909f747cf04014497a10450d808d8746c521b040d880d8b036f0375c0db40dd604a3a27ec13ec8bf2478e1e88107021370313e23d4453f015040a700a6f0497231991ffe0c77449f217e8181c84e6444705848633248a02f7e0a8f42e82297814be0bf20856a31dd0c08847a03250a268633229b809a20511423d081a117d41f0d136f040045cf01ce40eb20f5e4f4da205d14dc04d1032c288090cb21a220802a39811d488eac4758a3a21daf085f102f23a7474b040151d10ebb8200a8e8872341005474439ee0802a39f43b122dac43c01d170823239c47a7a28d91bf48e69146c8dee0ec29d1743df04014497a172918ce898a04c701d7916d6187d04a3a1b610db28db74360836181b1c0daa06eb81c201b4e071e0495a14290b928489430c978191bda87ad09f47d7a0802892f51a88104543a021e6436021b091b0e8d8a4276029b809a206c106c301b101b160d9e036f0375c1c5e0d9b036d03758128e89fb11aa2263c09b08cf24657834181a1e233344fb810d00a249878030f21f58497a142509545cd60824234d45370745d04f413e813ec23490f97209e826888ccd195e0cf2119e22dac16bc187843b503af91d9e85ee0fa823278497a820c46200947518e872c436bc076a11978ebe8200232b83fa28420102f0400465f833c810dc8420041f88c94313e05d0426504d886a727d400cb206810344035ac202c06220a29040042f70217c102e95a04657232e90b040caf065d833c80d52230009b106d8436d236dd0d8206c406c7036a80e100e2f070d81c7836bc1b6a076523b2d0b04692a16fe0f1747df9ae890dba2f98497a5fd812ae87c245ec851e051b21ef8200a24bd3ec62231516603a2c1eb60f5e03b901e981e9e0ee60208a13e80d808d8746c521b190f2486c103620362c1b1c06de06eb81c201c5e06da071d037580e1c1b6a04a3a27ec44a287a942520168816bc05ee03d626984d67424b93c5c224a1157239fc0eec078103c2013e813ec0edf43b7229b809a220de4264826bd19e4867a4657832d819b406ba0fe8a3468245017bf023d02a3d14bc24fa0802892f4208a1b011b0e8d8a436321b040d880d8b06c701b781bae0708071781b681c740dd6038706da8128e89fb10be81290451e9e9b47db229b809a205ee10ad22029128a168816bc228542f7017b00f8807d907d7269842e848a053d0e8a6e0268a2588200285f944d404da512c233c919e68cf6453f0150014dc0caf032c819703d1020e0433e033f819ae04c9026e013911054124a09a21e88107021324136c8cf24679a33d9195e0659032e019f00d4c0cfe066b813700ba08bf227ab092e426d280c119e4847a06578336849f424bd0b94a1bf44ab814250bc209f6133d04014497224bd18cc8c6745270293c1dd407b107bd03dfc35ae841142688361d40c406c40288a1b681c7408fa04a3a3dcd16bc1f6d2a57092e4633287403c0421e650f7a78b814dc04d1026d233c9195e0cc6066d01a001a0c0d0f11010886d149e0528049d1fa48497a80c111e4221343af22dac1256987d3a3504014497a10450d808d8746c521b040d880d8b036f0375c1c5e06da06eb0251d13f604a443ff0c66430483058289424b913ee203042892187843ea8b6b05af03b3d08fc24fa125e863044ab830d813ec099e0a1304014773087a03b0c78b90ebc10050eec0ec74208a2dad0f041005413c8b6b10f00104509f43b7e125e86c046c3a1b040d880daa036d0125912ae251e18cc8a6e0268886e109b48609060b1dc78200a24bd0bd405ee0c3c086fc0822987d04a3a1b611b6e86c106c701c201c5e071e0bb005c983602361d2a5686c10362038bc1c745d82413010020802892e4497a20680824215646eba1bb10d820d86036c01c301c6e0dab038481c60128e9b5e0db501290431e0e46076b81d85413c8762076383aec1cf60eca451b029b809a2209d42f7080c10b0415a0485e823ec49f414783ec6217d10c527ef5040485ec42fc0f5e03d4a13e813ec079245b782dfc0b7c07aa50b90f578f1721718f01217b874d41f403d0e87c444fb02dbc16fe05be07c5a1f21169e806642c61e880f4d8838141d420de453f015000a700a6f027d03ca90bdc210109b50c6645370134442b28609060b03ed90a2485ee0b8a8d0f8ec2a83790bdc1f6640b6208010a507d8c4290874e4f01213e8089805ee1041216d074d41478146c82b2428c9e2e0ee5213443e803d3d1f169e87427d029b809a2044c104122dac0b680b5e0763a1f110f9485ee047d20309058a84681eb60f5e03d5213e813ec044c03c923c3d4246208242d1016c816bc0f574df887ac8497a17a80bdc07a942da015780af08b7f088f8df6906d87a203d3620e050750837914fc0540029c029bc09f42101026d217b8313e9e9a479521a9911f405b40657874c40cd20f2e42d204918200224b918cc8cf24679a33d9195e0659032e032b819b4067c035d033f819ae0817449f2137018ee88f702fd01239094c139a080089a6040ba32b919748caf065d833c80d52189f35d304fa04fb07868200278e4313e760a18cc8a6e0268883203c721d8542f60627d21261e4945f5023e813be8681434121964196c0d0703449fcf8200231990c120c1605cb814491a1e86884657819640cd20cf2032c0336c09b488174914023dc092285a20e9883f690b487992414ea0ac505423b5d41541f820ec287aa45b5811308b8429b904ec24bd413c9b5e46d521b040db0094745bf813e8795c13e875fc100109d804d11043a17b8233684da5018232d819e486820657832b81a0c0d0f06b50205d13ee0846047f01449202c188a30f01cb10daf03b2d08980b7f08b89b5f849723199149c0a4f029401ca81d1c0ee703d883de81efe093a03d323dad35ae844c051b0134440c405115034223dc0ec48b6b22e10400440ba19610cb20cc70340946c8687a1a21195e0659067903538313e136a15ec1ca605b7874c43af29fa2409d0400447b811e8102e90ad4657212e8df4474a10a3c1f630fde8100109f409f6101607a1c3d101e9b03c923b781d0c202e0ed3a23e8406c081744d30136940608cf642a01937865721969195e0cb60334819b89b1c136927b87f460bd81bf43d4d0400463328065173c0b9f0304830580eb20f5e4537013440a248d0f4344232bc0cb20669032c0336ce9f41001125ca00e420502058118e046403ab07809092093d0313f1ff007ad81dc81e9e0f0f45fb06fd44000119b4fffa32d80a80066e03391eac82f61ed08200224b92f7a1f2408cda70b42f7e0817465b019b81a3412280547a124514bc4d820800892e4f17029b809a21fce4553015500f9c080e02e601e2917ec1fd34657833681a0c0d0f06b501ae83fa289f7028925efc11f4047a031127a182f4e24fa19e41e6e09b50d060687827dc288c31993b0a9e3902f60627d21261ed04f17a2fa813be88fa065781a050cd206590248a336c914424b918cc852605270293c0a500e8e077381ec41ef40f7f049d01e9935ae89f6026881e2117ec1f7d4c4fa35390cb20cc7034081a2028d8970a0a23092e463327dc90a4c0a4e0527814a00e540e8e077381ec41ef40f7f03d326b5d09f409f603c4228d809a20bf60f9686d780ec485a405a783dcd0f689f7d42f50627d3e300d4e4318a19640c3c06880a25119b426d232d819e48cff0341032bc139493f5435301328849c7c9c3ed804fa0f970ebf84a3a2e28803c13b03ebc1f62451b07d8c3ec81f614e8b8e7b8e8b8ed78f709dde8f9707618f17029b809a27d763e5c3b1e08009f494e5886d780ed41f500c4f8136919e48caf0657034181a1e735e08008d4e435421aa50cb2065c065d9cda87ff87d090bdc05ec02d6278bd195e1a8208008fff026d233c919ec8cf746578197019760cae06830343c0d440694040ba27dc0b5890ca02c102abc2b846d791b5486d6436081b101b3417562e6d048a02d202d3cf7bc3199195c865a4657832d81a2e0d5f0337035dc245017bf363d0917144d092f4717a1c690d820d8b036c01c301bf409474c0021598577c1001102e8cae432c21969196e8caf032c832d80cb80d170344019b81aee0d0a091405efc13ee0a8f4288a297808f442b60800892e428f078710bd81ee10f6821028102c0464046501d580eb20e8b4c4fa13e81a9c8e86432c8134414dc06880a2304004497210200812043e043f01cd80e7207284c4fa13e81a9c8e4e432c8134414dc068113bd04004f5303d6c1ebc077207a78627d09f409f60353235391a9e86a943c923c3d195e0659065b032ec0ce00cf2068b81a040cdc0d77065d048a02f7e08174269026bd3d580a8f452f826f828045cb6125c8a7e029c824f911ae088e095304004f1707a183d0e1e880f4d8627d3d3486a944d31927865d0817827d079a82002627d1a9c86a84354a78e50cb2065c065d814e00d100d6b0685032e80c4409f7040ba23dc513c13e83cc413e83ca4100109a20a6e0f3222a980aa807d00407027d80f148bf60f37232bc198c068006830343c1ad409f70288a144908f406224453901686790345c1a5c09af457f22be9138c09bf060304df4547c1001125c8c6647ff879250c120c160637014491a1e86884344a32bc0cb20cb603348196019b6067406a58205d245008f702472235c127c88a6213d0c664f1c8627d21260bea06378277d0d028682432c832d81a0e0689035b027dc0c44144a08008d4e435421aa50cb2065c065d81a201a140cba3af91ad008010400449721308130c0987026201018135e84fa067923b79195e0a6e066301a001a1e09de4f01946c8200224b93bbc1e020efba1308130c0987026201dc9136c84fa04fb033c91dbc8edb4c6aa32bc14dc088e066d01a001a1e09de449f2257c288c1001125c8464046503a2d09f40e864268829b809b4917c0a231dd243e701f401e9e84fa04fb01e510f1484d1053702fd809b48cf2433d232bc196c0d060687835a80d7406b104fb814492f7e173e0c4504004497210f810fc0728427d0393909a20a6e026d2405d250e33ca18cc84fa04fb077190c120c1607af21e6909a20a6e026d245f02894770d1eb69d850f31092e46332769c0f248f0f48cda5ef417ec0cb60bdf819b81a340d2b0358835f80c088c0e491402fec18ee8af3052f83229151e8b1a029c856dd111c24fa08009d8503c322fd83b3489a6040ba32b919748caf065d833c80d526ba608008c66426d233c90cf48caf065b032b81a0c0d0f06b501ae80d62081744fb85efc0c0888f70288a289d0c98188a080084d105370136919e48caf0657034181a1e081744fb823dc288c319939620ef603dc01d441fb407c8039883f5c1eae9b5e051b013e813ec0ece479723c6909a20a6e05fb075293ab617bd08cda5efc196c066e068d01ac424506c7a08008fff02f70627d0d4c8d4e435421aa5195e0659032e032ec0d4006880685032e839ae16aa08009d3d4c4fa1a991a9e86a94657832d8197606690337032e8245074ce08009c2d08cda1369196c0cf24337032bc24500cae0248a23dc40bc24bd11dc0c3702df01431128e84ce036d21b1086a410053a321cb10daf03b3909f408ee061b816f816f6050c4bd90443c106c22fe223e36aa3a2c87624e589b5e8200272c436bc076a076383b5c1c8c0ebb073d81d8539a89cf2427d028d8313e8b2b075fa35390d5086a94268829b80cb2065c065d81a040d100d6b0685032e813ee08174289214450c448846202d04004e6a217b039621b5e03b503b1c1dae0e46073d83b3d0ec285d0427d028d81a9c86a84354a3afd0cb2065c065d8134414dc06880685032e813ee0817447f05118633272c436bc076a076383b5c1c8c0e7b03b0a13e813ec0a36075fa3af909a217bd08cda2fd809b497bf065b033c919e686b10657819640c0886a606ab02fec21268c7742650309c0ab8177a125e8daa436b21b040d880d9a036c01b40128e895a36d709f61d7d05a205b5816d00b640b5e0e4b861e10ec4076a076b83b390b0409f6075f217b8c8a47178e4a411f011ee1eb20a3c1c914e3287b48e43872211dfe0f06077723bd913ec05820c8a0edb8e351c8083e701f400f9087c444fb0160832281e2a125c9c7103eb23f680e620fd703f4a160809f409f60dfea3cb91e3484980d149ace8e3421cd80e720e5b44fb0160832281c9a1d34858234411c65027d027d8e31c1608e15c269826d43ed80fb20fae478b26fd4795416d00b640b5e02f7014781f6c07d903da0396c0f880eee074d01f5937e83eba0802892f4da98251d0db086d9436d236dd0d820d860362036381b3c0daa06eb81bd01c160708070f038bc1b360da70370837781c1e0d87070d81c780aa284f60dae0104508241b5e0db51be68334a462cd62c1001125c9a51424c0126409340936025d07074383284c2077b226d911ae6f1a08008aa603e427060573413e8e0bc235cbd4c100138168fda43cd2235c09248669466ba32bc0cb80cae067b11988dfc86ff511ae04924334a335919ae8caf065b019700d4c06ba03588349ccb941fa51e5c95a0423e11c383f821e6132ce847c2b411bf14c4fa698509746faa23368cb60337048a037d41ac50bd59aa4835326985195e08d72e371bc14633a2bd83798863c030c8323c09f41bdc0de205c982e522d7809101bd5062fa1461179c26aa080285ca4313018b80bb084ce0286220e82f24109840bc319d18fc85c24625030dc0b6418c2092497a819ed190e0c610b4b05a787e98db706dbd18cc8c6742f706e480b928b860bb026e6818fc8c7f030c82df80c6090d447df81f801f1607780765a3dac0e9c0e5e030f017640a3c04fa04fb03cad1e2e97bd08cda50082f7e0c77465b014e81afe326a0b948c4a05c5018c109100c36028c22f382ec416880b640b5e0633213e813ec1b700795a3efc0fc007de47dda3e2c0ef00ecb47b581d381cbc0f1742e12147818fe17bd08cda5efc18ee8cb6029d019b81a3412280547a297834c26a9208985cd636c23eaa36c60faa4226013e8b9ac17290b6805c94bb022f7817be1762186c1762086c0ecb427d011302f6422fe16d60474092d040142e52319d1314098b04c7014290a2c8619303904a40c8b213e00b440b6b02da016c816bc1a7f4d8726d190ebc84361ddf1aa60da086d0835aa3caa0b046b8e08008c664d8da16081f6c07d903da0396c0f880eee074d03b29085c0866028f06551215a881744fb012e00a720cae432d232e91e2c8caf065b032ec17ec0d1706af835dc0d5217bf0c4f82a3d0c088a5f23c3040047ff81d99086c042e04330396c0f880eee074d01611102e93650d331abf42c1065340bdc0766428f03f1d35c69ae70caa227d80800892e472f83f3835ee8aa6055381d280f6205714348a64fc693c6b510800892e4463811900eac07414248219a519ae8caf032e01a9819ec09b6426505d08725039fc0eec078435a9040142e526b651316098e077923b7d315e84fa044d95ae8caa213e83cb43ba81e4c84fa32a90f6e028f069841f966b3a195c172c102f092e4d62864ed19b4866e4657832d819e4065a35550669466ba32bc0cb80cae067b1aaa877783ed80fb207b4072d81f101ddc0e9a076523eb90a3c1a610c4f8655113ec04fa078b23ca90ba09a93426515ef8200242900ba09720102f0b071f5706260bb11a9349e79a968200231991ffe047c048b0205d156c057142cb02c790b2086410b7904914249223d8bd3424b918cc8cda035d024f9245017bf047b014e409228cd6465b034680d620a8f452f831dd17f6060445f905d08497269441dde0fb603ec81ed01cb607c4077703a681d948fae4caa227d809f40f1647952147834b41a610c4f842f42f7a093e49140174111ec0bf20248a46b4863c24b90d4c8d4f4657832d80cd2066e32770400421702198102e95a0465d217b0197606a90ba11a404d238692c086c0ed7075d9a4a821b0ec78d24210d873dc17b8d23410d83b1410d80ebc0e460caa213e82ec43afe0800892e4ca68688034288409024f039280e6c07390398a655113ec04fa0393239390bdc1a290c8fa1a451a4c8caf065b11b9863321a991a9e8caf065b0357c1aee10530b5290c78200224b9102c08c7023201d580eb20e7b43a8a17b80a3c192509211a0503af03b391d9e876203b503b1c1dae1954427d03afd0bdc192d4348a46f0693467b908008eea03d883de81efe195444fb013e80f108f2642f701478325e8691434a232bc19760cae067b84290136c84c9102f04004ce722a3815141228466d219b919be8caf065b032ec0d220d5f06a7835e833ae19da0cb922a98154e2b7e18cc8be605f38c0b85cf01e101fb49954427d01e690bdc119b455b0ae68200224b918cc99ad45cf018240c140784063703f690fe49954427d01e690bdc051e0cca0466d196c066e033a0352c127c8539047b012450cd28caf0657034f8326a081748510b368200224b933240efa03f801f280fd2995444fb013e81e368f2f42f7014782f7a10c0085e85efc127c9994040ba23cc2148995f48c58cf2846d02ad8bd541001125c9984455302a9c15be86914693a32bc0cb8051e066d0335c2f601246125c8c664cb7024f919b4866e466fa32bc196c0cbb03488357c1a9e0d7a0cb922f9c18de05ee2131191e0bdf82b99324c303a11ec19670cb4a32bc0cd264da0d4c06ba32c30c6645f302f9c0bdc051e08d70c0a8c8f05efc0a3c0491466b2335d196c065c0358833d8181c89b645db85d082a8a1bd10dec86c106c585d580da2118a0800892e4261026180e480e7e077383aed0ef885ee028f0136519e48cf646578197019b40cd7049f248a011ec124619ec97a80923051e0923092e466d034f8127c895f0258859a87b9a1ee108008ae642b92647d156c05642081103e102f0bb60ba10669466ba32bc0cb806a60693845fc57342f5c2e84114049f419910ccc8caf065d81ae81acc627231528f8f321b0aaf0bdb22b992f7e935d0d230caf19b50c4e171d092f42e52319d31800b7f04ad017000b7c095702e4063843190189b4362038e80e400c7e4328a63c5092c8daa46d7a1b041b1c070c071b01761227418c60b9498ea02ec21c310d820e1f071798d982e5244e8179e06314717a1b041bfe07040c5618268200a17291316098e0c3ea5ff9091418b01baf0631430082c382f8c42ac6bbc100109840987075da3b6d0ef0851e05fb0136113968cf3432c8cfe89fe0cda82e52319d18940626063f217611c7486c41c3705ca42e882e9c186c18b9031823128c4c410051c5e87184360836180d8006ec0208a11d8c4f41b040ddc18034627051682df017200b14167a0802892f42e5262291316098e0bee261f51656048a300f05ec0ba104ce0a1908f3092317bf181d05ca470d861b02ec4172918ce85c0063f238dd1c7486c103620375c1c5e0e1b02ec230d8c0b438dc63f43e3c2ff417f60c002189830ea88e6024b25d611b5484fa036085d58b9cc1d7911cc04964bff2428c6d5c2dac0b683b2a0d8237be125e8b7f04ad017000b7c09570c2b861b10d886176080285ca46c381b241bbe06f8038c843510822863145e702f780a2c85620507041e836701b400db40deb045fa5e80457410050b680b5e05c7860990d820d8f06cf037bc1c5e08bf42312158809f41846020f0606c208c172918ce9837063f21c711c748d8603620369c1bbc18314244028380a308bce18bf182e062fa2838306286c4036708ae836a0377c091028ba0b948bce089d21c810d8806d406ef8122028c4172918ce8da60377038dc1c7c0488028c231f90bd01946189431fa2f5a1b0a0cb4205e0d0006ba080b0c778200a24bd0b948c6742e00255c0a1884ce02f08104518be8d87462501b101c7431fa300686c106eb8255cbff436980ddc0488145705ca4bfb05d88200a17291314098e0a130e1b4be7a1b1009f440d2080285ca461b05f8d0d8206c00bab0104508ec04ce028621bb11bb68d8606c581c600d94063242f0041e8497a17291bae0e2f03192255c0bc214320802892f42e5226281316098e077d231380a2c86ee43608375c12ae1426125e870c470d21b041b0c0d9e06cd82568b9ac24bd18ce894744b581718117e8c7e45bf089e86332329884a41ae91aee8caf065b033c8233684c9136d058205fb02abca4ec23cc40bc5ebc497c235c11ec24fa128e86d946c30366c4574235c24942b992360124a0cb8335e14bc4f0208f808da215b0bff13cf103442bb21b1037e413e82e9c118610cc042e2b8106f4437b237b90d820d8b06c701b600da20e172055092f449f8115808c286d14887a362cbadc319d0db08db74360836380de80708038f015450b928a6705c50c7e8497a2dac2ee217664300836a91b5c8daf4830a1b041b160d8e071b81c441c6c5d9e0c0206d846dba1b041b1c0708070f838bc0e3c05c942f89760824b224ad11cc5d3e17ec303a10be04342b410c674319218c50c8c064e18fd06f605338551835c0c5a824b2450881a41005125e86c0036c01045112c251e0c2217420904251e125e8456053b0251d14cc1546125c8c664294040483c4417790d548d564657819640d7406b023c50bfb0c09092f45b70c6785b502d983eb440790d8806ce0368022b845fc24b912ec04b9127d06c4203d0daa436086ee8830892b8b9284008200231990d0006a602e82424c17d413c109e10c6645f302f9c302418442c8413304db432d833d416f84a3c32bc348c44ac607419a4249416c4157e15da14ee048612dd0b7f22e30caf067904da8200a38dd1c7486c10362036781b0e046242260411820022128108c405e2d9c897702a0012e02da60e5f2e0110c218fd1228466d2336d0cdc8cde466fa32bc0cb20cb6032e032ec19e40d5f06b70331c0d020d4f067d835e818b696ea45cb129f8200231992dbc8be60320031dd17f605d0440704298114e13c21716251e0c088f8e2127092f4633a29dc0a780947463f236dd1b1c1c7a0d8238de0800898604c381c90080c4df6080096c9440381018173457c218cc96af0b5b05adc2d568be705f502e580c08965546afa1ac5195e0cb6066b012450924846a2c5b16b208010400463322f982d568806040505678af8410010808080e02e615d9891201245092496a4423505678b2ac17e863bc100118cc966e4b3e05a3c2bca13c0063ba5899183c15de4415020b82c62067c0353026dd212609ce43022411067f41001125c93af09c884d04276c093e4a97026dd08f408f6040ba26f8105e15130a01017410c0893fc0d4d0c664a69059c1190e04e20917a19f1195e068a06b7014c50a04316e2bca118c2ccf164d4b30857942cce8caf0b16a2fbcb2a431991a2e0d6e0547a316d0a74489618cc8c870b2a232bc1ace0d6e062da14080bb40c2e446d1655842308178b0d95c084972319919b406ba049f231dd12be4a860800892e4b1c24e44127c88f304af811e811ec128c0b1ea32bc195c162d440ba20bca92c31991adc0c5a462da1908a84c31992bca13c0063ba5899183c162d46578345c151e8539299f092e466d01a000d4c093e4849814e49ae4316d1adc8d6f435c232bc0cb20cb6066d01af81a341370151f0400463321018101c160945f302f9c18de060446afa1ac5195e0cb606b5033580d70049149ed8c5a820021741244806a646a721245195e06590425011f011ee084606b701a041ad6101627b50c66462da35b91ade8caf032c81ae80d7c0c8a18ef0ef32bb30caf278b0dd7437621b041b0c06d8071b837a820d44e0e23c2277e125c86ba46bd232bc19760d17066f95a686332307c0c8406100ad684718200224b918cc95c14204810f810fc0736024d01741244812a103532353d09248caf065b033381adc0d77062da31dd183e061008e30f8e020023199102e8cae48f8a32bc17cc0be706af860487ff833280d30069a035882bf80c0884ee022c058489d28462849723339199e8caf032c833680d18093e429c8a8f8633219100a5c058e08e304004860081785cb02e5c0b980b9a09f88489023e2049142492554c2af8840044972202808f808f70a97225382b020c5b46b7235bd0d708caf032c832d80d7406be068d121d860f0176829f813c00a848c5a8200224b9102e94ed043d810f810fc087f024d022bc2542156a43090184425228471435d232bc667431991ffe0c5b46b7235bd0d708caf032c832d80d4c06ba0667834bc0d3406b1084ea31dd17de14f642c222bf90b70099708e304004497231991ffe05dc05db04f9918b68d6e46b7a1ae1195e0659065b01ae8199e0d47035f033281a34069a0358848740c088bfb063ba54b8102e887b021f011602a62058442ad140682ae02bdc280611c60800880a047994cf83602361d0d8206c40384038e882dc1001125c8c664912012450924846a04170533d12be047a047b0544d0bb40bef0a690316d25424d7e2a048c1e0a7e031692a128bfb030221ac5196c067a136d0c66463ba31191aec86591ad7065c067b09b682002316d29ec8d734417032eca41c35b90d708caf065b01ae80d624a7e18b685de46b7a19646ab42c387d5c3ffc7e543ffc1cb68b0e1cd7092e4a64053a5093c5176298c94cd0a6981001102e8cae432c232bc0cb20cce0348835b81a3e0571462d2316d1596861203088188008e284ba279d046a29a105da05f913ac87b7024b9248224fa125c893a0920847c424484a1a0b0405f8293b0400449725230102e94be449d012e02448124a29748d6e465783478a344319918b68c1e02ed02ee8293a8b0702c1052890cd28cd64657832d80d7406b1030222fec18ee892e463321498149c0528049b14828249212410a800a87025d149b8573244a8607424b918cc94964294049049434319929228caf0987218e0a41419780cc0067e020ca4f54224c32b90cb08caf032c819a40d220d6e068f850bc248419b024941001195c0cc60340034781ad408174a340316918b685da05dd051b128d60490433521964197c0661067f0106513941126114e277a0a200c464597938286b9235cd0cb80cbb067b0349c0cd805714565a4f60099845ee0800892e463323ffc23e21241091204a19087c087e040302028093412a10a168124909208a870a1b04a4418ee8c5b45f7835b91ade8d724657819640cb80d1e069d8351c0d7c0d270645215c516ec8acb42cb0590835d235d9195e06590348835b81a3e057148db0c5a8a14232bc199c0d6e094f0c5b8633234780d741291063ba316d17de0d6f435c235c90cb20cb6032e0333c1a8e06be068d01ac419ec0d270302215c5159694064a06a2a1c16de322a18cc849142cb04f8909b4864404ed8a8f87ff811c516ec052e19150c6645fd8424d218831de090c0a770a310caf1abf0d6e46b9a32bc19760cda033613e7849723199149c052813bf0400449721028118e0464049d81d580eb24d92195e0cda24511228092505dc05db0316d2314303a0c220c5b48ba058e8361236186d3c361c208c32bc679423dc9ecc311862d411f062341001165e13c60921040044e5a272910540a87092506a6465786698334019a80d240d6f0248a15c518b48b2f0901082e136d0cf2136d04004212010984ef4211c4efc14e817f6060446afa1ac9195e065c066d0346c24502a3e18cc867c467da32bc0cb80d5f035e11e286332190814be0c5b44dba35b9195e19f2128e8551487606d883608d9e87ff834ec1a8e05bc163d0c664677035d818ee8a5f0297099a8497a27d8089c046246cf21b040db00b7f128f094e127d0c66466d2337d195e0cbb06af835b81af40604462da2fec0c8431de08f424fa0d88361e200c15460ae28694465d833dc4db4272c298c150009701228466da1964198e0681045390178330819c419fc04a944e504488497214e414fc093e44a78c8a8633218200eb20c5b48fa235b9195e32ba244812422450124609602a3e102e88f3127d0c7746b7232bc35d4257c2784205d11ec046a127d04004633230780bb405dc05dd01848268211f4099a24cd8102e884b02b8a1a451a4c8d274657832d80cb806ba0358835c899cc3199195c865a4657832d81abe0d6e06bb8181118b4864a18ef040042011318863324c91195e0cda035d048a018ee8491466b219b1196c0cbb0358835cc0c08864a18b50c6643348357c1adc04914302231692450864a066fa31dd197635ea18cc92f5098184c39195e069106af835b80ae292e40c09092e466d034782450093e4258023d8151e8d1a465b03498918431990974046a0249219a519ac8caf065b01ae81a3406b1063ba2a3d0c981812125c8a8709762253809500492420ca19a90cb232fa18cc92d0030224b75195e069106b7015c518b48b2f032502b2d18ee8d1f432c8d7684972319919b40d1e06ad824f90bfc88f6032502b2c18b4857148d78d7282002357d0d6086b1465781964196c067c067f0345819ac04dc0298a12491054272e0800892e4633217410d4c8d4f4354a32bc196c0cbb03348345c0d1c069106b3835b80cdc0cba062da48a023e804914249248b8127c84b0047982a3d102e8642028102368617414e817f64a7223c8319a0c22061208e304f0434021a05195e065906af835b81a9c0604462da17682e8431990bb40c1e09460c77844d8947829d02fec0c0884f046afa32bc34041001125c922808fa01245092492604657834780d4c06ba02e8249c11ade86b846b921964196c065c035f034681a4e48da08008c66462d2316d0bb405dc060f031dd17f60c3e030221ac5196c0d2602b8a212c565c1001125c8c6643450345c0d220d5f06b3835b8242a8c5b424c014e411ec08f30547a205d0a040642046d020bc0a628c2e42b8a2fc815968604468fa2fec0cb20d7618ef0c66466d219b919be8caf065b032ec1abe0d6e06a7835e88f344874127c88f604798205d105e0acb0ae304e2136f040042350235c102e8aba042585718497212e8097024fa0c8031de0cd2918c433624781197605da06b98c5b849723199129c094f0547a14e818ee8c1e2221040043348345c0d1c069106b70316918b69206465b01a401a9e05d042ee046dc2b8c1001125c8c664337035dc127c84ba02492253808d408d70547a205d0a74084b063ba15c5183c2aea0800885e043388178633232b90cb48cba4657832d819760d5f06b7035dc0d520c5b42e821768183c060445fd8c778633219a519ac866c4657832d8197606a6035d01ac41ae605d043022316d17f60c1e18ef092e4334835b809228c5b425d01844127c85d04337232d86a7c3359196c346a125c907a049f212e809228669466b232bc196c06a6035d01ac4859c212c165e2b2e0bdc0bdb0fb904004216010c040bc335d0cb8349e092291800d63040142e5215781576041142ec210a810ac0aef45e5027a913d689f313750caf0657081782670266c535c10010cb4067a08520817835305d0883d04220212286644333232bc197606a6035d03598859c1741195e1a9a22441ae2183e316e0800865a066b0205d08f812420b94857845df1121865b0cd682ad05d087ab218807e3c45cc679416a4086c0c5a48bb09b68316233d90cb835ca22e435be195e343e0cb234ee16fc443e16fe04014497a440909f411634437810e808228d8748a081b100db4251e125e915608308172512568708470b21b041b1606d803688251d12cc22fe0802892f48a40251d0db086d94360836181b3c0daa06cd822fd1256884f115d092f44b5812d0117e892b436821b1036b4319d0d808d87436081b100e100e3a21d305ca45e582f28328c319d0db08db74360836380de80708038f015450b928b7e21e90b7e21e705724358a32d8693417410bf0303a0a8426da136c8c0e433d232d8358c15e82c0419583f4441084a3c24bd18ce86da06f581c281c74094742e4a12d80b8c055143240c7e8362037ac2a8c2fbc645424bd18ce8d9e4368a1b041b1606d8071b83858128e8c7e42e305c9853d8c7e8497a319d21d605c945bf043cc128e86d846dba1b041b1c06f4038f015450ca031fa125e8c6742e3012d818fc8551471ba1b0437a44380497c4398497c172516fc05c618fd06d0036d01c2808c0894744b585c98384238591c2e86c106c5836380db006d106f70251d08c0896a0aa305ca470d81c640bb0863045e5863282c30fba849722a3d0960123a080084260425851186332414c2128303a1a9e8cb61aef0e37436087088633232b92174422218cc8cda483d232bc17cc0be7204705ca45df01788319414e84efc414c84ec1741159690511a9d0906029f096e820024014497432d832d4100110b6412a159615c215e62bee136e84e0136d04d209b50d860dd9040047ff8159010960b8709650c66484c22f9c2126905518ef0c6646052181917cc0ca718ef0c6645f385d08200224b920fc081742288216c08b2906504bb093e8633232b90cb48cba4657832d819760d5f06bb81aa4838424b9086410630832893e8633233690cdc8cdf4657832d819760d5f06a7835e820a60c77482a85d0849723ffc1eee24fa125e897b04bf0947849724164633412e408a4116612ec088608b50daa436b21b040d880e370385040182e4c18682ec418e849f424b918cc893b18ef0ca705f78c0e865302fec3034196468fc24ad092c848404750411821902adc573410c840bc32bc69f410010ac8059942100572832c86b084db89df836086d882e82205d0d528cbb19750caf06b70c5a836081b100d8006d60208a1210495c17e02e8438e8200c40b608028d87036b01045120e24ae0da006da03850118908c2892f42e4a25ac12b4251e0d821b021abe302a147c0bdb136d052e028d0a8f8200a361c0dac092b424b2241c08e8104613dc277a0a740bfb09e309474455041184f784e48497a319d0db40deb071d040180aa28a7a053d8251d0b8031fa2002319e102e893e432d232d8337432a8195631fa

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20078 24173 == neg 20 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| pos 51 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 110 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| pos 51 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 110) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20078 24173 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), (sz.lift (by decide) (m.bitC 15 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 39 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 27 1 0 (by decide))), (sz.lift (by decide) (m.bitC 27 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| pos 51 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 110)) (b20 : f 20 = true) (b32 : f 32 = true) (b39 : f 39 = false) (b45 : f 45 = false) (b49 : f 49 = true) (b51 : f 51 = false) (b56 : f 56 = true) (b72 : f 72 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b110 : f 110 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 65, 78, 90, 99, 102, 113, 145, 168, 193, 206, 221] := by
    by_contra hno
    have : (neg 20 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| pos 51 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 110).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 102/2=51 by decide, show 102%2=0 by decide] at ek; simp [b51] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b51 : CertH5.Sinz.extAssign p w 51 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (51 : Nat) = CertH5.slot 50 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (50, true, false) (by decide)).mp ⟨i, (coord (q i) 50 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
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
  have b110 : CertH5.Sinz.extAssign p w 110 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (110 : Nat) = CertH5.slot 45 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b20 b32 b39 b45 b49 b51 b56 b72 b84 b96 b103 b110
