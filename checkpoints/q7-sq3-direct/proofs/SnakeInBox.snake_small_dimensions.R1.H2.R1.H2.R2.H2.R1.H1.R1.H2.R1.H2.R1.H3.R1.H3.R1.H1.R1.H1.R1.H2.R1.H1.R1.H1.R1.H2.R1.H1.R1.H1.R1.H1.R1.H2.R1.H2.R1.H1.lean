import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9866092675) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))) (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))))) (.fork (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203)))) (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927)))) (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 12645390409731) (leaf 21441483431939))))) (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 83022725570691) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623)))))) (.fork (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))) (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157))))) (.fork (.fork (.fork (leaf 40134925950981) (leaf 22541666230281)) (.fork (leaf 40133852274697) (.fork (leaf 79791760605869319544422404) (leaf 92919001325703)))) (.fork (.fork (leaf 110511187370119) (leaf 110512261111943)) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261243017) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 94018647187587) (.fork (leaf 1155085) (leaf 15944059559941))))) (.fork (.fork (.fork (leaf 24740152582149) (leaf 42332338626565)) (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42334217707533)))) (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269272494218)))))) (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 17043571204103)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))) (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 25840603750407) (.fork (leaf 81605370723245044522893318) (leaf 96217938911367))))) (.fork (.fork (.fork (leaf 113810124955783) (leaf 113811198697607)) (.fork (leaf 113811198828687) (.fork (leaf 9346855575561) (leaf 44531361898505)))) (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 83418980732527781374738436)) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136348821)))))) (.fork (.fork (.fork (.fork (leaf 122108149311589196837830788) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863)))) (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 30238650327047) (leaf 47832447049751))))) (.fork (.fork (.fork (leaf 84023517546408279848181778) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118209782210711))) (.fork (leaf 118209782145159) (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412655427718))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1253401) (leaf 13745439023113)) (.fork (leaf 48929945346069) (.fork (leaf 48929945346057) (leaf 18143619751945)))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)) (.fork (leaf 119307280507017) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 1946378259)) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 2080595987)))) (.fork (.fork (leaf 2080595979) (leaf 3959644179)) (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))) (.fork (.fork (.fork (leaf 10537361555) (leaf 12550643867)) (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883)))) (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381))))) (.fork (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 18144022454295)))) (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 86441664369572614550765582)))))) (.fork (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (leaf 35736342749209)) (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817))))) (.fork (.fork (.fork (leaf 35736342700049) (leaf 106113677910169)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 123708011454621)))) (.fork (.fork (leaf 123708011454617) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 1351717) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 55528894275589) (leaf 88255274378863047984037892))))) (.fork (.fork (.fork (leaf 88255274414891845003001860) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 1368103)))))) (.fork (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 30239724199943) (leaf 56628540203047)) (.fork (leaf 56628540137479) (.fork (leaf 88858040197222780681601030) (leaf 88859811120685952419553314))))) (.fork (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615)))) (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127005338427527))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 128104447402149) (leaf 128152926073696271925018760)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864))))) (.fork (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 33538124898341) (.fork (leaf 33538124898317) (leaf 90671650296583557193433100)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301)))) (.fork (.fork (leaf 95119232770189) (leaf 130303739076749)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770408741611182047372))))) (.fork (.fork (.fork (leaf 1433647) (leaf 34637770743823)) (.fork (leaf 61027123585067) (.fork (leaf 61026049810447) (leaf 61026049777679)))) (.fork (.fork (leaf 61027123585039) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 1450033) (leaf 62126769446959)) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929))))) (.fork (.fork (.fork (leaf 106114751783085) (leaf 106114751783081)) (.fork (leaf 106114751766697) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 33538661834773) (leaf 64325524299827)))))) (.fork (.fork (.fork (.fork (leaf 64324987412501) (leaf 64325524299797)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)) (.fork (leaf 103915996995749) (.fork (leaf 99517816152213) (leaf 131779851142528144019587220))))) (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 65425170161715)))) (.fork (.fork (leaf 30239992635415) (leaf 65424633258007)) (.fork (leaf 65425170161703) (.fork (leaf 65425170161687) (leaf 65424633159703))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 93696104730988573316399126) (leaf 105015642841255)) (.fork (leaf 100617327796375) (.fork (leaf 135802505322663) (leaf 132384387839312852956790934))))) (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542169) (leaf 66524816023605)))))) (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529)))) (.fork (.fork (leaf 106115288719513) (leaf 106115288703145)) (.fork (leaf 106115288703129) (.fork (leaf 106115288604825) (leaf 136902151184553))))) (.fork (.fork (.fork (leaf 136902151184537) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))))) (.fork (.fork (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 192) (leaf 4362592317))))) (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929)))) (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8657575993) (leaf 4362477601)) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575601) (leaf 12953575585)) (.fork (leaf 17248559295) (.fork (leaf 12953559217) (leaf 12953559201))))) (.fork (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))) (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))))) (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 55530505183301)))) (.fork (.fork (leaf 42336097181701) (leaf 55530236715013)) (.fork (leaf 97926681115941660810297348) (.fork (leaf 117111747322053) (leaf 125907840344261))))) (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (.fork (leaf 125908377182341) (leaf 136617030250594996665729156)))) (.fork (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807))) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56629748359175) (leaf 98530627489893313900199942)) (.fork (leaf 98531217821732469624815622) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)))) (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))))) (.fork (.fork (.fork (leaf 118211393151111) (leaf 127007486173319)) (.fork (leaf 1646665) (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 128106595147913) (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437)))) (.fork (.fork (leaf 51132458688581) (leaf 51132727140421)) (.fork (leaf 51132458639373) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))))) (.fork (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939107644646129676) (.fork (leaf 100344827939109294114897932) (leaf 114912724033677)))) (.fork (.fork (leaf 1695823) (leaf 61028197556239)) (.fork (leaf 61028197523471) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100949364644900102929465358) (leaf 131405666967751)) (.fork (leaf 114912858267791) (.fork (leaf 131406606508239) (leaf 131405666967695)))) (.fork (.fork (leaf 131406606491847) (leaf 139639713815582235803861190)) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))))) (.fork (.fork (.fork (leaf 139639713815581685712470158) (leaf 1712209)) (.fork (leaf 62127843434573) (.fork (leaf 62127843434513) (leaf 62127843418185)))) (.fork (.fork (leaf 62127843418129) (leaf 62127843385361)) (.fork (leaf 114912858317001) (.fork (leaf 123709085573325) (leaf 123709085573321)))))) (.fork (.fork (.fork (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506)) (.fork (leaf 121510330785989) (.fork (leaf 121510330785941) (leaf 134704470319253)))) (.fork (.fork (leaf 134705007206597) (leaf 121510330671253)) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))))) (.fork (.fork (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)) (.fork (leaf 1761367) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)))) (.fork (.fork (leaf 135804653068439) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860602721072089448598)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 66526426882121)) (.fork (leaf 66526426882073) (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)))) (.fork (.fork (leaf 123709622509781) (leaf 119311441764505)) (.fork (leaf 123709622509769) (.fork (leaf 123709622509721) (leaf 123709622493385))))) (.fork (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 119311307448473) (.fork (leaf 136904298930377) (leaf 123709622395033)))) (.fork (.fork (leaf 136904298930329) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 1810525)))))) (.fork (.fork (.fork (.fork (leaf 68725718491165) (leaf 105181121531399715726983196)) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797)))) (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 121510330736797) (leaf 139103053717661))))) (.fork (.fork (.fork (leaf 1826911) (leaf 69825364418639)) (.fork (leaf 69825364418591) (.fork (leaf 105785658228184424664186958) (leaf 105784551419033653416149022)))) (.fork (.fork (leaf 105785658228184424664186910) (leaf 105785658228184424664121374)) (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140202833862863) (leaf 123710025097375)) (.fork (leaf 140202833862815) (.fork (leaf 140202699579599) (leaf 122609976598687)))) (.fork (.fork (leaf 144476007398866557538582686) (leaf 123710025212113)) (.fork (leaf 141302345490653) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512))))) (.fork (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6913040483) (leaf 7181475939)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307)))))) (.fork (.fork (.fork (.fork (leaf 7181492323) (leaf 7718363235)) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7181459523)))) (.fork (.fork (leaf 7181459491) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 16309330147) (leaf 15504007331)) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 57731139264581) (leaf 57731139264549))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))) (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))))) (.fork (.fork (.fork (leaf 130307497681061) (leaf 134705544192197)) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 1892455)))) (.fork (.fork (leaf 61029942616163) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))))) (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 135805324288227) (leaf 128108608643271)))) (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 135805190037703) (leaf 135805190037671))))) (.fork (.fork (.fork (leaf 127008828350631) (leaf 1908841)) (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 62129454243881)))) (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 62129454227497) (.fork (leaf 66528037642313) (leaf 66528037642281))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 136904835899561)))) (.fork (.fork (leaf 128108474212521) (leaf 136904835670185)) (.fork (leaf 147498100659037338362216648) (.fork (leaf 1925227) (leaf 67627415068771))))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))) (.fork (.fork (leaf 138004481728683) (leaf 148707174052606756505026764)) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897071)))))) (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 110621361574202983892762670) (leaf 140203773452463)))) (.fork (.fork (leaf 131407143362735) (leaf 140203773255855)) (.fork (leaf 1974385) (.fork (leaf 62129856716849) (leaf 111225898279995991999184976))))) (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438643) (leaf 138005152948451)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867061) (leaf 66528306044981)) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053))))) (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 139104664330421)))) (.fork (.fork (leaf 134705544077493) (leaf 151125025727869210456785076)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))))) (.fork (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975031351)))) (.fork (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))))) (.fork (.fork (.fork (leaf 136905775440055) (leaf 140204310323415)) (.fork (leaf 140204310323383) (.fork (leaf 140204310192311) (leaf 135805189939383)))) (.fork (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790)) (.fork (leaf 151729341059218685667492022) (.fork (leaf 151729562420147570182111414) (leaf 2039929))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440393785) (leaf 66528306077753)) (.fork (leaf 66528305946681) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825207992))))) (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615723) (leaf 8389615675)) (.fork (leaf 8523833459) (.fork (leaf 8523833451) (leaf 8523833403)))))) (.fork (.fork (.fork (.fork (leaf 8255332459) (leaf 8255332411)) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))) (.fork (.fork (leaf 16980598971) (leaf 16846315755)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))))) (.fork (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084829) (leaf 68727732084797)))) (.fork (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991)))) (.fork (.fork (leaf 69827243728959) (leaf 69827243663455)) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))))) (.fork (.fork (.fork (leaf 141304358985951) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415)))) (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313)))))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 141304358772929)) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4227337) (leaf 4276489)))) (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967)))) (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))))) (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4243741) (leaf 4210975)) (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4243749)))))) (.fork (.fork (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4276519) (.fork (leaf 4227369) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4358443))))) (.fork (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4358445) (.fork (leaf 4210991) (leaf 4260143)))) (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4276535) (.fork (leaf 4227389) (leaf 4243773)))) (.fork (.fork (leaf 4211007) (leaf 4260159)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))))) (.fork (.fork (.fork (leaf 4325697) (leaf 4243781)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401)))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323)))))) (.fork (.fork (.fork (.fork (leaf 4342091) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4342093) (leaf 4211023)))) (.fork (.fork (leaf 4211027) (leaf 4211031)) (.fork (leaf 4227417) (.fork (leaf 4276569) (leaf 4342105))))) (.fork (.fork (.fork (leaf 4243805) (leaf 4211039)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4211055))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4358513) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215))))) (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))))) (.fork (.fork (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4211071) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))))) (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4407687)))) (.fork (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613))) (.fork (leaf 4440469) (.fork (leaf 4407703) (leaf 4456855)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))) (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))))) (.fork (.fork (.fork (leaf 4440477) (leaf 4489629)) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631)))) (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4473255) (.fork (leaf 4424105) (leaf 4473257)))))) (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))) (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879))))) (.fork (.fork (.fork (leaf 4489647) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440509) (leaf 4489661)) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517))))) (.fork (.fork (.fork (leaf 4424137) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755)))) (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4489679)))))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4407767)))) (.fork (.fork (leaf 4456919) (leaf 4473303)) (.fork (leaf 4407775) (.fork (leaf 4424161) (leaf 4456929))))) (.fork (.fork (.fork (leaf 4489697) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (leaf 4473321) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4440565)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4473337)))) (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))))) (.fork (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725)))) (.fork (.fork (leaf 4407807) (leaf 4489727)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))))) (.fork (.fork (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))) (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))))) (.fork (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 14362001419) (.fork (leaf 1794059) (leaf 1794187)))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))))) (.fork (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))))) (.fork (.fork (.fork (.fork (leaf 1335443) (leaf 11543085075)) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606)))) (.fork (.fork (leaf 12080021523) (leaf 12214255635)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))))) (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643)))) (.fork (.fork (leaf 13422977096) (.fork (leaf 14362001427) (leaf 1794067))) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099)))) (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040))))) (.fork (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680)))) (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 117657945423896)))))) (.fork (.fork (.fork (.fork (leaf 14698086424) (leaf 123155503644696)) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432)))) (.fork (.fork (leaf 16308699160) (leaf 11543085091)) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))))) (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363)))) (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 1794083)))) (.fork (.fork (leaf 1794211) (leaf 15033172003)) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155))))) (.fork (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (leaf 95669054717996)) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516)))))) (.fork (.fork (.fork (.fork (leaf 13087637548) (leaf 109962706092076)) (.fork (leaf 117659287601196) (.fork (leaf 14698250284) (leaf 123156845821996)))) (.fork (.fork (leaf 11543601196) (leaf 15771992108)) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 100067235512366))))) (.fork (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 117659421818926)))) (.fork (.fork (leaf 14698266670) (leaf 123156980039726)) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 11677884462)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16308879406) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 109963242962996) (leaf 117659824472116)) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116))))) (.fork (.fork (.fork (leaf 15772057652) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 12214296630) (leaf 12550848566)))) (.fork (.fork (leaf 12214362166) (leaf 109963377180726)) (.fork (leaf 117659958689846) (.fork (leaf 14698332214) (leaf 123157516910646)))))) (.fork (.fork (.fork (.fork (leaf 12214689846) (leaf 15772074038)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923)))) (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))))) (.fork (.fork (.fork (leaf 14362001467) (leaf 1794107)) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603)))) (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 14362001475)))) (.fork (.fork (leaf 1794115) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611))))) (.fork (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 1925315) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 1990851) (leaf 117661166649416)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))))) (.fork (.fork (.fork (.fork (leaf 15772221512) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 14698594390) (leaf 123159664394326)))) (.fork (.fork (leaf 14362173526) (leaf 15772336214)) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 15034179680))))) (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x7ff94cd9097a0ea6076f83cdc0f4a8f4f07ab5283848fa3ffca6588460024a83a781dbc0efe43c081e12941c247d0cd48fff297f214e414ec075a075b83bbc0f3a0fa703ea01f640fb48fb703ee03ef81f7e50b742c5143741e2ed3132985898c2982c2ab90968056a0846a1c19141e0dee1db5d132836d21a500d8c05320507812e0badd1ca50b804ff1422003c5d0b8448370fb10fff296534bdd1e7e07a645c792bac3d0c3ffca5e68ebe284e076587ff94bb50ef40eff45c792bac3be43ffca5d08fce43f501fb2941c3ffca59e52e3431e14a0c7fd43ffca5aa0ff707fd81f981ffe52d607ef2283c1ffe515603c8b43428814162a61ed4a800b924aeb0507949a9a2ac1e521ffe07e803fe32bac171e1fc217aed28a295d22fd817ee0c4e03b403c180fd00ffe293b83c99141e4a3f03f8343aa88bd4ae10f4949e6a56a8f3f07abd2718200b4ab10824077a03c2949dca3a2077c68664ff187ff94a881ff407e607e703ffc95d6504247ef349de86854a54a53e8fd6a5070bd76941a17f00c7807fe0507928fc0fe4d044693bd0e5875f03b3c1dac0ed72945a283c0900528c28ae876182d6d26ba941075087ff811040e9c075203b223b380ed40a0fa4d50fff293ba3af80ef40f3f03f201f990fd00fd6a4f10a0fa4e10a0fa4750a0f2938944f1189c0ecf03c1522e83d44ce387ff83b1c0efc0fef47fb526aa638d24ba930a3b181df60f4703f201f940ff007fa251fd14e8200349610818076e079f01ea895d607a0686ed1c385eb3492d0bea0769078383f5ca4a04aeb0fe3058a05c793fc508804dc61e4f0400448fb48e90810040a044301d780ecc523f03b034558a1ba3a7e0b144c7f055723a7d0b5b31ee155c8bd66916a2f9c0f0007dd03f4948b80f2484bc2575943647efd2bae8ab548911ddc07d503eb133e00f18caeb07d7a2e5e81ed48790b144bf4251fa2b78187d47ce0800891f6904a205c08c2046203bc83bdda3b8d21103b622e5c92013fc60a643bd10352148290b804ff1442f4c38825c0486a903a2b7a8b25480c0fc44e62667c412da861347e9200e8e8f46f7145750dec3b21289bcfbfa89a93fc5764286f646f701c18211b346e155c87e2465f81a40a2fed17c02970297c14ae078d43e623e1d097851dd42b3015b00d221007637883a3d35000dee8dcb05ad9299040147ff945f8a3a08412023001d381dbe0eff68da01df10b5b31ca1ffe51bd43b701e701e7c0f4703d2a3d3c1eac4aeb03d034709172e51561e1d0aae67f8b45581e1c84bca1af0bd747ff946cd17ec0ece03c081ff1a3684a3f0fe1058aa1bf0fff28d383fec0ec80efe07e7124590b140fff28ab01e45a1e7440aa33a8ec6077d81f941fec519e42e0143050b1545ee947f39ea0800891f68c7a118408c40eee03bc81e100d204aeb25fa342550b800b9781bd518923bd928fc17aed0ca42fe50df82e0146050ed4415e6860a16b4172e51561d3f517d42c550cb8348517a875350a685c7d0c98299517aa8ab5158865f943801ffe4aeb28b2145cda1be1ff21ffe516e03be03f790fdd457a1ffe5169077f83fbca2ad45720920d166449bc8b5a8ab145628ae43ffc1dec0fce43f503f19a2ad43dea2ad28aaa1e743f61ffe50f327f8b43f686a43fd8a2021fba1ffe514d476303d1c0fca0fef43fc03fd8a2661fba17ac8fff28a1a17d00ecc07e903ff03fdd1fbe8b8f9b8d0fff289e21e701e7c07a547ab142583d041001123eccf842210221a5a743ffca26933e21ffe26360fcd0b8f9cf50fff27f8a1700a25a8b8f1f6d0400448fa3ffca23e8817023081188092a0efe5b2481db1a19e0774452f491b87ff94471171e1f6a1ffe0b8f03b201f9899f01e46155c8cd647ff9442ca2048cef033c03b380f0207dc03fe212f2882433591ffe067503b501e101f7e50fd1ff70b97034850dba87f23b181df607d9a1a705ca9fe350f645cb943dca1d24ff143f250e1856f50e483c801e38825b3fc6781c50cc2872943a8a1da50eca1a104400f1b50e42096ce7a82200f268248212740ea08b979fe304400f290ebf077b01fb286b43fda869c32fe43b42c9c0b594236172e04409fe30b5f0593d04c85cb93fc5a120d87a9b428b970f1d05ca0f230fff03bf141987f7c3ffe62342ab915ae4ed6211b04400edb3c56922d4da19cf50fff07ef23f180fe007ee03be01fca85d42e3e7314f1581f8c07f003f701e840ec00a0f273121700a16ccaeb1f5d0a0f285483bdc1fbe07602855a12e00b88262f4348014ca47f459ac0d21294278ac876602d6bf6d8200a3ffc103e0410022083a781d6e0765476783b5a84d52bac171e1d86141e05ac059391992846c2e3c9fe28aae45af8ec859afa578e0dec8dee0747cd1c824821a4024e25083449b83c180ef8c91303b6a2e5e82ac3359a0e4d07b467781da00fe08b962489d063a83c21d8592274176a0e88ff603f722e5a73d5414ca0a94112a0d6076103f801fc80fdc4e7a682b4a50a48994174a0c887f907fb01e41172f39ea825a0aae681e941551e4c84bc282a504d8248212740ed00ed703a822e5ca0a93efe0b81414a9fe2885e800b4913a0a30532a0a14aeb825b066642e20aab5317c2d7c17ae8cd66822218a818ac0c570316140e43f8539e99fe21fca1ffe07fc07fd83fbc9f7e3f7a1ffe0fb643ef01f8679ec2ab9987205ac281a229ba819d40c896a23c9a090050002816258150d54bbc895c30aae66e881ed59ff4500842b3015a0a0140f7e6810a37ba80b412411bf60716038c027b913deccf54280a129409c8455d123d070227fd82479091cbae360a909a5008d80705657521bd41c5e62c6779e3bd38b732df0227025e280e08870646f3837b80e010512155c850a02d601ed5850917c2136c4106155c8a5f029701f210fa285450264840c1713227ba17ae8cd647ff93efd0c780c7f0320019040c840cee03b503b5c0f08078607ab03efc1fac07fe07fda283c0d200b5f055733f250968056d02b502b5c09783c0b43ca237b80dec0e1f039481cd4829c0532247f0efc87f741388155ccb5102d601e5114dc45f94285136999cfa3dba1ffe4ee027dc214e41d6e0eef27d607da87ff93ec91dac078503f013eb07fd43ffc9f528ecf03c101f741fee8aae5dce1190e79fc1a409e500a0f0200a12411ffe4f86422081114088c049c074f03a981d7c076567cb22ab996a20a6e0ea10aae427112d440ea084bc27b9016b09f128abf052f81d618c984dd10eab4e8503aab23be47bc3ffc9e744f7d077f03bfc0f4a0fb603f3016b2756410050920cf4442300119008ca0936076f81de8103c04989edd3bef070f81ca41ced2442155ccf6a425e12d443b6c2ab99ec48ad60803a1d191bce070025a8cc5b855732d440b584c3903b6b3bbd14dc0917427693b700e0087014381238191dce8de7037a837b80df03bcf1de981c480e740dfa038a81cf80e2016051df5b2e3a444d3cf49e7c0aae622722b5a677c1bda782d35f455743bb80f3807d59cf50400448fa2ab91ffe0409020501108110c074e075b01d919afa0aae5dce02ab998748a6e25a78e9f85572141015ae056c0567015a4155c8fff0271014289e304f0b423003a781ddc4cef1dfd0400448fa3ffc0812040a022081108110c074e075b01d91969e3cbe1d3f0fff2781a3a981dbe079c267787a58394839da7374100117ac8fff277a22b7c0ae00571075f01de80faa07e64407817c81ebe85ac8d2f05ac25a893bbc9dd4ceee0eab0772444b93a1585080abf8bc54ee826c14eac8248233591ffe053e03ae03ed9093206749cb30fff02d493b6916be3bfe155c8a6e9ccf0a0f07ff93b3d16be1f6a0e0c8e0e46f701be01cec1afd5e64b60087ff93b3116be3fea1ffe4ec945af87a582002247d9cf84eb9420501108110c076620af32d34187e2630436d21a501a6c069e8cf70fff275b22d7c3f343ffc9d668b5f1fef0fff275822d7c77f43ffc9cf40fb6034801241155c8fff261c92d440f228a6e274113a6914be052e07c723e7d8e56cc4506f701c18877e59221ffe4e8507b3b3a41877e87064707237b80df00e768efb0fff27430ffed95c216fc0b0293a208b581ef68272c323603f0619877708972142058162f5c2ab91ffe050a26d323d9d779f17c21ffe0b5f0ecb4e6243f73399016be4cfe473721ce11bce0dee06f301ce80e520aae5e64933a10b2285691edf215e9b2fc24790e00ccff8c7d044026e307908248233599bee853d029f012640ce80faf42d602ab909c40690271381ee10a124dc603c6323fc09780a6e0593938e095c20b5f1d91a37b81bf60716073f139042c0a4cf522f78f5e85eba18d8713c862d4388a301c181e06fa072b059185eba186416be455d1dfb2247984ee0591613da37990df28de7037d038781cee04e95841cc7c85572ef3c77a64d8303c6212f0164e4e1d4b0292e3dd6e45bf018ee86e143712371d0d280696034c01ad41aec06ce037601b480d900aae43c6323fc14dc0aae4b028eb718c8e0f5e42750142888b48b5f052f814b891ec8f8647cba37b88c98cc4506fd81c5866b0247a0d204dc742d482d7c155ccc3926ef137849bd48692034892d4482ca3c7a197e0aae65a883c7994a08a6e261d310e985085816155c84b4025e49ca85572295c157e4dd8425e014c878f53740987497775fdeb37488ccd31ea8cce42848bdf0aae42b603498200e8e8f4299037b81e3c86f693f34b519b8b4d839a590aae66e0215a809784d791e3d04e20557232fc9b044a50478f229b80c322630436d236dd0dba8694069781a680d3c06aa034c816b02c0a3ae262f782178971c1777268c8f76a6382225c9840428422f145eb824822ab91ffe07d603f283f391f8c8690245281e3909780440053702d7c7a9e87284394a1ca91bce0dee037c01c100e8c0738088d23818200e05e95dfb2d8a048f535da6c0504698c8aec860970069026be4d7a82b54d7982d613438b5ec16b25e3c2ab915ae3e2f99f50aae45eb219a90c7a063e063f01f800ff44d5e269f212e015ae056c028501ed90b584918034802d7c18ee86191dc20f5e1764333a6155c8a57029a8299c0f9287d2434802a5c097005ac26a5245f51a4e8695434a01a580dd006c1033222418291530ec983ebd5d034f234f90d280696035401b001afe41264b6b4add825c01a409a60108d261d2401d1d1e85ac0299124851bdc0619037b0ec8667841c191bdc06f6073b4cf2a694a1fa41faf33e2155ccd1743f001fe81efe8509268d2ec850dec8dee038303a3c211a100705afbb84a683c11aa61d2e36de5942f590cd4ccf846278283c0970069002d6018e90dc286e4434a01a681a4e06a80350c6018557215a8211a870646f701bd81cec3cc979632a6d79930490466b217340b9d240e155c856d78170a0f025c016b230c427bd13dc84ca089d3b211e6482d7e6744ee107af08dee0394839d87992f5061bdd2d9608028bd7470f81ca41cecf38a08028bd747ff8130409840987075381dc00f3c07a403d321ea40f580690257581e85171e0aae5f4e1333914dd2f66155cccc54347015b00d240691257581e8597b4ef36197e0690257581e85141e04e205573320498308ace0284814281e5e879666562186499508532052f814b879428799479b211005c1a273e96a205ac2002a217a02cc18644c6086da46dba1b710dba8694069781a600d34069e0352035f80d8c06f0035501bb80d7c06990b0290da00f32bd7846f70387c0e3a073504e7a28bd0a30885e0220011981e1e84846485011c41e8c8b6778ed0aae425e4bd982d6919958cd3057a182c2fee0979306682b884e21fdea43802c0a403c1ff22158263741e0a33243b3e33245a307eca2aba156c055e0b3025c380dd886ee46ef2377d0d280d2f034c01a680d7006d10697035b81b3e0d57262b3ae28200a124108c804650246876d8557214240a144c5003d6a2758b9cc100198684c2d5ff2a1648116c045202cc21035106ee68a08801e460e008e0646f381be01bcc073a03880f326086c3ffc95d63f7a8cc6fd1e197f30620b592c560800891f423081189bbfc1154985a491c2226a1a850d3406e487bf0ab602af059812e1c06ed46ef211790d2c0698044b835dc1adc04ea87cd08978d5d08bf445f2421c08920896022910c78240463ba5ec2217897c84c0f47d381f5095d60fae4af53e30820021a409810840c079f12bac76501e8217accc0242fa83f5c95d63b280fe30bd665fe22f9c0fd24aeb1d940fdfa5f892e9897e84bf542002102895d61d82141f2fae0800881725758ef79d9422b780ebc077925a8811003c7416b0773c4005531821b691b6ec16b0dbb04bd03a903b780f3a0f3f03d403d5c95d6069003d0a110096a23c3e97aa8f3f2575cb2da5e9a3cfa58552e90974c0a0f034812f0197844aeb07ef81d801dee07f107d74b519dff2ef4c779e3beb648226308b95924983f152ef12e56078d5d9a87e2a57583f7c0ec00ef703f883eb81e3cca50430c830fc4c60cafa634aa36dd09da05a90697927d00d5416052337912107bb42b7895d63f1a0b144b5d25b71113d15bc075e03bc81f500fd20fd703dd214140b580690258a8ef4c779e160522f78efad971d23968bde091f430d018704c6086da46db236dd0dba8694034b034bc0d3406c6036881bc00d620d77035b036780ddc06990275111690ab00ab71e5ca198487cc92904453833e90ba024ba0800891f434812d8d08140442044301d980ed32d3e0e520e767a83444f456f01de40fa807e907ebcb51827c12d690fa9046a96b087798235444f456f01d780fd20fd7034812d41141f229696961e3a141e05ac20af311b5531c2f5996808be703d401fa40ffc0cbf1c2432bac0c324afc1fbf0bd7466b32cd10bf80bfa063f819000c82064203b501e101ead2bb2965684bd03a903b781e7e4b2c42c50fa72025d28fc3d0d2c4115bc075e03bc83cf8141e4b23251f8fc682c5016b0963a4ae10b0281a42472c18640d20263046dba34bc0d54160522f7c552a488a5b390db48db7658106dd865f8e1210c324b0a2583216a634ac100108184aeb222787a0a581aecd495f81f8a889f2be60d280d2f034d01a780d54069982113cb246f74540834846cfa4928138895d60ef7050781a404c60c6cf46dba13b48cde8d2f0355160587eb45f982c54adc8248212790e08870546f381bd40e000dff047fbbf686aba61c50d340ddf2cc10a5e71310400455722f591ffe0cbf0348030f8954284bd025f025f812fe04c003a883a980edc0edf079b81e701e7c0f4703d2a3d381e9e07aa07ab02f7c17cc4ab942b502b5c09780f0e4507816b64ddd2ad01e1c853205c30283e47c42ab909000a0f02d6924d08dfc8a57055b8297c0f30caa324cc215980d2246f1237e86a0195dc2ab90a146e7e155c8bd6433523ffc94fa863c031e818f80ce20769076b03c1c0f0a0f5707eb81fe81ff4ca8b0793a12f0141e05ad92a9053205c30486c610486e843752375d0d280d2f034d0349c1a7e0d4f02d6c64085eb219a91ffe4a62433901d981d9e078003c101ea00fd207f803ff017b40be0066c066f03fdd94cc0792429902e18141ef23a155c84bc0507816b64995295094ae4a5a252ea3b1a51fc3ffc94a00764947f0fff03ec929403ed43ffc1df64a501dfd0b8602d6810e8924b18ea155cca2a6524a12f01d3e076c078bca3f8507929101d3e076c078bc64da51f128e908c0074e077782d5e332411041d3c0eb705abc12ca5178f268946a877903ea464da519a1e7631e519351dbc36452515bc5683b501e101f7e0b578aa705c084710aae477b81d801e3c87f003be01e841f8c07f207d781d841f5c04bc0507927f8941c85692508928510b5246576488bfe4a396a17008ca904a6920a0b561fe4c030a5029282514ae46e842e04a06a3ada17004d384654709105a9232ba21784d38384864fa017023adc401d1d1e8dee037b06a0207d414b814be1a8003e6b1b943e2414c40a5c0a5f03e6a1f1109208cd664eba17340b9c0ec6077d83d1c0fc807f803fd01a4093c007ee461f412ca395a37b80e7049da03c8212e230bc2ab909780b970bd10aae649201a40924a49ab425a012f093920ef703f883f7c0f4007e2230b8f1e820022f59187c49b9425f025f812fe04c003b703d380f540bdf05f303c39170c043a74490bd664d9a17d41e0e0f2742994921a4d8b24983c6d26b97eda8b860f253c7c45c301db20964100117acc93224ca21030097c097e04bf813000edc07aa05ef82f980f408c3e24cc212000a640b868f210f0e649a0e6b910bce84692b80ef703f881f88930285c024c5919988cd83c7a4c60861c036d236dd0d280d2f037081aa892e296058c2f495f5318218700db48db7436ea1a501a5e069a037081aa80d32160524b8a14c822faf5a6155c8f1e6367a151492d28dee037b06a02372c2ab919ac87250747815b90aa20aa607bb219e50cf50dba9018c0f642993c9b85eb219a9187c494c42fa818f40c7c0f072494833190dd086ea4bed21a501a5e04368423040045eb3250515be057002b881de0101e05f2243b22afddb5524e10900053205c311ce10800891f423081189f26d04b10ed8c93342e0465682e0423682e4c03b85eb22f9c0be80fdf461f0fdb50b800b86211b079282e002e1884703c9e170cecce846e1d828e568dee039c491e984121ba12429043a16be0b8f8c7308978d4d3e4e53182498424341b8577f0f55e1ffe0fde45abc24182d6012e1f8d416b208e42f5d7992059142c8213a115def32a0b84117d1b03af1cd7ae85b3216ad09be6bf81b76155c8bcf42b68bce8220076c8220078c8200217087b003c981b03a45f6394521e24065111c17ae8729073b06bf5799209960aed85908557215a00d24100743a32379c1c3c0714039e8e2784f7c1005155c8bd742d61233d0ae40ae603c7212f08c8e044003d82142814dc0b5f058f21ca10e528de706f701d18200ef8b616be0aae645fa12f0155c8440208d213887ff6c647053701e5980b2850a034881a49de6c2ab91e1e3ffb6323821780f10c11a4285015b40ad519060802849042088104808c80465024d024d80e9c0edf03c3020780930487f42e01228d097005ac8c2f0aae43b6a12f04d38489c4b02a16b0c38d2208091887004380a1c091c0c8de7037a837b80df00712039d01d181bf40715039f01c40200e04401e6482c9c8c8e044e03b930c9009d910fe155c850a232387728557320140edac751025e11de90ad9207e155c8ad7905d0400455722f591ffe0ade056f815c00ae2075d075f01de00ef40f3f03ea81f900fcc87e807eb0203c0be4485342b502b5c0978108d43c6a1c191bdc06f6242aa16287654135e7bd707e245c3475c8557321080fc4972b23ae22e180b80078d642289a7082c2380861332142241d42ab915ac465381f5483442e0120e40f1a8aae42d611d810a1437a61ebf05c207e3a2d7c43883b2182330aae6406215b00ad205ac0c38c658a3bd8100117acc823425c12091097c097e04bf816b1d5951ca63ccd1ced08008bd6425ec7348200a124108c8046503a703b7c0ef4473803be320140eda8b97024621c010e048de706f701d180e711cf68ef48480025c1200d0e9c0edf03bd0f26022faf77a08008bd663cf22b7815be057002b882fb80eba0f3f02020203c17bc05f223ae216288f8247e803e62eca8155c8a672395a37b81d1e100723ee3e30a3eda247d0b5828f54c388784818ee889606e3a24b90d30054c39bf05a97665091f4335233990dd88ddf434a01a680d480d5e036881ba01aae0cce4bd683f1d0b8c47c80487a4e34916c2178087205ac1d8d0263c4bc8135e889d263623d3a19400a9a0666437421ba91baeae85434a034bc0d3406a80376037181a9e47ab421c816b07888107211c99766848fa4a21121e84a0245b0aae43e631e8c14ceeca2155c8ad60803a3a3d1bdd1cae8f02479b5e4d0760a3cca12f63c8410017b003c98207b2d81d22fa473802e211ca03f6c1001155c8bd6425f025f812fe04c0079f02f7c17cc20ca43d022b580b5a043a7423058a05c791dec8e4d03da7992461935fb05ac82bd4771425e81d480ee00f3f0787b1ce081ec8b970f43476743a701d7882bc8e9f42d4816b40ec08b971dbe3c04a3ad11d6d15bc077a03c6b1d71172e0aae4537011006f4b1b9e2e56d1668ea71d3e08008bd6425f025f812fe04c0076fc730a39c11cb5155c8a6e0edb0401424831cf108c80465076f81db58e70077c45cb812310e00870246f3837b80e8c0738080382d7de55d1cd881ecc7371e4da16b5fb24162a3974100117ac84be04bf025fc09800f3e237f0f0ea39640f6a096c0f685cba637837b0ec8608642e3e07b411d47b5a103608008aae45eb23ffc097a04be04bf025fc0980075103b703cf81e8e07a547a781e818e140f0e42990832915ac10074747a37b80dec0b5f1d9082e3e22742ab909000b97237f2295c14be0798422011b9d783085660348c6f1a37d0aae8557212008df20a6e35e50aae452b814b814be079a43cc2154473468aae466b237990dec8de706f70391c1d1e1007317b05c981ed044005cbb84885eba1bd80e040e1f071f839d82c2ec6d76086a23dc09ba0c2608b1a49ac48b42f5d0dec0e1f073b0585d821a8bfb426e9035830c830f80c3405c9235a2110035008ef703b001f880fe20fdf07d701bd94c608dee036d236dd0dbabe2d434a034bc0d3405a9034f01aa80d3319ba8d2a85a92357a3e9c1f7d1a2260651a8e0aba16054354235590d280698035c035b9314c11540c6441220c75040045eb31a2115be057002b881d740ef00fcf040783d7d0a0c46584ba53b1a8200af8b581f00dee038101c381c3e0e761e590efd9123c84e86086c26e8507919dc4c6086da46dba1a501a5e0d36034f01ae00d54467b2339c67aa33b0400a22781ec51def17c2889e3f7e08040405043b1101848fa19a90a74053c7d1f04f88aa5085e0507bddb9c2422178141f05722d5a914a0d3d46158c693ee08caf0a0f22890a0f82ef0d27434aa34b90d280696069781a901afc06c1035505b5a09345815db543bde0ae43bdd0b5b08e277166a021d7c077a07d383f3c2e5641cc82c305ad82ef0aae4285013240a8a3c6735fb05ac0c38c5ef8990a1784babc37b87816f5e27648f02e141e04b87cf9070062978e0682d68172611c430f9e35c124119acbc0b1f16a17342f5518008c5a917d4693a1a500d3c06e187c50bd663000225c7aae063a445fa18300d3c8d3e45f7a1a500d2c0bff213ea1ad40d9c06ec036905a952e2e275a814a2f5e8c18461513183f1a836d236dd0dba8694069781a680d3c06aa034cc601855b015780ac016604b8701bb91bbe8d2f034d034b81aae117d75c506b8435ca1a500d2c0d27069f045f5dd1412008ba40f6e428301a400b5845536142016282c0a089722f1117ad187efde68ba88694036d01bb04c6016a02252b0f2c87bd09c208008ab70298917510d280d27035a81b684c603d6a59b2ac69108483f8613ad069e224144a58276816b009c40b2722b281f29141e455360bb81a408b6a0a5f22dea13e08b82c552621b16058c389001524e216058b3b07c05de78ef4c2c0a446c1df5a5bf08b5431de0c3218710b7e1001524e21605052f916740f808c775de981b850dc48dc7434a01a580d3006b506bb01b380dd806d20364013aa22d4247d155c84f822c822558154e092e444b116441f4cc1461bc80c7784db3ce585af812418ad6049e438221c151c1c8de7037a81be00e000dff071f039780e68072d1dfb2f1ec164c0fa660a30efc81fdc88ff46530211c77e6c26b4663aeee10c5c05d803220112418ecb16342a637908c7221c050dea0e6605d3811b05b7cb2bd1c6e871c46f381bd41bcc07040380bb878200a1c011c0c8de7037c037980e20072a027430545c4fd09a03f94100517ae8b27226db14fd0ae40ae6075f81f940fd407ec058fa1ca10e528de706f701d18200e0b5f7c5b04014248314ad088a0446024e81da01dae0eae43aaaf0351bdc0716073f03a3c200f10fe1bce06f8039d01c42192514a516bef08e8a4c0f7e03e0444fa236914880f6a0f6e889f0aae45eba18d889b88dee038301c240e2c0718039c039f81d1e44ee221b113c10ad006920803a17e00c5a263046db21a580d3a049042ce02d7c89f68956024f313e413dec4e74252812a0123c8bcf4703216917f24247d84e224ba89ea44f605d38bcf82f33ca08248213d0094a04e96097891e824822d7de51c2f5d19ac862a062b0315c0c5844e04557215980ad00a0644f7a1140111c117a09208b5f16f809a4024f499f4200c3dd90f6287f003f703f180ec207f21e59237b80e0c072507478401c0b3844362236898c10800891f424822ab90db48db646dba1b750d280696069781a680da206ae06cf01a640b243ae26254a22d8082808960206a24b9084a0956024f22a3c0adc8a9602aa0257d0bb0ddd60800845e42120ff44206c100108bc88bf42120eee1082c082e2248a1a500d7006d10370813c57634863a44eb216741ade8592434d06d0835a81b3813ac04f1435ca1ae90d2c069a0371036980c74bb1a42ce85928b59911de237410010d3c06b8037085c8d08bc863a4229027d87770841609e32630436d236dd779e3bd3034a034bc0d8c06ee87f9446c5de8869e93182ef3c77d686da46db236dd0dba8694034b034bc0d3406c6036881b841aee06b606cf01a661fd4247d0cd4c44d21f9216480a9c0a9e049723399112c05d00b330b5f1de4be30822a818c808bc889621e01111048fc37b80e2c0e7e887f06a8035a835d8125c84ea7ea90aae45af8ebc9223485485e050aae428481428886abbc80d550bd6620881eb5187c4420434f234f90d428694034b01a68112e06b5036d01ae40dc809d6031d213c50c180bff17df0400444b81179117e84241ddc210584c6086da46dba1a501a5e06b8035b02758278c30f84c60bbd31df5a1b691b6c8db7436ea1a500d2c0d2f034d01b180da206e106bb81ad81b3c06ee034c90fe987bc43cb158d091f427510fc90a9c092e444b0117909f818ea0800891f456330f99114e04550229024b90b24040d44a3820b95854100108bc90204224bfbf844b818e9778e117a0c6418ea123e8aaf02a7024b9089443d3022f213e409f804f24ab8863a869f21a850d2c069a035c81b9009e484fa0c75091f433522a180a840ce64497218c4114e045e44ef0983d251218ea09208aae425c825d824f41241155c8fff0348030f84c60861c07ef21b691b6c8db7436ea1a500d2c0d2f034d01a781abc06b806bf01b180dc20d77035501ad80ddc06990b0290d480f7abbeb61b983d9d09d4050a21bd01239123cc38a21bea1538152e109247cfa24f808f4049e55e40c0dc38341001133e04260274210351c3c8827020a0379c08bcc1434453824f884944081307208a72125070047032379c0df00de6039d01c421afd0db42124854e056322a18252018ea08940542022f22b1909f213ca0cd48a7f056322a78152e0ce652f881910244e289e1ffe04e84274b0434133e360007cfa3e39152e0ac64819029fc2520415e155c84f802848f2c91bdc070621a2824790e008e0646f381be01bccfa1e09208aae47ff8119885da0f6742360127912ac0aa7084930cc9099204e9470f21c411bce06f8070333758200219a91ffe0f8e6179815001f3e8ac642a6833994bdc864404c7a105a136d0c045ebd0c7408d80490455721279154f0c4e1ffe070443832379c1bdc07001e0683f7985fe41521fcf040145eba3ffc85fc88f6023c83f9d08dc082660a1a1be51bce06fa070f039dc85fe0fde5e648c20c4c1213a60b82fd921ffe048e43802379c0e14413907ef2fd910b820fe7422d3caf84db011e879ca848e428625b5c380413b485081605033523ffc857286191318218700db48db7436e21b750d280d2f034c01a680d3c0d5e035c035f80d8c06b6037701af80d3209d61e59237b80e0c42c0056330b041f1cc2c64225042496f0c054c24590400422f222fd13be84247ec7050e7977049047ff829fc0a840f8e48492235d9c7c3ffc2f8a3faa215902b1914fe08de1f1d049045eba3ffc152c3eb7486203f7982728de70380038780e50048e584190a2c79920bfb4274a13a1795a8c1604db01bd10dec8591458fa3e7d0dea0dee02a6038bc0e0c0e2608492275c127c049e425801684503410051cee86fa037c811b808d8413f104d06a8435521a501a5e06e106db898c063bc2f5917fe279a0802859142c821085518c10051cacbbe3437d010800e2213a6112cde2a7f542b1a7ef100c2209ef2720a8010852f8d0401442b010b02d3418f00ffd05de1ffe425643f201f99187c0aae612f2349a10842ab90d2034595aefb03e8701085641d74421887ff909491df642381dfd0fff212225a54849887f8211c0ff787ff909212e74c23b848b0fff211f0455184703fea1ffe07bd43de423887ff83fdc1ff505de0ff007fa08aa07bc83fc01fe82d661ef2846c8c3e82bd4230429c83bb80f3807dd03f04177a0be1073c81f40c3e210989a7008008aae45eb2eba070908564210b908608434421b425f025f812fe0f3703483ab2a0d6c0f685eb217da0d45082055742ab917ac85f4210441a78557214e21084349e095ce1c472c43ae346f703a3c83b234660593c1e282850100517ae8cd658868c19c82a4ab17038021c050e048de7037a837b81cce074c06fb037e86c7ac1e31bbe2339c177c415642f43069908b005a205d3823d8104cb89a444f8d4bc08dc05b21bdd084682e916778200ae1c472c43ae346f703a3c83a841a64c1621c011c0e8de7037d01cea0e8417840bc0419420d1891e83a2b853842f106cd8396c162200f0aae453706a011bcc86f4437b287111bce06f506f701c001cdc0e16039a01c186ef885de02f43069911ec10ed42462168816cd056e83588f4e03d501e89187c05c178d7415f82ff41aa60afc180a0d3905fd695706026953060209208706039c4157866b21c010e02870246f381bd41bdc073003a3039986c7a85b1033ca1794191e2dbe09208bd74236011b8093c870443832383d1bce0dee037d039380e640e86039881d24772885b11bdba181457bc30fa07b430f87340c16082ef0c4e03c083d3c0fb80ffe209625ab50db48db7436ea1a501a5e069a034f01aa80d3210c47bb70694069781a680d3c06aa034cbddb866b303e90cf2b77e1d1f085e773d05c11df505c10fb1076603b4b84687d7400582482122408d815d00b7d15dc0bd10cd6433caac6d177cb962562ed19a08028591421104e98200a18640b2285904274213a5085a0422104d12712083bcd9839436418200a12411bcc07046c89049044db811e409d0849e5e3c3cc98200a12411bcc0704039d0f324795a8710437c038196e1c1c410df0381a0b9298de70d100160d5416057ea5363d46f701c09e63c1211144e88e602a010898370a1b910d28069a035401a8588f45bf02e9b001616be3b8a0200a2f5d0dec0729073b0f3240b20859142bc015e5dc2c45f5fad4def4274c387c1cec1afd5e64b7bd8ba6bddb833523ffc65fe3c7445c3a1b85194c06940663a1bb00c880ce642a6b7ab855722b59c5541bd971b6fdce155cc06b434702b580ad81007434881a480e8c8e8e4747a1d251bce06f506f701be80e000e1e039401c340dec0e760707816b206ecf9383b642f590cd4c0b7431e818f80ce00671078383d5c1fae05f10337033190dd086ea46eb21a501a5e0698069381aa01b7e0d3f06e301b34141e160519ca0fd690fe2885e08be83c9d7992091e5e56813a1209ef27e0800891f6051a118408c408c60463812541dbc077903c002018080c04911bb72283c7c9c1a800ed904ca04cb35fd85eb219a981128c4f033901ea00fd20c6f4370a37190d280d2f069381aa00dd40a0f0b028fdb41fbec08b03c92d878621a2d35680b053208bebe8e8507902050f3a07d41c4e03c5d097005327e4d4005442f0e2402df8127108be8ef3480ee8fc645afbd4fa03a03c797d26ef260802891e42472de5080d89afd5e648108166b4cb1c3e242ab97ea084801fb1016b08094403b476f01e740f500a0f2002a2178712016fc0ba6829b87d380400448fa2ab90d20404b4284814281e5e879648a884380112e16051fe80c77934bbe2d8200a2f5d0ae40ae603bc81f500fd20a0f1c48100151f8c885e05af8f72058f4eee5f77419a97f74c03543390283c7edaba86141e3fbb18188ffe82bd5001680303fb81f4d010017aa408be445301150803886940370831d94d3c86ed46efa1a580d3416fc034e8355e003410011a4e069c0354400682002347c0ac4166057fd0f5480dd886ed46efa1a500d2c069a034f01a741aae08be4453011507b6610362df83ffb42b1059810dd88ddf434a01a680d3c0d5775c538667d43085e1fde057a84d38059c1ff98e249c244ff910abc05620b3021bb11bbc8694034c01ae00dc20d6e1ff2a225c7f4298a616be5dde08008b5f0bbbafef5112e11510870031dd2c0a06e14371211790d280696021201b380da43bb842c9020b82cc411790dc48424045381a587770bf9b125d04004bbbafef577a6045508700ef0d2c0a04261fdf045e82133bb8820a3bb88b5a0aae8af53f7882c53c5685078d93dfd9c1a790d428694034d01b91f4442ab914dc3f7305572fe9d1f6e3e7a5beaa14299ba41b210d300dc718ef3f751fd22f2f87efcfddc7f2c06907f3b089718d2213c913ec18e624e23cbe7f33041602a12f8783332aab454661fb6157e0560055b8fe0d6c68040045572fa852df838924bbba14246348b36547bb2109013ec040d420b2df785572e1217b8c050902970297c1eecb7aa43e22f6d48184fa852df85d360800bf69123f058a1fb6bc568248237992f14932146f3812c9884c2f590cd48c4f03c028ea823081188118c08c77e0105090f5b069050cd04c5081b0bd64335218f40c7c0a0f1faaa15800b58bdde0dd086ea434a034bc1a4ef5660b58993a0c64054e13fd0d3f03553ae285eb219a97e208a571f9ba18f40ce20f071f9f0f278693a34b92dc286940697823980d4806aa1e5710898557214d40f92869006672f15177f01ba2141e05ac05eb219a97e548c4f03c001e490c72bef6025c01b852428fa3a7e468776078ba12e07cf286c65dfc3e859f8b0fc700d200aae429a81e2924e2f13609703f191ee4bea19f54245f52d1459820800891f4230811880ed8b6497c9d0400448faf9d90b523edf442f0fbf508c2046204630231c092a0ede03bc81e001e0e0806020301245bb74fbd87df28f17421d15ea9f7823c9d0874c0ca17ac866a462781e49141e3c7d22fb0a0f1f703e9382002247d0c6410e008a8811546348045e444b01124125cbbb842a70109933fc5bf08bec283c0800891f5f6b2118408c4049503c003c1db26419a97d6c3ea6433883c9d09703ec842b00f5a50d280d2705af81fc57abafb1260648c77494ca15d0be9c10017ad284884487a1a507cb886a8069faf8341a5e040d4366010a82c64f55c63bc2f590cd48c4f033901e490c7284b80370a1b910d28069a069381aa00d42eb8a2cc092007ad33e9b455f815807d428b5f7cf516fc1eb5a1a500d3c187175c50b5f0f433e927d27160543542355d0d28069a03708377d41c42d7def0412e016be3e7a7add17390f5d0dc64372234bc0d3406a60350be7c9df80c76839d01c41e56c1b191b1e86c8434a034bc0d300d27035301a80121ebe5c09113ad91f5d091f4335229d8badcf4fc7cb0891f4335214e814ec0776078ba283c09700690029902b190d8c8d8f436421a501a5e0698069381a980d40117d1b03a12210b580400445fa22f9105e55620800891f5f252118408c40780078381db16c920a0f025c3e4c82d6b8c582990f6002434f889157c0abf02b002adc0a640f2703c901e387bc084004557216b07c60850a02848f8a50f10878959b2a225c6348845204fb055cd082c4d827c5a8dee037b3deb839281ce02234be280bd33d447a95049045572335975d2912d434619ff85eb219a97c08863d031f03c9d141e04b81f0aa45f51a4e86940374066582d60f5a50d280d270354019950dd48d2f7ab1091f493c8457122f4858d425601b31125c8d2f50850bd643352f795189e07e903c92283c09703dea1efc8f7cc7efc16b40c728dc64be9a34bc24f25f72155c86900ae90d8f50f7c8dee02848f3107642ec8e22fa8d27434a01b840b5818e67b96078e050781a407bb4f77e78f83c7a793005ac0c3885a802c0aeb8a10bc3c98086203c790b58127103332aab46c7a8f1f46f7087100e520e761e64bc029eda2283c7b8e45f67b6a1ca60b585bf27af08dee0394839d87b7cb65f5e64815e82c8c10050dec0e1f0394839d86fd208265e648f1dc4e7c37b9ebc4283debac247d125c888f0842a117116ac22ba0800891f4348057487b003c6602442243d0834082f04670f6210d2806a8035a81b68125c89d60256011711a7c8d3f435021a850d2c0d2f034c01a680d720d87037501b200dc80cce4333297b5449248a2123e869e1eb4a117116ac04ac04572c0e449741a911a9ea5eb034a01a681bae0cce52f2a47c824821c180e70df3e0970f5be0800891f449f823382ab011720b583d69434a0349c0d5016a075c50400448fa1a780d4808bf445f21221121e893f0417821380958431e0d4886a6434a034bc0d500d3f75c506e1437221a500d3406a177450b56022a8454445f4100517ae8572057302c787e342ab90a14050903d6a16b0112eea3221c810e008a8bae282c8af3482c84100517ae84c1026102618130e0ede03ce81ea01eae05f90787a283c09703ca11e8f0f4a97a560aae4284bc6d83483d2583480f4907a4a3c661e7b87999e4c117d9e9001e657930117d78cd0aae42a3269885572217879dcbcf01e36a1a4078cc050903ccaf3dd158e0a8e02a3044b51bdc0e1f071f81cd40e8404e642c70f4141e8c9751140a8f368248233592caa049e45df817a51cdc8de7071701d180a00867942580990c5bfcf3d575e21c760a30966546430119877f4333a0c4a3cec79db3c990f43172109cd0aae4285014240f2c8f2f42d604544b91c11e8091c9600149f059142c82f37508440c16770b04015e6802739085a209a78e885aa093881b854dce8cce434a3cb48200af3205ebc2f5d7992059142c8227390af4061817f72e5717af05846c313caa1e55a892dc4dc2ab90dec8dee1d74a44b50aa868526c7a8dee037b377782782f1a8264415600a5c053104fda57dc26cc19480ca091f20dec0e1f073b3cad85e389678467848882742e284274c982066b412410e8c874946f381be81cdc0e0f02f4af0902f5414c8787c11b025541005091cad35042b84e182e48f1e85abb84683a93c6b8693a1a650d28069a037081ba00dba06664667289248fac1a406c2c15f54370a1b891b8c8694034b034bc1a4e0dce037301a980dd411a30333257a46674e69031cc2d5dcd0426d8155c85510a51167f0e0d042d0b2105de058385be82d50c77836d236dd0d280d2f035201aa893d43cbd0d20574a16aeeb56080084f2420c04f09c4c84f683352f13077560cce50af8191019cca60543772377d0d280d2f034d01a901a5c0d5771310b571c2339a085eb217d40bec076907838c20978983c9e5d14333a0dd08dd74da2a1a500d3404b506938353d3144247d0cd486e84374a1ba91bae8694034b034bc0d3406a8035e01b000de20d8f06a7846b878520ce642a681940158c8540049722398090cb7b80a45091f43220150419f485d058fb0ba7211f0490466b217340b9c07a403fc83fd80f788f6645e7a4471e06c2ab90a6c37d54803a1d190e928de7037d01c001c1eee1e08801d42155c8a6e671b0490466b21c180e70108d42e6817385e742ab914dcefc608028bd742c8ad8982c84439022a210e008bebbeb837424a210d280d2722fb0aae425e029b82474de6c200c17798d2cef25beac1bb134f437b80e700e8f08039af3848fa22f9210e045204972eed4210a263026c1040145eba1ca10e548e5646f381be00df40de6039d038180e22082642472215c5cae13a20d3c9151434a01b6931841aa97790438219ac879e03d201eb163c4ee6c5574460131842f59216889f605ff84f1848fa43802c0a045e4225024b90a9c36e846bb243506bbc4380b02c1001081a96f310ed0400448fa36dd0dba8d2f034d01aa80d32092e4842840d836d236dd0dba8694069781a680d4806aa034cb898845fa22f9089404482e7f04005dc80bd6856b015b0200e87464747a379c1bdc072876450cd64334a19a1191e590215be057002b88203c0be4edd60dec8dee07478401db1ec2ab90a6cde9e6c842fee092086f64990a37b80bc207061d792af6424f412416c3c86f64990a37b80bc005e175dd3b6a425c058150f1a86a8434a0365c088007e2461f0b17837b3b219d992ed892cc086ec434a01b44155cbb1a766d0aae428501424769e8f5f43dca2adc112e3b1a4369236990d2c069a069f01b880d74045e431d227d82794247d155c850a028483d7d0f7288971d8d21b450da48694034b01aa01aec06ec069f036380dc4045e431d2229c09f809f704fb060e4497414287afc30f86faae022187cd1660b383b2942e00eca80fc4bb15421d017243c6c162931b4ec8116be3aed1d908ebc11bdc07291bf49afd9d89840183f12ec7110bc0cbf76230cbf1d8cbb11844b859883f1210e8187c38080f1b07e2461f3ad5821e821fc41342ab90d200c3e1a2cade98162e8b861aefa3d7d1b2e86cc5466a1e350bbc050a034a034bc7010869c0354036fc1a7e1a80445f2eb700dec88ae4633237b812ac06826eeb166919ad0dee039c05735d74c1c19be641bd926428dee02f00dee4896c39b90e708de706f701c100e04e26e0800891f445f222fd089208962e77091f4843843d845fc3ffc1e6e0fa71cd007da820022f5975948adf07d3816351b2e8694037605980141e4a6608008bd647ff8e6a1097a04be04bf025fc09800ea603b703b7c1e6e079c079f03d1c0f4a8f4f07ab02f7c17cc3aad42820e9c4155c850a028481e5537523cba155c8a0f1cda8e8911a4c3a711d2e22afc2d54ba724296829780f348798426481514752689b61d3e242350e08870646f3837b81c3c0e76211d3a8b46f7038980e2c04ec027b222382d4022fe08028bd7437b0387c1cec2691483d0139909ba04de041322fed0838041d032491148557226d80aa2056e4723a1c951bce0dee039d0387c8474e9685574247d1a3c05620b3021bb10dda8ddf434a01a580d34069e037081b801aae08bf445f22258125c8639422a0421c63342ab974b00f0e425e3873825c05aa9749c0f2e448fa31dd2d4006e149c08421cb7ac2ab90b90396208468e8d11bdc0725074781d34747685e002aa018d40d1ab833131d81e8922e684760f350aae4f91a62e56f5c85de03d1211d88b9c39d81d0e107a0334adf0c0cd08648064781e890c9c168603cd211d8121eaa2f489d86a4855721a40742284b402b282b3c211a84bc0b52852300e0a8706478721bd41bdc05320dc2a38f80e34e7fa155cb9cf42b3015a0200e948c074723a3d0dea0dee071f01bd80e3439d40d7903c39097016a50dc2a13e073be850e1cfb07aa1428e079a44db39ee83352335c3c241e350a64a4a652d400596117f066a4f5427a6573ca066643270341814ac847122df091f4374a4a210d2c04a006c3854483cc2143031701ea850a381e69136c1f1e4527a193808e25d3e157e05320b5523c39350061ee09208aae5cd52e6b9157e0532052f814b82d548f0e43cc21e690a8a1a8046f321bd91bce0dee072381c180adc855102a903cb9093c893e347d0aae452b815a815ac26800348029b9cd4ce6a90a640f0e579c1ae78d790832878743ffc73400efe03ed3890890a06e18d4038de82af058b0b304247d155c866a42710e3690a72053a053b029dc0a780eb703bb03bbc0f3a07d403ec81f701f7e092603368337c141e397d428501eb9112e33654279215880d7086b9434a01a581a4e0d3e5a4b0bd65cb3a17b015ce393102002e37d0b1a856206cba1b310d280d2f0693836fc1a7e0dc6045fa22f90c728449158b040d9c9b210e80970395942b0393e838221c191c1e8de706f701be81d0c0e7603a4b85382002e5291b2e86cc4366a1a501a5e06980693834fc1a9c1144445fa243d0892556217ac858d42c62e16870a0857409338349d71dc10cf434a0183881b414c8158c86c646c7a1a501a5e0d2703663850855723c5d09780a6e1c96a43111a4e8694037090c09c8c01a4066ca0bd65c75816350b188574093881999199c8c1f05f7a1b690d2806a206af035f80dca046904c7925e82b00cd940f5cb90d4803a3a3d14be0dee03e121bd8350061e270e6049045572335914be052e03e123e590a8a04c91c3c26a011bcc86f646f3837b80e280e37072381c181c4c0e8f02b7215440aa40aa60276012790cf289ee446b965b85eb22bf8603ae14a17ac8d97436621b350d280d2f034c01b681b8c0dd605f7a482863b42b9c94d41724701090304b39100782002247d71208460023081188118c08c7074f03b781ddc0779077d81e040f080806020301244124e38c442400283db6842ab90ed884bc05370283c70b8885e034804a602d40058d42c622b9c0b380bd6463badf500dc290cf434a018380c22069c035a835d85456df86200e87464747a1d251bce0dee037d01c001c1ee26e0802b7bc17af09b7104d063619a9862d8d4001725bce417782df437b838b4243d09108400448fa233c08d048426052379a70ef0400450785bf021883885094c0e19d0b1a858c42ba010a0206c15882cc086ec46efa1a500d34069e06cb8355c117e858c444b0112488641725c044100509209a801c2db80b9c32a6a011bcc86f6437ca379c1bdc06fa074303a3c1ceee14e2df8431270ba98712c0b040142482173070b6385f4232091e8200ae15024845a8045f41725bb7417317f0c100117ac858d42c622b9c0ae8e1260b98e03a0b90df92080091a366a1040048d1816350b188ae702ba0499c206c15f9c23ccd5dafd42bec82ac1001123e8fff022081108110c0887024b01d380ea40eb603af03b180ec88ece03b501008080a0a0f705f0aae45df015500cac1a3609c437d81bf28e0990ac41660437621a500d3c117a702e38225bf12e01d480c2ab9700c858a1c0e229b8700e3a7e700e0e9f5bd28cd5c7020d7e2155c8509028501d590ea8b7d60b0c260f8200a12416052379a17f08cd5c091c982b093d33576bf116a0228907605bf1a2ab96fe837f5074fa21d914dc0d36469badf5d0d280d2f028481bb01b8c10d00ead04b8632f0aae456b015b0200e87464747a379c1bdc07280d7ea2d7c17aeb65f4312030582c8c2179bf1c41e9be5c5a80880c2e3c3b042f596fb428cd063b216311b8c8c1f2c7f0bd6430715da825a31979bea8e9f85432f5e99abb38885eb231dd2bb486e1457f114b82f4a17800bc237b9093d06684334a2f5d19ac8648064782fed0caa19e617ae8e760743819a10cd28caf20f7360509d109b7026e360182668bfb8d290cd6850f0a16824823359093c8e0f437d01d240cf28c8f05d305b685572ddd5154e7c8e0c60c0c20eea07cc08aa07cd9bca091e844ba8f58803a1d191d1e874946f3837b80df4070007078de4c48f4215934ac1c110e0c8de706f7038781d0cde465a0e12420920a69456b70e765fb106e1437221a500d34069c035081001117e845e421208ae82002247d0ab40a9f049721108110c117a097012121bdc06f635010cd6439c03a3c0cf28ba62cef07020394b6418248233590e0c07380747812792c3417a2141e0aae45ebadce40ed8b6491ba9215b0200eab0443a323a3d0e9085fe02990379c1bdc06f8070f039d817f69163426208b1c0ee8b6004311045cc77bcdbc417acab045481add18155c850907732317c09700c7648b52561855722adc0a600a5e0284814281dcc8771462f831d90dc4869606afb708855722f5917ae84e21b8ca1a380ad81007558221d191d1eb10d02f6017f81bce0dee077d21c001c3c06f6073b0aae8123c8bfb5478aaab424e8104f0333213a1531406221def0aae5b7881a4056088509028503b990ee296c3085a031d90dc4869606af8dc1d156e0a5f02642df7855721a40555cae215582278480a12050a077321dc518be06394371237190d2c0d2f06af81ba8199c8897174501320ab9c2f590bd805fe0271016b06d1c86901b4c0db99818c18c808aa27fe0b1436d2457382ab96daa053202970297c0ed8877543ba2a7410a140771463ba225c0b3858f66da684806da136b60ed936cf03b6210e9b2642ab90cd4848005738dad851e2a7b90ed10a6c953140509033323b99555a0d06086b043f5519a06e1458b21a50160c86b006bb011548e741241155c8c774370a1b890d280696036701b480b380592147aa2cb9112e0b9f03b8a142821d6335702f421784093c870443832379c1bdc0700070f01bd81cecc0d610bc0c7746e3234bc0d4c06cc1b2401db10880105c1def36511b1ea37b80dec0702070f839d81d0e365f077ba1a40155c8ae7094ca31dd0dc286e246e321a500d2c0d2f036701b480d980b165b308d9890a14043a03b8a1db1112e091e424722cd951ea8b9f02c9217a915f40e6e477d2379c0e08ad2a5fb0a6ca557405320ed9040145eba1bd81c3e0729073b02fed2f40862202c822c3c0c300826421109cf842f0d931350086f646f7363d83b62d9216c8c85606c450485455f890e89e906a685ab8ef7824f211e441342c3c4134d878123c848e423633808248233590e0c07380747844690bd28ba605d3b6199b0f012412e9217371b0da2479091c8dee038301ce0223485e944a7012c824f41618161c0bfb42bd082682b1059810dd892604c590401421e021f8413439d81d0ed8422236127a17f6857a54cf066a433901d980f0015f54b4391ae85ebad8205660866942c821645185c060917f716d017af04b808be890f8200a2f5d09bc04dd15e58bfb85eba265c0998301b17f7069a034c917d99c4016b00d2035dc1af923cdc1f5cb5dd0fb1040045eb2d789097c097e04bf813000ea2076e07a701ea80f4087a242e086bc9157c6b9e68b6b5df0507b5b883f1217047e3c1705a2dc1241155c8cd658338c434562e3466438021c050e048e0646f381bd41bdc06f8038201c280e180e6703a6037e80e400725039c044b50e20049e447b02efc2fec05e842b72259d0ba40ba61a9a06798200a1241699e3555024f21c110e0a870647072383d1bce06f506f701be00df406fc038001c501c8e0e6e039e81d281c5e0e46037b039d81c4e0749048f2123968cc08de0237011c4695234ab081d82099108e106b020022ab96ab20ef703b001fb50f8887cd46530d5a9152c0ac71abd01ec514fe0c774b7e01b89081a8897034b013157c3c2ab917ae8cd65ab6a13e00aa80679433d02e984f700bfb460b81389809413b00aacb35965910aae42b7229f84efc0f76487002a5c2c0a2e8505632331d0d908644032281a6025200dc718ed05c103b103be80b38c2ca155c8cd644ab09a511bdc0dfb070b81c840e700e8f03a6844b55b9a3367453f02b1c6a46b067158b823d8177e346644b3a17a10e008e0645d30379c0df0067943860399c0e20353142a28cdb9a32c152911bcd4ae17ae86590346a18585bfc2d1c08b005a2044f81a350b7c865902d928a485572d2a46956350c4f91a15140a9006821712a2e7c6a2e35150f8905c103e2a31dd0cd486e1437121a500d2c06ec03788c6346734247d69f085c103d921d881df40c774b5005bf00dc286e2434a01a580d5006b5035c824b9089a04f2485889d682002247d17ac8ef703b001ec50fda8c774370a1b890d280696035401ad40dd806b9036481b48125c844d02792279913acb4db59f5a2e7c166c8837030105768335215290f88867a05d30131819cc85e8494802a78193e05d85bc90490455b8297c0a5c06621a53812794d288dee06fd8385c0e4207380747844b5697285d219f5817a10f888bbf02e087c585572cd9d158e34ae4f91a15140f8887c142e0811e866dc1f16690234a91a4f21fc50b821fda1fbe85c10fe9070443832379c1bdc0700048f2237808dc103b0f830aae4335233594d28b36746f702b1c1bf60e17039081ce01d1e112d5a408d2350b8234890f890aae4335233590f8ab3eb454702e7c0cf28c77434101b85298a1b8a19acab17047b02efc68cc85e844b3a1c010e028ba606f381bd40cf2854a438c837d80e3808de13aaa227c168e346a465b21f38286849b1132e05b40a33106f08030bd7539409d55168e045810f9a196417f684e108b284e599d68cf89a2a4100117ac8adf02b80cef83f14100117acb4025a24a2b7c0ae00b164366234bc1b8c0a0f18ef091f43352d0750a74053c07db8283c66e8840142482d0b8093c870443832379c1bdc0700037b02479091c846e0413240ec08f80f9643ec249c4bd6c2ab94d28b36746f702b1c1c2e074d0896a7c8d24e205e203332cd900c9c32b34346a2d1c876c1241155cb406446f024790e00870246f3837b80e08049e59f5a2e7c66ce854502002247d141e2b6d59b681188118e040653650a0f680707d04bd687f499632b6d87d703f7c0fc40ef703b00cfec5d181f1209208aae446f024790e00870246f3837b80e08112d424f2255866ce854503d8a14199f442ab95c4a8a8e5c190aae59b3a2a380b382e3e43272ad7824822ab919ac8abe055f8297c0a5c33b919e183f7c0fc40ef71727a1f110f9a8dee03830385c0e4a0e8f024f211e80aa4056e42a282a380f62867942f10259d08a0c69208008bd659dea2b7c0ae01298162d2b6d43c00cb19671cac1209208aae43e123e5920608dee038301c94093c855202b7215159ba42f590cd485f5031e818f80ce0067103b483c1c0be2066e03f8a33190dd086ea46eb21a501a5e0698069381aa01b7e0d3f06e301b34141e10b10bed231d95612319a12ac127a53a01dd617ae8e1f073b06bf56106982616be112d46f701bd80e040729048f2123908028490423709a50104c849e421601c11163c8de702daa62396f08490848fa19a90a74053c03d721a419b2c32d96dec2f590cd4862803da21a40112ebd725bec8ba65c1908975ebd0aae433325eb4199c864e032883e594ca8047a03d7215156decbc092f3a113a0920892f049f01a419a7c2f5d180e060809d317c4081b0490455723359655c8a7e05638129809520546054781524129e2e70048f21c010e02870247032381d1bce06f506f701be00df40de6071701cc00e74074606fb039981cfe0738039501d140cf28682197ca1628141e05ac19910cc691ffe33190fb50cd647ff83fe932de05e842d881a28568ccbf266308b5f5c23040145eba3ffc1fee0efe03d281f981f1cb3001982aad190caa0bfb4623019a50c12060a058fa2119533c297c5d168fff197ea16e85c3c4f486d741b59507836ba0b620b6e45b7a15e0326c3ffc65b8996f07fb83fe80ec80efe03d281f680fcc0f6747ef2141816ae040145eba3ffc178c115403dea18d443e68a06432c8116417f68826426682bd842343ffc65900ff707fd01d901dfc07a503ed01f981fce8f6747c723f790a0c0b5702e08297c4cf0a8f14872294d82f005e8852fae8882002247d08c4078002002247d118e0406077ba1dd114bea6ca08008bd6425f025f812fe04c003b703d38c5341e880fda87d803fb03be95b6cc0d960d231e7194aaca6c08d80ba7048f25dfd0e00870146f381bd40e6007080727839981cfe05b14d570b5f05572b8600adc98e445afae208200a247d09208aae45eba33591ffe0ff707fd01d901dfc07a503ed01f981fce85c107ef211b0123c87004380a1c091bce06f506f7037980e24071903910395c0e5c0730039b01ce80e8c0df6038a839980e7c0e7f074b01c940b62056e454b0c7a4164c05ac192502099104e0579050782db90b7084a805d783218108c8679430501550154c064d43dea3e7d0a1c10e009b0214b8194c092e426a0ac75227a331e108e0a0f048fa2ab917ae866a466b23ffc64588aa6047b815440cf287bd433d02ebc616210e005b7a2fed125c8c970270014304f722c6e4673219380c6205da62c7091f424822ab90cd48cd647ff83e7d0a5c0ca618faa1a0819ce055403dea13b021c013604497223bc64008b9f02540bc081ece844c063babd710dc286e2434a01a580d7806c0036701bb00d720a4742912164919cc901d426a828590c6497f216dc8b6f42bc032180c9a8cc7428701ba10d2806bc0360253585eba33590cf285e402ab22ebc61620bfb42c2018d008b230590b4b0aee05d70b6e8200a2ab91ffe05ba18338c4346302847c047d0c6a80adcb1d607fd01f68605c8a0f02d631c898e6a2358123c870246f701ce063460cd658b2b1a2866b2c1f861ba867942eb30e1866b23ffc11ac091e438021c051c0c8de7037a81be00e440740038401c40636205564341034586344858a05c3a1b595fa236ba155c8cd642aa019e56318b11805d784aa8392ac1f11bdc08d60381091e858385bd844bb19785af98e385572335963188ce702aa0c1f911ac091e4381237b85c1cc65a2d40117a1ffe0ff707fd01d901dfc07a503ed01f9862883f7a0c8833ea61ba88d6048f21c051c0c86f5037c01c201ccc0e9603883142855723359091c87004380a1c091c0c8de7037a837b80df00de606fb81c881cce07400384039981d2c0725039c01c400e54056e58b12c59119ac8ce75c1d0d16180f06799739866a8200a2f5d19ac8fff07fb83fe80ec80efe03d281f680fcc313907ef211b062908d16033ca2ebc0954b0b105fda32dc185c0556588c0c3d041342ab91ffe314242aa01ef50a0a455a08028bd7466b219e561ba8baf02552c2c4107c57ae0b14311d189a8c1f986ec33591ffe0827046b02c1c16fe868c02bc819e5170e8b1e45d781b591b5c85a9025521a501a5e088e0354034fc141e173f0b02845e866b234580cf2b108446b31138200a20f822c604e54527065d85eba2ebc6162057905fda161986f41d19565a8de7023e01c002474100517aeb0ee024721c010e028de7037a837981bee072207330209908d80baf185882fed196e0c2f180e0556855722f5d0aa20459032ea30bc2174100508f808fa0413237990de88de7037a838781c8c074102ab2c20c32ec100508f805bc60590c26163f0401466b2c1a8091c87004380a1c091bce06f506f7037981bee0722073381d181ccc07380413219e5108e067a18618c0781ffe0ffa03f330c187ff8c0787fbc3ffc617cb01e0f4b0fff185dac0783ed43ffc615e301e03b203bf81fbc859c050782d5c2ec0c11222fe064a0b730fff02c502c3816fe846c05d782e1d0dac8dae46d7a1a501a5e069a0376037181bae066a47ff83399613030904297017787cfc2ab91ffe055102ef01ef50a0a0fff103507bd85eba3ffc0aac85de07cfa194008b20cc7421723218137e05b942bc0bfb826e104885eb219a90c7a063e198f0cd6468b30798200a391d208e1c9608028aae466b2c1a8091c870043812379c1bdc0de6073381c94104c856e4346129598178401981a0c11982f41ce91cec8e7746f3837b80df40700038301be55af4c1346046b05758280c0cd816c16b8164c16a217aeb052180b23238601a333e5fe62b5731c90745437d0381cc7242ab95b98056e4236024790e00aa6d5fcf049044a72fe28b7e043100800840d4b50011242e02845d425b05815115c86a9434b069d86f7103b97feafcc966c848e846b2fe28647b02385af87f185af8ef782ecade4823e0ac5c4134445c5ebc20990bd090ec1bcd0de6437ca379c0df40e1e07432ffe866b219e508d807465516091e82eb16778b62869982c498d68200a37bc0e20082644df04e885fda1ce91bce070031c9066a53dc83399194e13d25ff92ff3086d01a052cfc074a474b23a5d1bce06f506f701c100e800701169a8bfd448f439dd7ec411b17f141ac80d849eea0cd48d2e5469a34bc0c60a3c2091cab4a197d0401474321d151bce06fa06f301d001c0e08264247211f011ee32fa1c0eafd2437d0745837c01ca82c8424790e008e064703a379c0df006fa039d01c400e8a0bd7483d0a8780cd084e846178bfb97e68cd6834a034bc0dd80dc621730d16218504004200a2ab917ae8fff0236024790e0087014381238191bce06f506f701be01bcc0712038c81ce80e8c0dfa038401c540e380e66039f03a580e4a071002b722a585e5a8abe055b814b814be2f8407fb83fe80ec80efe03d281f680fcc0f9f47c72154409d807bd4dd083d9d0b582f86426201330132e0bfb441321378108e04e849b02188818ee8fde43712a3f10d2c0414035c89e68272a1494517cb8810b520bd64335214b814be0ba70255222385ed02f76431e818f824e2331a155c8bd6579c0bd6917ce078003e823e3d56da055105af0bd2809d81ba1113d091f4557219a90a780f9643e12154409d81ba103d7231dd2ae213ca18eeaeac0b33040045eb2bd5515be057151eb04aa45af0bd0456da2f4a173f22ab9113c8b5f15ed21544dd54100517ae840e041f0bd102bae1f122c52850d429284e585ebaac110ee8877542ff0980917f6862214e80ef7820022f59097c097e04bf813000ea2076e079b83d3831dc629a08008bd647ff8bc7d097c097e04bf813000ea2076e079b81e951e9c07aa35e50fff177e03fdc1ff40efe03ed01f98141e05ac066b2ba485e180679433d0b88524e80baf02552223975c42ab91ffe068205530155051e28f9f43dea194809aa5d9a17ae8cd6431b027bd09ec8cff2f012e2042d48283c08008bd6577a22b7c0ae2babe4c9c2ed1448fa19a90a74053c07db8bb800954ab6c493883339190c2ea00340a1f090a3484c4027a86e343d742ab919ac85d602ea819e5154c0554093883e5909d80cce4333219485d6c26540f5d2ea305eb233595d7c85d6033ca1a081a2c28f142f60ac105bbc2b6d033324d850dd4a83e034a034bd74ac12a956d8888e033d0b88524e80fff0af90c77824822f5d0c6c05d602540baad2f0013da174e04aa444728f5894b06e2824822ab919ac85d60254019e513de855409d9078015b682d7c7efc2f5917ae8c860322816e518ee917f0370a2fed0d280c1722ab2e68437603718860c3ffc1fee0ffa077f01f680fcc0a0f0938ae88832201915710c33390ccc86455bbd06e8437521a501a5e06a806c78581456342af80a5c0a5f03e101dd00f82ab6d081da1f111bdc2bd956d90c7656f204c38370c1241155c84a605478247913ae870046f38712866b2b95916be2e5146f701ce01d1e2e59033ca19e85c42852e052f8af69536e1f120bc00ba70bd106242ba304905725812790e0c8dee05af8ab5d0a5c0a5f15ed240c03e242ab912ac0b5f171f219e85c42852e052f8af690f88adfc42a902a3888fc2ab95bec8ac716fa8247d19ac8e8f03a68b8950cf28b9f02f281a350c5c0c764370a1b890d280696035401b380da4092e42c9022582ccc33590e700e8f088d85e894632aae866b21c010e04908246f3837b80d18074634a304904392a1c991bdc06fa038101ce5343c1241094c04a92eff0ba756d92c762053049045572b8091bdc07020247212c40964056e4bd585e8824822ab90e4a073802b7225982f441bd80e04048e4c14811e83e0c225cab9cb7d11bdc9a52155c8cd6439283a3cf67c12410bc20b5f02f4a39b90e708de706f701cb80e040b4f4258048e863b2343d2cbc1b861bcc07040c14849e85eba33591ffe064e134e0ace05a7485fa05fb818a80c580cef076701ff156a02dbf15eb87d182e926c38200a12411c8e872546f3837b81bcc0704038102479091c846e15ae082682e4832fd6dc412390e008de7038c81c7899dc2ab917acad7e15b681fc15b388ac71481a1241155c865103faa23e8091c870043812379c1bdc0704038c81c780e700529428621518093c8bbf05af85e9824822ab917acaca24306818400ca20c7643faa1b8511f40694024721aa01aec070043812379c1bdc07040392815b9152c055202a8812791efc893e04ffa229c84a410010802891f455722f590cd4856602b40b2890c1a061003288327818ec87f5467321b850dc48dc6447d01a500d2c0d2f024721aa01aec0d5f035c81bc40dd407004380a379c0dea0de6038c81c780e2a071c052b214a50a18850e0d6381ed5150c2d4142ac019800a6209b6026e83df9104c89ff4413810350990045604f32441849741005199c8c86046f0146909ba0997104d0aae5661a15980ad02cd15a67091e5681048e8248233595a4885ce05cf0b26857ae0f9e5651219441fcc88fa02472a8b45bf4431045fc100517ae8fff168ba1308130e07a64803a3a3957ae06f5079b238f82944b3545a02900743a323a3d0e928de706f701be80e0006f6070782479091cab4a16812d058c148235c24f4af5c594486510f9d2cda09210bd647ff8af5c1f3ea9034200a2f5d0cd48cd647ff8305c0ca20c9e07f3a339911f4067a024721c010e028de7037a837980e32071e073381ce80e8c071c0294a295917f68679428621a2016fe842d032602378b3acad2c81dc10054d22907a4d37269909d12ca24328817241ffeb28e17ae8cd647ff819081ff6abd707d3217245944865107f7223e8091c96000a530bd645eba33591ffe2ca94320819d81ff6acac1481aaf5c0ca20fa647f7223e8091c870046f38399c0bbc2dfa155c84c902a2851885cb8173056da1fca5930ac9a165083ffc5944865102e28fe794818bd685eb22e5c171c05cc15b681fb50ca2a40e1ffe05c91fdf0490466b23ffc590885cd02e701e901fde85e8439c237b80e04048e55eb83e7911f4103007f321f1914beaab608028bd7563621308130e2c7b15eb8f368497215308194b1b911f42c751e8d06795315874696378aae85572aab514be07994b4d240a50a8c59c2091c96000a550bd645eba19a91ffe0cbf15ee01d9056a02bd707cfab0cc091c87004381238191bce0dee037c037980e08071e039d01d180e4a0710161aab111182e060d064f02fed18ec8ce64370a1b890d280696035e035fc142eae2a09208aae45eba3ffc555cac17052f812791f1c85520294a29590adc8516026f1afa87ff8b0907ef412411ffe047a047d03f9d0ca22aad452f83e3920608dee038301c941d1e2c17093d0490424721c010e048de706f701c100e3c074603928b008093cac06055722f590cd48cd647ff82fbd555c86da452f81a501f1c86e102a3031d90adc8d0605532b4785eb21834183e28cd56b50400455722f5912ac0552052b215b9133e0a7e063ba1b850dc48dc6434a01a581a5e0d47035401ab41b4e06d9036d036f80de206cc05f7a1834183e065114a6aad94162c858c423c02afc0ab0040d421228b385eb2af59481ca5443e6c175816be446a0a5cac6217ac8c170306831d90dc286e2434a01a580d780d7f03292bca82668826850b8adb55e3410055768124217ae866a43288327819cc867a15c02ae5157782b92091d040142482aea8576207ce447b811e8104c8420046b044e4d7ec10055694847c0383220991bdc042035fb0490466b237990dec8de706f70391c1cdc07060747819e5573407ce45df023d82dc817a209208aae423d02a98093c84a60add0bd7448f21c011c0c8de7037c037980e74071005fda10050c4804e9427421310099a04cc0c510209909ba1f06155c8cd643e6a1fb511f4048e438021c091bce0dee073381d180e70067945df02a980bd28b7f42d0a1f382c529518557233590e4a07380747815b9223a17a208008bd643068307c519a0b164417058c848f2ad28247411e408d8127a1ffe0764147b0fde85eba1c011c0e8de7037d01ce80e8aa9c217ac86995469a1a680c1a5b1208f4ac7a08028490423e2b2088728ce68703aad050df4062003a2866885eba1c011c0e8de7037d01ce80e8a0bfb4623066885eb21bb10ddc8694069781b841b6e17db18ed0e871539a188033441005092087464747a1d251bce0dee037d01c000dec0e0f048f21239104c88f6046b049e847701530b6dc12410e0815d021e70652555d2b14092108a602290c6686f321bd91bce0dee038001c18123c848e4236023d824f41124597c1001086c058c42c6a1679477c1001123e8aae47ff81188118c08c7076f03bec1dfc878103c202018124e2a30077ba2e3c55ac8a571576214d00eeaaaae43292ad7855722f5955aeaaae43068184018ec86e146e321a501a5e06c0035301ba85434052003baa29980ee8a8c643220cce89388666833523ffc5556900743a323a3d0e928de706f701be80e000e0f15592123955742aae54632aad819ae1361433321a50507c06d5036c8177416be0b765465052e052f81dd520601dd20ca4065103baa23e877d41db10a642aae52f5aa9b950b866a83288327d478c2f5954d80c764370a37190d280d2f036001b540db406ec035301ba817deaa77154d2a74825c262c85af8aa115468840145eb219a916ee8b7642be018440bb00d0e02f4a42080a480738448f21dd51bdc0729081da108458f419a919cc8cc64322019990ee8852e046f01dd52efe903045d3837b8896ca9d116be065154692a650ed90bd7473b03a1c17f6866843020ccf86f3873a85eb218b8547e2a664306a90382c2882695310c77825c014c9316412e022f42ab917ac866a466b21b851b8c8694069781b000daa06da037601a9817de90b4150d031780c1c0c1e07732149019cc8b7703baa2d7c0cf40efa42a8817780bd28e6e46f381d1843e68cb60cf30bd6463ba1b850d2806d5036d02fbd0c1c060d05bb82d7c1df485de544b2a241df5042c104d058a5431052442ac0a468733a379c38042afc0ab008bf445f2225c20ae22ba4498049042ef057e108f808f60c71849e85eba9a4520f4060a0cd3055802ad262c865faa159478a335d4a742ab917ac8c774370a1b891b8c8694034b034bc0db40d5f035c81ba817de8c1714ffa295c0ccc8cce5463219480c889566155c8bd754f2a15a0200e8e8f46f7039d817f6a9f303b6214c88b9ca7a00ccc8cce5463219480ca2064403baa3be90ee88b8e20610a5f03ba2133080e4a5e5156e05320297014c414be076c43baa13200ee88aae42e48a6dd20608aa606f701c940adc854503b8a225c4f342f590bd805fe063ba1b850dc48694034b01b7815ce0bd742e482378536e891e434101c011c0ca47c06f381be0180c873a038801310af5c33590b9208de08182a66448f419a952f228f143410335c529c927414c501999199c8c9f0328019141df48775494ca1dd10b880cd6421d01db111f408de0818212391bdc07004380a1c180e120725039c03a3c1bce06f5033ca1cc01c9e0e66073fa8bb833521ba10dd48dd6541f01a501a5e0698036501b541b8c06cd063b22c590d0a0d0605bb0b0685eb217b0518c867a055722f5919ac8c7746e3234bc0dd40666466721938183e06520328819102bb48775477d21dd10b88043a03b6223e82060848e46f701c011d1e074d06f3819e51cce0bbe055302dfd2bf085a10d1b2945475b01f7547f4a3145eb42f5918ee8dc6469781ba80ccc8c1f086215da82002247d155c8bd6548021108110c0887022201d480ebc0766076701da8080a0690148da17b018ee86e14371237190d280696069781ae40da406ea149021560156e052e052f84a3009e40759548e8eaf83352a3192206333a0eaca8880ea90bd64b50031dd0dc28dc6434a034bc0d940da7036d01b300dd40bef548622afc22f419a924e828f1433322c591a0c0c9f06838168058342fbd2c301b6a0b923a7e51dc87e903480a3602d400c77494ca1b850d2806a851bf10c40b190c77437121a580da416624f72a30a0ddc339a0832117617ac866a5448a313c0c7286e146e321b910d280d2f034d0349c0d5006cc0350a8de946d84008200243100b1a96050be9a106445fc4311086c0d2e4be9834bcb7bc349d1a5c8694069781b840ddca31e1b2e86cc434a034bc0dd80dc60b300c7688ffa64f85f7a988037201b6a0cd48ce649b0a1a5048f80cce48a39073824822ab9174c0a8e0bbfa15b90aa426ad093d091f45eb219a91ffe0bef430921980193c06510673233e90ba00594049722cfc85d41005155c8bd7448f21c010e02870246f381bd41bdc0de6039d037d80e400725041322fed0adc9165108d1156141b81a4050cc8abf1444aa1f5086ca1060a64a21e0aa2a1d2155c878943ca03c981e1e078854202297c0aa228740f1528414224022fd0d3c8d3f434a034bc0db406cc50e30aae42a281324db2c100117ac858d42c62416c08320bef445fa18380d42929d18ed2841421b04d850d2806a80b0282f590cd486da1428016350d9886cd469781a601b8c0dd6063b21999199c8d060306a47c820022f5924e8041905f7a22fd1a7e86a1469781a680d9806e402c62183863b434fc842c5f4c63bc14c80a5c3c5a0dd086ea434a034bc0dd80dc6134f0c76824822ab917ae85c913610a06117f407c043480a09c093c8aa71394211e811ec28191f4d0401438221c191bce0dee038001bd8091c891e4237040ec104c8fa6423e09ca47f749fac502687a94d3105285321865c9407a9a511bdc07382c050401424822ab919ac849e4bc501c110e0a87064707a379c0dea0dee037d01c001cdc0e2f03a481239123c85ea42f4a11b8174c082653b92215c10ac27ef033ca15501a2e62c617ae8cd6462b018b02814100509208aae45eba33594e4a88de023709e714e0a049e438221c150e0c8e0f46f381bd41bdc06fa0380038781cdc0e2f072f01bd80e92048e53b9215500aa2169a0413211f010ae0856021609f040bd08ba6033ca315818ae16a217ae8cd645a3014090c580679433d27b6826c0a478b0c06ec8325045fc97a419a90d2027ac4bde85eb40f828a5f12ff298d54c444a360cd487ce43e2a14b844b01e8a0673258140ca025fe437525f691a5e04360224834fc45fc100509208aae45eba9dac093c87044382a1c191c1c8e0f46f381bd41bdc06f8037d01c001c8e0e2f037b0389c0e92048e42b729dc94efc84c204c301405168e140208028aae45eba3359104c98b1442b8215818ac050044eba1520d7c410051e5e0690081d820991ede847c4ead2750079781a404d288dee070b89d64091c870046f381c640e3c0740028609d550bc40bbf0be12757823d023d81edea7291eef040142472259d0e0084582179272f134a237b80e30072c072f81ce01d1e074d13648100509208bd7466b217840bd085d205d309ca1164c0679423d011e4096008f6031a820990b50868d437a230b80cbc86f50e8306901394211e811ec0f3647a325ef4bd6c12390e048dee35850401424822f5d123c87004380a1c091bce06f506f7037980e08070a07170395c0e5c0730073381ce80e80074603a6039980e4a0738024f29c144e0084c204c303cbd08b4140209208aae44b305fd9154e3dfa08028aae466b215b94d86868002e9017944d920679459309b4c0d2026e6447b043b50b44045805bfa20990c9c0cb6041383dbd2fb4052e0ccd040145eba16c41eee97bd0bd683dbd08f4161e45a3811600d1a8826432701968198c8bfb464302bd82dc42f5d08b41ac2431a843cc0b508a07423d01a350c30197a17ae8cd6462b018b01efc845a140d05e10bd10ba70236024790e00870143812379c0dea0dee039801c201c9e0e66073f81ce00bd4a6ad45eba335918fe064116df26ab4b3b85b18200a2f5d16de8b6e430489a880954883f059b8af785572335919fc05460c9b066a4318108385370aae82742132810ae209a225a8dee070f969a82160b4e8200a1bd80e0460b220f413a609208aae454789a1813de8715437a81c041cde1049123d04904252812a0123c85ea488e070285378aae831ca4a24bafc1bd81c3e04e84274a26dcd1ac100117ac8690063ba1b850dc48dc6434a01a581a5e0d27035a81b681abe06b9036601ba84c908cce4333218044cc08adf02b80b16820022f5917de8c1f0328857691df407620bb40105823fe864409910bd64dc6a31dd0c02114b0dc3262018ed0bd64335218f40c7c06654348127182002247d13cc84f0422109d68557233590aa806890345014050bd290ec1c5d0aae466b21544195c7c7e171e3c7a171e1f8a17aca6300667219990c8a451a4c5c2f5a171e1fb60c38061a17df25610ed90de7070f169a84eb04f2820024a21121e9b454234165d873705ea864f819403e742f590cd4a615067321bb10ddc8694069781ba01b6e17db0ccd0bd64335231781a0c0bef52fe86668335235d80dd80ce6431882a784ff426585fdc17a90bd28ba6225d066a436d01bb1126c100509d284e8441f100c852f8666889e86da820022f591a4e06b506bb01b6817de898e02630103509d457de123e866a453b8a1783220515848fa255c908c2f591a9e91b1434d018341bae199a23c419aa08008bd651702963d0eba077807e78203c0be404b805572975c14ce1f32155ca59d12e2833390dd086ea434a034bc0d600d8f0271013610a6a0a9707c3a2b190a800a7f2f3904e20557219a90a6a0f87432209691152e25ac033321ba10dd48694069781b000db206ec03790363c1b8c0ce64563218c420e4a3db1a1f066a4328028fc19cc86ec434a01a900d8c8f060cd484d851c981ac50ccc8696032811c08557219a90a0a0a0e026c28e4c0d6285350667219990d2c0f87432801bb4921c2f594a600cce437421ba50dd48dd7434a01a581a5e069a069381aa00d6006bc0376035fc1b1e0dc606a7895cd0ecc078002f8057d5235c0505050723938557295504aba2561050b895b0449c95aa0a0a0a0e4631040052b108d81463098b5423405685084c1036499e938e0800891f42308118824342ab90aba2557520101dd514cc1dd2142e11ae451324c685eb294d04a9e8c1e050795d492a5a1414141c0561472704e212a2046b8472684d409f7a10d0ad0c1001123e866a44430221c080a2339426c24718152e15d24673240c90a8209070a2b0a160a450400448fa1184118c8b260800891f4557219a9477e246d527aa118408c408c603c0094080ee88a6603baa1340134c25080243215684a168694037081ba00ccc865012870339944929361431c236d90d2c06e041ad06ed434b01b8106c41b0048f886500a4506a446a7a1a500d34247c46eb9fe883352191045e8051242ae812190d488d4f434a01a680db406ec06eba24d82002930049dc95f5523c23719084c57b60800a4c312630933c49c691ae435525ca91a5e042604371666820029379084c04290b5b09c78200293550d280d66081a221b82ed2040d4b8204da82002349c0d60040d426d221b8ae2c100117ac8610090e8269c0ccc840d46eb221b8b7b42ab90eb28a661d5f06441169810e481a41348134c2478125ca19100c8a22f4480104b802002247d17ac866a524a21108110e04020249092880ccc8a3f03280147848f88694035201b18090c8ac6494a033dcbe4419a90dd086e9437521a500d2c0d2f123e21ae41b0e0d8f066b8153424502b1a0800a48b033321ba11bac8694034c0349c0d6891be0800866a451f819400a3c247c434a01a900d8c090f4563221b819ee040d4b450ce685eb219a90db406ec4363040043b3057d50dc28dc6434a034bc1a4e0d670206a21b881a42ab94862233911b028b1848cc85351f1f0bd6522ea46b90d5086940374019990c2006504373040045eb2911d0c200a3f032809145236604d40ae2a4fbd082a121a0800866a51b5a321c19cc91ea4376a10980d2c06b109b10bd6433321ba10dd286ea434a01a581a5e06ec03730363c1b8c2437454b88e4d183c18e20cd48ac6467b83399469291cc0c8d0bd643220191447aa22f4120009078484e8c1e08ff95d4820022f5917de8db6434b01ac4135e84d942131520820022f590ab4055d12010902d0d2806e803332184017de8db646dba1a581a5e06b1035501365080a46ba0800891f435401ac0235c8886044381014251826ba0800a3e2123f0400448fa2f590cd4a2580673215340ca00666437421ba90d280d2f036001b500daa06d9036d01bc81b1e0dc605f7a30780c220d0f463b28f6c158c84b511f021184118c144a1ffe05b002d502edd08ec2dde1ffe0a1f02912239808ec05aa176f0aae43b301e002bea8a670370a37191b8e87d0434a034bc0d3006a8035301ba80d9011ae033321478147e0ac64288848682002247d155c8bd6433523ffc0a0a0a0e02b0815640ab822ec11c5a313c0ecc05f0066f0299c0a6a07d047c7a8e4c0ccc97ad051f88725119e04680b83a1098109e090f435221a990d280d2f035401ab40db20dc60497231bd12be85aa176d040043742375d0d28069a03580353c462013620800891f45eb219a946be86440643833d84672236051b5819990dd086e946eba1a500d2c069a069381aa00d7806c0036d01ab01a9e0a1605f7a148909ac08e60206a89284974100117ac8610051f82fbd0db48db6434a01a580d4806b14697235c155d0aae519c08d6814ce05350f83040045eb219a946920ce6437621bb50d280696035201ba00d6206664308028fc09b08426121f0bd64328019990dd086e9434a01a580d6006bc036001b98142c0522423a013610bd8191a456a2aba0cd4a2f41194033994652865003332375d0d340d4f1195a14700a20121a0a2484684641231e17ad0bd64376a89600d2c23180358819990c2026be17aca30e118c0199942be861006db25c0c4d7c10010dd08dd7434a01a680d600d4f04d7210980852243e0800891f45eb23ffc0ca006664374286c10d280c1e026b018441a4e06c006d381b640de4040d42912343d110c0444024a011d8176e85aa167f066a46bf235fd0d280696036d01bb00dd289360800891f45572118408c408c60243214d40d4a8774434b035fc28941001123ea2c4440b823180f000aae516588b1914ce077550a38896083b419a91acc86b4434a01a600db406ec06eb224d8557262e1162c2ab9316a8b160c8a62d6155c85350ee90400448fa2ab9448c840a02210221808880766020101014092404941127a8ad00a6a3abe17ac866a47ff8896044e88cd7032201504199c86e84374a1ba91bac8694034b034bc0d3006c003650369c0db206da06df835fc0d9206d206e301b340a2a947f428281564451e8ca603290177044fa2fbe17ac8fff0523a11d8090205dc113e82fbd45048c6e05ab816a80b0249c217ac8c6f42cc218380b1815da17ac85ec0970a532515ce059502c1031bd167c319a0cd48ce64328015340ccc86e84374a1ba90d280696069781b000db206f2036901b601b8c0a47423b051fd1ffe05d1112e231b82ccc3ffc1a1e8bb742d50c6f85eb21bb10ddc8694069781ba01b6e0cce506f866685572299c3acc857c673417a521d81c124378100217ac8c870bed8638855722f590cd48a67029a886f543b8222e03e0a3e1c142c86bc435ea1af90d280d2f034c01ba00ddc06dc0667219990ca406504363091f50f5046b8443a8a1f050f01500199c892e43742375d0d28069a035e0353c142e88e6090d2210510c219400a9a21ca0ccd07cc050ba1af10d7c8694034c01ba00db8857e0cd4a206050ba1af10d7a8694069781ba00ddc1243199d091f4335287c10d2806ec067321910199c86e9437521a581a5e0d7f06c781455119e092e42a60283c819433590e8c074c35e906a40374033390ccc8510028e8486833521aa10d548d57434a034bc0d3406e8035e8377c199c8666450ba1910cb842f590cd48c4f03e823e3d439e21d242b0846b92d0e18e243848a37028ea1cd82ae0287c917c87250a200cce50e386ea824321a991a5e0d8f05078ac68bb9a2efc990c19990dd48d2f06e30283cafac283d0d3c23380948841409110bd6433521aa91aae8d2f034d036dc1bbe118117df0bd6437421ba50d280696036d035fc17de8645144d091f43352851042728cd710a381f300f82a15a434a0349c0d5006ad036d01bc8235c215f4374a1ba91bae8696069781a681afe0d8f06e30353c42e22186028922b19119e0a9f125d091f45eb22abc0a80092e50bd062d5090c8645025702fbd18bc343e0800866a42340103508e4090f42120257d0d0a18e20800891f45eb219a90d080d07064f02b1917de85400322824b9316a84680206a11c8121e842412bf0bd64667219990c8a0c9e17df0bd6433521a900d8c06e80667219990c8a0684064f02fbd1b6e86dd469781a680d54069908d708330563415340ca0105132e915f543e823e3d0dc286e2434a01a583e508d7f02a00233c2894100117ac866a508ca1a501a4e06a8036001b680dd811ae0673262e00f828f870f9422a1c423a0bef432901999148c8dd7423a01a68081a8d4f046720cb864384b852992859524e90bd6433521a901afc06c6037081ba0199c8666507ea321c31700cf709b0a1f051f0e120e031c22fbd1b6c8db7434b034bc0dc006aa08d702b19152e835a123e866a467321bb50ddc8ddf434b034bc0d3406c10370034b80d7a0d5708d70834c125ca0e603e0a83550a8008cf08058ac6848fa8380158c9efd025003e1d065c2a5d06ec19140ca42fbe123ea0d30497283550ca40638463ba16a863346d010a801f062e5a07cc03e0a191441980ac648be9d428288845f424441001123e8490455722f590cd484bd04bf025fc0980075103b703cf81e9c0807040702f7c17cc1f244497824f8415c8a67029a81e690f309f284c5c202e8fd282ab90cd4a03203cc22e9c141e207c501c881a514fc0549054781e5541360ce6437621a500d7013c219ac8682033ca1d191d1c8e8f43a42379c0dea0dee037c039b81bfe0e2f071f01c681c4e050c04eb882140f34a0333e51040144db0293d0a008501442b023f90b880b470bd5091f47972627c375a9fe748d7024b90d281efd035201b840dd00cce433321444090c88e7097f216b083942ab917ae866a501c815b91c8e872546f3837b80e32071e039d0387c0a182046067327ed90d2806a80f94046b80f3489b60f8f2293d0c9c047103332375d0d340d4f0487a217809ca9b8f09d1091f437621bb51bbe8694034b01a680dd006c106ab81999125c864e3a8f091f4557219a90aa21fee1015079a834a1fe98557214380a8c0a0f404706940374019990ca00ce64376a377d0d2c069a03608355cf92c1005123e8aae433527f943fce0f2e5000033993d5086ec4376a377d10bc0694034b01a680d8c06e803608355c0ccc91ae049721938158c972d054b01e690adc9b6544db0391d099209973f5b091f455727fb80adc8e4746f3837980e3c1fb6434a01aa03e5011ae049721e69153e09b60dc09fc2855727f7d0aa2069403cd21ba00ca0199a313e11ae2837066a455787ecd3fba9fdf434a1fb58ec106eb479742ab90adc8e4746f3837980e240e2e038f07ed90d2819740dd681e691e5c89b60fe121ba50dd4869606978361c1b8c054442768275c0a02862e0c710401433321938193e0a5643d1211c408fc11ea441322178132e6d960cd486e1037411dc8335233990dd88694037281ba0925c379c1bcc0712071701c78104c89d70c570a568557219a919ae067a0c5c01e610a8c1f7342ae01574155e0cf7054307849199c8795437421ba90d280d2f06bb036fc3e500dc603cd218e13f0c85510797253f5116e4082155c856e4723a1c910e4a8de7037a837b80e24073a038a8387c3eea0f2e4276053f510bc6e8609f00b5618cd091f455722f5d19ac8a0f0f9c01e693e7c1f46434a01aa00d8811ae049727d30158c8a9602a7015b91e5c8e4744db0379c0e240e2e039d01d180cf29f5142648133013ae0bfb463385018db2a21783cd60cce46431f3f86c72363d0d2c0d2f035c81ba8fa241ae00dd004f0066721e55190c04c9046f851a8557233591c6e948c46f382a98b38c7ca10d2806b8037404d8509e00cce4bd6816a40f2a8c8603d121324174e05c4046f95cf848fa1aa00d80172d125d0a0f3e370aae466b21c941d1e1aed0add071a071f8143029442ab90cd49ed54f6c07c190aba0aaf0f84a1a503dde0ce646efa299c0a6a069a03cd21e611aae7bf60cd486ec0f798ce68f7502ab90cd48ce64f77a1a503dfc854d3dd71ef0155d091f45578150032e8892e434a023980d4806e80aac8486855727bbd0d2819743dd70aae4374019990ca00a670f35091f455721bb10dda8ddf434a01a580d340d7e03608355c14ce053503cd21e612e5a05124467892e8557262e00a6a1e623d9a0f2e4ae922178375805ac37a3067942aa856e824822ab909f01e4b4dd6221783d021ea84f54a29f83d68066643280327c0f3487a242a8815b91c8e8de7038201c28093c88fb05df97c3848fa1241155c86e8494421a50094006a80ec1024b9319615ba35ec7a660cd48ce6437621bb51bbe8694034b01a680d4806e803608355c199c866648d71dcd833527a28235c1d9d434a01bb019cc9da205632363d0d908d2f034c01ba81b8e70360cd486a846aba1a500d3406e103740377c23d831da155c866a466b862e00f309af70f0904d850d2806a80362046b83cae04f003caa151409921e6b0667278d5291885c4342d091f455721ba91bae9288469781a6808cc0d8f06a782b19121e8a960256815b9291805504723a28bd146c5b62123e86b8435ca1a500d2c06c40352836380dd2090f456327850333419a93c208cd70c5c01e613c52112d46f701c740b581e1209b0a31dd0d280dc64354034bc395a91ae037502178199c8aae4643031dd371a0dc643caa34bc0a8a04c903530146908cc12220b521e120e712217826c286940354046b8123e86c409388199918ee8dc646e3a34bc0d3006a603640243d158c8a3e025685508335233dc9394247d09208aae4335276f514fc055d0557877210b521deb434a01aa00dd81d820673215b91c8e8de703820127912ac092e42a1015000940079543cc26e0110bc0488494401a990ccc8d2f06830371863b4247d09208aae433521a900dc206e8063b233390ccc8d06067321bb51bbe8696034d01b041aae1dcd442f06e780adc8e4746f381c10093c89560497215080a8071fe123e938d0487a24b92e5a4efa3852869406c301ba0199c85ac0e56a719810bc1c4909c685448ebf812e0123e84904557219a93b2085a90e70221783b3a8694035401bb03b040ce642b72391d1bce0704024f22558125c9da205632363d27c4595a0cd48684034301999228e31da123e866a435201b180dc206e80487a2b1918ec86664256828f81a0c6d02123e866a4ec0870a50d2806a4036301ba0121e8ac64333212b4147c068436811c22155d085e02d61cad824822ab90cd48cd64563874a4225a8dee038d038fc3a7c11ae0eada1a500dd80ce643410758c0f308a8e033ca1d190e928de7037d039b81c1e108f0bd3091f4248273dd174c05ea47372379c0e0873ae123e866a435c035f80d8c06e80563219990d08064e067321bb50d2c06c10ea281e610a1805124467824b92e5a1bd20f350aae42a2813c03cac247d271a090f4256892e8248219a90d508d57434a01a680dd00ddf0333233990c9c0650064f81e690f4489b60294229590a1888fb0b2a849e8335216a437a807984e8ca46b9096a1bd803542355d368a0694034d019990dc20ddf2e05091f424822ab90cd49b8d03caa152039ee86940352035f80d8c06e1028922b1918ec88cf0343033990dda8ddf434b01a680d820d570497225582e5a04ad024f21e69121e89b6042f1b37848fa12410cd48cd6435401bb019cc8682033ca1d250df40e0f024f22558125c88cf0289235fd0d2c0d8e037498068c5c06e803cc46e80e6f41b20563419a90f309cd6434a01b840dd01cb148ea0c768557219a90d5006ec067321a0838468401448fa124119ac8e47439221c991bce06f5037d01c100e600746037f039980e72049e433ca2558174c092e42f42233c177e18b542d88321816de85b642108470848fa1241155c9c970cd5091f424822ab90cd4912d46f701bd81c3e071a0394839d8382c1c4d4e4206e340f2a9b8003cc262e037b01c29434a035f80d8c06e8028922b190ccc88cf054b01a100adc8ce64723a377d1bce069a03820355c093c8956125d055d0557871f531700a8603cc26e003cac247d0cd49c6603caa6e000f3085400e14a1a500dc206e8063b233390ccc85110683033990dda8ddf434b01a6824840d57125d091f424822ab90cd48a7f02a1031dd0f3086e146e321a501a5e06a80376065d00dd4092e467321e690ccc8956064f81544093c96550f451c4342ae8712437041e6231701c29434a01a900dd015590911091f433526e340f2a9b8003cc262e0385286940352035f80d8c06e103740144918ec866644678341819cc8ddf434d0355c235c092e4908890f8557219a90dd80ce643410707c0adc8a9602a8865d03cd433591c8e872646f381be80e8c0739033ca2e982f542ab914fc0ac70df206f4c0f30850c0c5c06e34e05c19991a0c31da09208aae4335233590f2a8548025c06fbd0d2806ec067321a080cf28746474721d251bce06f5037d039b81c1e05e9424f22efc096407a24b11864d83cd4247d0cd4869e036301b84117c88bf4563231d912bc068621f9040145eba6e340f2a843a03d026bf52f4a0996041322fed136e4122235c890703542628c28942ab90a8a6e7e136c14a21e5c95d24c38846b8378807984dd7044b51bdc1ba903caa132435fa6eae31701bad434a01ae0375c112d4af1837b80e520e76021d01e8137660795453f8277d0894506e08028bd74d7ea5e94132c4be616be6eae374619aa35ee6e2e08741e8209d86e860cd49b8d4543031dd0dc2869406bb01bb0c4c46be45ebc6e00371a1e5609208aae466b22a58154e055402a8812790f348e0f437d01d240cf2867a32eb128918ed060606130bfb863ba55c4278412e0171e07a0421d06c90370815d21e5d04f80da9a6e00b554456056341241155c8bd7466b2151409921b654553815500aa2049e438221c191c1e8de706f701be81c3c0e37038d039d80e9211630286819e517f68c960a310aae45eba15b929180e474392a379c1bdc0719039d0387c09ca91630274a26d817f6850d03020518833521e61317005c403d125d44368a0cce43332327c19cc9b40437621444aecc247d0dd09288434a0233cb78c19a919cc86ec4376a1a500d2c06c603628154056342f5d0e08870543832379c0dea0dee070f038bc1c7c071a073b013950a18099604f3814a117f686150a0304904557219a919ac8956024f261d40e088e0f47972379c0df40e4703a486c140adc96a503caa15140a900798433ca62e00d040ce642e201bb10f448694047381a90487c2ab919ac855402a8819e50f34867a047319b685eba387c1cec575e2baa13a609925ea60c6a19e6171e62920b5a0b8f0f41068d0cf3164519ad1a8c0d6e86324141e05ac35d905480cf30aae4d73a142435ca98751e5d18a642e49969848fa2ab90a1407954c38824b90a8417e518ef0490442f0283c3538043e0d40237990dec8de706f701bf00e280e47073701c181c4c0e8f024f2401c12ac17fe02e49ac6826489ee855726a8035828aa7022d161e848fa1241155c8cd64276061c4125c96050d5785aa90adc896602aa817a10cf285d4067f811384f7c2ab90cd48cd644b785aa90a900545033ca1e610d0418b8067321bb10d2808962d110aae4d342142812de5a9a0802849042d4867f8342a082646f321bd91bce0dee073701c181d1e049e4803869a4b0141241125e093e0d3e2401d0e8c8e8f46f3837b80e0006f60d3ea1005087c0877104d05c931d5091f45572698d0a081a700d33216a434e68b9733fb0cd64b7685df4c754100534d085a90cff06854104c975745cb98a4848fa2ab90a120f2e4c3a9a3b8d1d03cb90a0a18a642e48100519ac9a5042d4867f8342a0826437b2685126428dee034603a3c2c34446a08028490455723359087c08770413237990dec8de706f70391c1cdc0e8f0d1f015b9095205492d17091f454b061d030e224ba34241a3402e4816b0141e66720994209a141e05c90200a6874087c08770413237990de886f646f7a379c0dea0dee037c01c001c8e0e6e071f03a3c1c6c048c446b998b8200a16a433fc1a15041325dcc342898f20f45043c33fb04904d028aae8200a1241155c84710c728677509140a0f0cfc216a433f819fe0413237990dec8de706f70391c223484a90add087e02d687a08200a63c80f449773217f0401455723359087c082646f321bd10dec8de7037a837b81c8e0e6e06ff838bc1c4c0e8f0cf22155021ca66da09208aae466b215b909520549054799c382e4866f00b580a0f024822ab919ac99a703cc262e0336c056e4253012a40a920a8f048f21c010e048de706f7037f80e240e2e03a301ce013ae06794cb7817a11a2e08ff44db05018723a1c951bce0dee06f301c08c7542ab90cd48a9602a881e6932e88520434a01b050dc206e8034b031d90ccc86ed23d70aae466b2235c0a8c091e438021c091bce0dee03a301c94cc742ab919ac848e438021c091bce0dee038c81c780e8c0725039c0662d0a8c056e4cbd21550872c1241155c8cd643cc214303170197a4563812a40a92196f02f4219e50f44868a0c9b014a43cd42ab90adc8a9602a881e692c30066a436001bb00a42865019cd0490455723359095205490b2485e8824822ab90cd48cd64c83064880f3098b80c97012390e00870246f3837b80e08070a038c81c780e800746039c012790a1809560553864f80f448bbf02f42259d174c0450033ca1a0819cc86ec46efa1a500d34069e06ab8581421f8117a0cd485ba0c9b01e690a5297c2432701a08901c19a9194c17ad437421a500d8006ec0b9c05218200a124108e218e50bfe812790e08870646f3837b80e0006f63177040142482645108e218e50bfe812790e08870646f3837b80e0006f60815091e824822ab9091c870043812379c1bdc070403928127912ac0aa702b72602863bc1241155c8a5f029701e610f3489b60820a154420520dee0383038980e300725024f215b908f41168445795fe855722a580aa217e80f350aae452f81e610a8c63560802848e448f2639411ac209a11ee630e08d8247a08028cd645c705dcc104c88d6048f25dfd0e00908242eb0379c177c59c608b210ba155c852e03cd215440adc872546f701c0820608b97315b0e4744ab112f82482401d0e9286fa0707860d424f41e6908f8052e03d1211c411ee5fea0adc8a8e0cf308264237091e82a8879a8322062893166333a199c85144374a1a586bfc100510ae0856140f08560a010a5f029701e610f3488d70b0ba23dc48b43cb90b58625e16ae1e820d2835fa14be064402a08a26833521aa51aae8696034d035dc1bbe187919cd091f4248219a930e01875063ba1b850dc48694034b01aa01aec06ec06bf824b9127c049e4383237b830f20ce6454385f940f2a987b0c3c01e610c88289a14be18780f31063121af0aae42a28132480e41538114e09fa4b0c0d768b0c06a88200a124112ac092f0c1b2170030c4900743a323a3d1bce0dee038001bd8c164247d0cd48c774370a1b891b8e8694034b01a600d500d760376035fc0d90092e4b028612c0f308a5f02a0028993072864422930aae4c05060fc204098394228014b80f348552023d040c11bdc587a155c8a96054b815b90f3496010e4b066a456325d744fdc60950802900743a323a3d1bce0dee038001bd80b92048e448f211e483641005091c891e423c902a848fa1241155c85c9063ba1b851b8c8dc7434a034bc0d3006a8037601ba80d90092e4b02860180f3088de048f21c091bdc07250c05015b912cc5fda155c8a7e02a285f943cac19a914be0540066721999158c864403420ce68238823d808f407a243cd25eb5194c113c148d049045572335909620555024721c010e048de706f701d180e70067945d305e88bd6a32982dc61ba2123e86e1437121a500d2c06a8035c824b9089440220d9816360c1a2fbe080086e84375237590d280d2f034c17b6820021b851b8c86e4434a034bc0d340d27035401b300d425eca19cc90f517df098f0a2b16181a4f0aff0b19045a12cf0bd7423d014a5149e8c2f0cb906e8437521a501a5e06da037603718b5d4349c0d500d3f0366810352188160502c6210a045f414b8194c199a0e7286fa0e4d11630274a27b9180e2fee08028bd742670108817f68bd7458f2309c2c8c5dd4200c247d0cd486e8437521a501a5e06a8035a835d80dd80d8f0b02824b909d410320453833990c6227fa09208de6437b2379c1bdc0700073701c18123c96e40bd506080c5b091e489a911a838021c0921048de706f701d18b7742ab90a141ec6083c042009ed0490466b21bd926428dee05df01c181d1e111a4b0d049e8b2d04008200210e0b7a419990dd08694035e01b00142c1486187c45520d6a0d762637063105438ce6848fa19a90a740690158d0490437b237b80e0c0e8f0b78049e823b03298121e95e50ccd04004218010d4206c5a58368c1c010e048e0746f3837b80df4073a03a301ce00e8a5b560800891f469381aa02d4210362d5a4552112e13ca0a9a339a0e50872943952379c1bdc06f8039d01d180e7007442dab08e602a6052082d687e2835421aa90d280d2f06b3036dc2d9c271e117e844a2d650e1e470fa1c411bce0dee037c01d180e70111a43a216e285eb219a917fc063a4318818c819cc8592033e0b2e834f21a810d280698037601b202cc02b1a0800840d426c21a550d2c1ac623d631da080096a0045fa1124081a8d27469721a501a5e06e10377167388a009c7834a16f18433840d8693a1a5069b41aa049743359264296612235049046f321bd91bce0dee038001c182234891e44a7049e889d85218b2205e98693a34b90d280d2f035201aa890941af00d800a160a41050d46f387198241052285eba2e580bd485e94b2221880188c2fee17ac8c372ced091f436d236dd0d280d2f035201aa8b5cc1a680dba2fbe0db48db7434a034bc0dc206ee21fb0bd643352313c31d45ab4b39c24b9235c08e7121f06b44b2e090f82848f768b4a96ad845f222fd210e0452022410c785eb21874186c2fbe08008bd6425f025fc0f2a8897045fa13c52d1234fa08a224ba0d3c86a1434a01a680dd806e42ce7040145eba1304098413960d281aa20db48db7436ea1a501a5e069a034f01aa80d3242c60a142aba225c17a2218a1bba0d2c1ae60d3c22fe25121aa217ae8cd64657019600cf28bfb4747a37b873b433591bcc86f646f3837b80e940e8f283905de0bd1061e17df082644cf051a8b300c7786f70e8f83a306798787a235c123c9665485e870182e602e5878f43a3c0cf287382b9b0d2e081b040145eba1304130e28be0bac44ba0cd48d1e216b06940de50472081b06981a9d0cfb0a35086e021904fbd243a103622ae333a155c8cd643822383d1bce06fa0723839b80e92056e42f4a2a38177c19e6123c848e446b9619889b85e9866b219a50cd0867e03450679869781ba833343ffc0dc286e2434a01a580d9c0d5f035c81b480db0059202cca16612204057402e8a132080ec1bb113cc86940d710401437a01c70104c883e020f0a2f871f01d04149e8529426f065c824821c181c2e1131093d05d60cf3047a093d128918ef040145eba18d80dec0702070f81c740e78082644cb811b409d291630272a24590c4c852603020519848fa25bc096c24ba0bc217a61bdc40c20e008de70e3d040148148123909ca870044cb90bc8841048e8200249744ff42f590cd48c4f0c7106e2434b01b480db005d1166d09c746978d6788b18bfb85af8fae82002243d0910926a2ba70dd7434d0d4f824821bd926428dee02f081c1822348ba7093d058417f7113418ef0694035204888274a458c0c482fee0b5831da24be1036097057320c442fee177e127a223491150a3505e00bd3040045eb25715100e080e05ef82f98a7ec2f590cd495a80ad905685189e062902f6817c00c7095574370a37190d280d2f03530243d091088ce2a650400448fa2218110e0402020284d7429fa8c5f08a41222820022f5915be0404040782f780be450220800891f48d98243d0910958444670233c127e04a009ae8555d18be121d0206a10a4109c120e431c21a500dc48dc646bb01a581a5e04fe46af84580099055de0800866a4aab255c02826125c0673254ad190e140c4417810682a6e06b5036d013a9216809e6431c2416035cc1001123e8bd64557849282476120908fa84948125c93240275212b011cc08e70206a13b8106c130d094802fbd0c7092890db50511199d084e081b152027df0400448fa2f592a7c923b0497211c8095808e60473847182a8886940693854c9081a85ec041b131a833521ba0241c06664667233dc97f419a92826125c0673254ad190e1532434a01b18241c0ac642a7129c848fa1aa01aec06da0497242d00a9c47da199c86e84374a1ba90d280696069781aa00de20d8f09138ac6820022f590cd4880e040785439189e0cde031c21b851b8c86940697837380d4c06ea0487a49a83334100117ac8bef48d981b691b6c890f434a01a5808520475023a021380dd00d7706e78407c934c100117ac94c0456f853bc27de897e04bf83a980f380f4e07a78514d28b453aa0800891f45eb219a90812500a08008bd647ff84fbd097c097f076f83d1c0f4a8f4e07ab05181152c0a9e0557219a90b580c774370a37190d280d2f037601a980dd40ce64244233390c880466064301e610a6a51e60cd48cce437421ba50d280696037601bc419f4339a0800891f455722f591ffe14084206012f812fc097f03a883a981dbe079c07a381e951e9c0f4f07ab0514d28b41460454b02a78152e079a4a4c21a500d4806b8037401221199c84660467824fc190c07984804014d4a3a4247d0cd486ce03760339929160cce4374a4a210d2c04a103788cfa8a378aae8557219a9190c0cf6032201e6114cc147e024421a991a5e0dc602d60c77848fa1198127e14790a338638855721b890d2c06b9027801e550a8a050a0264814691c6e871c46f381bd40e080746039204234914c18c80b2405ac063ba1b890d2c06d20b350ac646c7a34bc0dd40cce42d61383848fa19a9155e04a005438122128601a92123e9445066721ba11bae8694034d01aa01aec0d4f04972243d0a9c04ac13f5091f4335250d4091086a4435321a501a5e06a806bb01bb01b1e092e42a7027ed24622b1a0cd4940c0a0da2abc2858869406bb01bb0232427ee123e866a435201b84121e941d067321bb51bbe8696034d035dc1aae09fa4256092e831886388340867983352504c19cc8a9e031882b1913f691c10d8d091f43762377d0d28069a03630355c9eac19a919ee064409ee046a82002247d17ac866a49f821028110c088703b30124817de91b308e301b691b6e8488434a034bc0d4406e803770333919cc864408d513e7020022f590cd4840d4693a46810d280c4f2395040045eb215c41f9e05ac27a70d8e46c7a1a581a5e06e60353138b848fa1a891a8c8694034b01aa01b1c092e42a70ac689e8127286978371863bc247d0cd4938909ce84ef50d2806a4037081ba0121e90720333233991bbe869a06ab824b911cc08e725fd091f433521aa00d600d760376024b919cc854e0318841c90dc48dc646e3a1a581a5e069806c381a981ace06ea03640243d091086664563212b0239c851104ff2271d09dc1512123e866a49c6a1a500dd80ce6454f041c91b8c8dc7469781a600d4c06c802442128056341a900dca0488446786468335233d818ee86e2434b01b4859744de118ee891f46e321b911a5e069a035301a840910893f117f091f49b7a41c90dc286e4434a01a680d5006a1213d091f433524d850d2806a80376024b919cc854e0843a33dc0d408ac6434c06c883708c77820024390206c2d7c3f142f590bd805ed02f702f7817be128208c88243d0910933a097aa1001123e8405023a811d0264884a0099f833390dd086e9437521a500d2c0d2f037601bc41b1e46ae190e12e7092e04bf833341430294c2f590cd48600093a233390dd086e9437521a500d2c0d2f0376035180de20d8f06e3046ac0c708631067321654252211aa080084050239129c86f321bd91bce0dee073703a3c83e413a881041001123e91910487a1221119c041a094e21538095808e60473930d89000ce689772321c25ce0666497f218c40c7086e146e321a501a5e06b006bb0359c138e473a0cd48ce6432a21bb50d2c373e104c8bfb42c2818882c844ab097441c110e0c8de706f701cc80e6244ea08008cce4970a375d0834069a252f059c25bb06e8437521a501a5e06ec06e311cc8667230190dd286960dbd0400448fa19a91ffe04b80961214e814ec0926033682b190d8c8d8e46c7a1a500d2c0d2f069381b380da406d80353010350b2404884417817442cd41001123e919108d00243d0910840d441782338253884ac022e21a791a7e86a1434a034bc0d3406ec037501b902398333a0800891f422102218110e0496025c011710d3c8d3f434a034bc0dd806ea08e48cce834d06e4848fa46fc49742d5c0b1a913318ef0d4f091106960da5058816ff06a203740472c6674150467d419a90c6210b4487a8ce686bb01b68216827fa0d281b860dd08dd7434a01a680d500d4f24f50400448fa205808c20462024a81e001e0e484e235c122208008836020c81221228222fe17ac860006672451c63bc19990c2486e8434a0dbe84cb88468517052a823a1268832a0666823a8654820022f590b00042a05f7a243d0db486940d4904680c8d05120c8d084f13f70a9e0318818e10dc28dc7434a01a600d5006c808d70ac6833521ad51adc8694034c01b841bbc464e0c8c333a0cd48cf705430333909d486e8434a06b583220ce683528373c0dd2048643332239811ce19520cd486a846aba1a500d3406e103740377c0c708cce4318833dc673418e1228e333a11cc24ba142e0ce643220a278803856e82788544848fa1538155e092e42508cfa85eb219990c2004fe490e0d768693a1a5090742f590cd4863d078383339234686e8434a0d2788d9890e88d7090f82568ac68206a11c849742f590dc206e8031c2183433342f590cd491ff031c2183418bc0666467321ba10d281bb20cd486e146e321a501a5e06ec037503399193c199a095827fa0cd48d27469721a501a5e06e1037401bb80c70866646830ce68335247690d2806a80376046b819cc890f43532353d1a5e069a06e30375c0c708d060ccd066a435201b840dd0090f431c21999235c8d0606aba33990d34377e203c865009b311940cd5064508d506e10c71066a464383399153c0631031c227f90dc286941aed06ed19cd0bd6433521aa10d548d57434a034bc0d3406e10374036dc1bbe461623228c5f0353234bc1b8c18e2123e896e025a892e848fa19a9094004a1056322a7819cc8c8719f504004433021bc206c2f590cd48d27469721a650d280d2f034d01b840dd006ee036e91858643818e10c62339a17ac866a435221a991a9e8694069781a680db406ec06e30375c17de86384667218c4190e339a1a5e36de17ae8c0f22d30400442f810d0206c12e00b5a043a0487a16351a9c86980d9b04b802d6810e822d631de097005ad021d031d9121e91451b8d06090d0304e542802279c4ebc2678099c152a17ae84e9430a04e58200234b81ace10be081b05ad021d04511227e16361b1e8d2f0dd505ad22a906da17df109d0854042c50d3c86a1434a01a680dd806e421a10bef434a06da854f0ce6831c244c0375419445f7c34bc353412e0087405ad117d113e0d4d06980d6906cc46978d3f834a06e8837421a50360416c42db437b80e0c127a0bd485d4225d0dee0e05058c46e3234bc366417844b3c34bc6e34415824f4178033cc1241155c8cd6438301c940e700e8f088d212790bd2896602f1015b90d0019e61bdc07250add068c0cf30dee0e7105e20cf3073807478401c2f54333d184c19a61bdc1c760a348e37438ea379c1bdc0712038b013b027b41001123e840d4497210a0096c22fa123e84a204a30cfa867b05998573859882002247d0884088608bb10960cd5091f4335233991bbe869a06ab82258497436dd1a5e1bba09208aae466b21c100e140746219710c9155d0de71cdd04014737241a51bce0877021f10bb833d067985eb219a91a4e90dc21510bd6433521aa1213a86940627903685eba301c181c19a6153c27ee0d948d96434a01a580dc206ed083910b985eb22fbd160c90701b6d049e433ca23d80aaa259e08009005123f0d2f1a5d040042189059883d066883b490b983480c77821f0826826889c6837a871c86f38379841342ed84afc2f590cd4863946279083868f8ce685eb219a9189e42560800891f48508103508a40431045f2421c12de24ba0cd48d27469721a501a5e06e103771096848fa10d8210a1087125d066a43542355d0d28069a03708377c20e4420e18be2fbe123e87dc125d091f47ff81f684974178424f441e827341241155c84ba04bb849e848fa41dc335412d8114e22fa12de088f117f107319cd070043812379c1bdc0746039c0401c2f4c19205fdc2f5d188e062117f70671125d091f4335212546734347c63bc34780c6231da0d2c365a091c891e423e011b84134174816bc17aa17ae8e6e439c2379c1bdc0de6039d01c081c3e0bfb448f21884209e13a215ce1636086c05750b1b0436081b06960dc504ea13f70de70e090bef4206a1b750d341a660d2806e80ccd040145eba26f80c280826421004e984a705ea831104e886f3837b81bcc07020413211f0247410050e040e1f081da247908401396080286f603810209911ee123a0dc218e60c0c13960a620c3f138f054102960ac68200a1bd80e04048e448f223dc08da209a09208e1e43882379c0df0070407030127908f4123a0a0a27ea153c063113ff0a8613cd040145eba1bd81c3e071a038e839d809ca84e9430a02fed0c08051a428c211b40a1a84dd104d0a9702ac0285c289414184efc2ab92002335a081a892e4697234bc35541a440d2419e6

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17216 21311 == neg 8 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 45 ||| pos 54 ||| neg 56 ||| neg 60 ||| pos 72 ||| neg 84 ||| neg 103 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 45 ||| pos 54 ||| neg 56 ||| neg 60 ||| pos 72 ||| neg 84 ||| neg 103 ||| neg 106) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17216 21311 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 4 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 45 ||| pos 54 ||| neg 56 ||| neg 60 ||| pos 72 ||| neg 84 ||| neg 103 ||| neg 106)) (b8 : f 8 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b42 : f 42 = false) (b45 : f 45 = false) (b54 : f 54 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b72 : f 72 = false) (b84 : f 84 = true) (b103 : f 103 = true) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 65, 77, 84, 90, 108, 113, 121, 144, 169, 207, 213] := by
    by_contra hno
    have : (neg 8 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 45 ||| pos 54 ||| neg 56 ||| neg 60 ||| pos 72 ||| neg 84 ||| neg 103 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 108/2=54 by decide, show 108%2=0 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b54 : CertH5.Sinz.extAssign p w 54 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (53, true, false) (by decide)).mp ⟨i, (coord (q i) 53 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b32 b38 b42 b45 b54 b56 b60 b72 b84 b103 b106
