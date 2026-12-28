import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))))) (.fork (.fork (.fork (leaf 2348867587) (leaf 4496351235)) (.fork (leaf 1275158531) (leaf 4496384003))) (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))))) (.fork (.fork (.fork (.fork (leaf 9329221763) (leaf 10939834499)) (.fork (leaf 13087318147) (leaf 9329238147))) (.fork (.fork (leaf 13087334531) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835))))) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (leaf 20342374440963) (leaf 37935634227203)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90718904295555) (leaf 81923079708803)) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 1105927) (.fork (leaf 12645390409731) (leaf 21441483431939))))) (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691)))))) (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (leaf 117877573070759544562450567))) (.fork (.fork (leaf 84122371432583) (leaf 110510650499207)) (.fork (leaf 110511187370119) (.fork (leaf 84122371432581) (leaf 110510650499205))))) (.fork (.fork (.fork (leaf 110511187370117) (leaf 110511187435657)) (.fork (leaf 118482109776551452418818180) (.fork (leaf 118482109776551452888604806) (leaf 118482109776551452888604804)))) (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 85221614641283)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (leaf 1155085))) (.fork (.fork (leaf 15944059559941) (leaf 24740152582149)) (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709))))) (.fork (.fork (.fork (leaf 42334217707533) (leaf 81000834017453136196747268)) (.fork (leaf 86321394720901) (leaf 95117487743109))) (.fork (.fork (leaf 112709673787525) (leaf 95118293082253)) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 95118293049477)))))) (.fork (.fork (.fork (.fork (leaf 112710479093893) (leaf 112711552835717)) (.fork (leaf 112711552966797) (leaf 119691183188135269071143044))) (.fork (.fork (leaf 1171471) (leaf 17043571204103)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799))))) (.fork (.fork (.fork (leaf 43432789811215) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 96216999387271)))) (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113811198828687))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120294539230241169366663302) (leaf 1187857)) (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840))) (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 79724190736521) (leaf 120899075936032527735685256))))) (.fork (.fork (.fork (leaf 120900256527653245146988680) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))))) (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 1220629) (leaf 15944596496389))) (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901))))) (.fork (.fork (.fork (leaf 99516071190661) (leaf 122109330011296305306026116)) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47832447049751) (leaf 47832446984199)) (.fork (leaf 84022336846697872777953286) (leaf 87421443301511))) (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))))) (.fork (.fork (.fork (leaf 118209782210711) (leaf 122713866609000723063652486)) (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718))) (.fork (.fork (leaf 1253401) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 84122774184073) (leaf 119309428007061))) (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))))) (.fork (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 2080612379) (.fork (leaf 1946378251) (leaf 3959660571)))) (.fork (.fork (leaf 2080595987) (leaf 3959676955)) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 3959644171))))))) (.fork (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10403078283) (leaf 12550627475))) (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 33537051025429) (leaf 51129237069845))) (.fork (.fork (leaf 33537051025421) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 121506572230797)))))) (.fork (.fork (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (leaf 18144022454295))) (.fork (.fork (leaf 52229017165851) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311)))) (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 35736342732825) (leaf 35736342732817))) (.fork (.fork (leaf 35736342700049) (leaf 123708011454623)) (.fork (leaf 123708011454621) (.fork (leaf 123708011454617) (leaf 123708011454609))))) (.fork (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))))) (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 88255274414894044026257412) (leaf 126945623549545180858433668))))) (.fork (.fork (.fork (leaf 126945623585573977877397636) (leaf 1368103)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 56628540137479) (leaf 88859811120685952352403462))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875364007) (leaf 127005338427527)) (.fork (leaf 127005875298439) (leaf 127550160255335989672951942))) (.fork (.fork (leaf 127550160291364786691915910) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280))))) (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))) (.fork (.fork (leaf 128759233702949702855835786) (leaf 59927477723179)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 129361999467265690067828876) (leaf 129363770354696766184784012))) (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 61027123585063) (leaf 61026049777679))))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 131404458746027) (leaf 129966536164050399005032590)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129968307114531869905174670) (leaf 1450033)) (.fork (leaf 62126769446959) (leaf 62126769446957))) (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 106114751783085) (.fork (leaf 106114751783057) (leaf 106114751766673))))) (.fork (.fork (.fork (leaf 92487031319405306755432466) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (leaf 1482805))) (.fork (.fork (leaf 64325524299813) (leaf 64325524299797)) (.fork (leaf 134702859460757) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))))) (.fork (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452)) (.fork (leaf 34638307581975) (leaf 93694038668630720082395158))) (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 135802505322675) (leaf 135801968320663))))) (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558569) (.fork (leaf 66524816023607) (leaf 35737953542185))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 136902151184537))))) (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 1548349) (leaf 35738221977645)))))) (.fork (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 68723839311917) (leaf 95509714816837451367415836))) (.fork (.fork (leaf 106115557138605) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))))) (.fork (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 4362592317) (.fork (leaf 4362592289) (leaf 4362575905))))) (.fork (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 8657575993) (leaf 8657575969))) (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585)))))) (.fork (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559217) (leaf 17248559293))) (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281))))) (.fork (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54431396159491)))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 55530505183301) (leaf 42336097181701))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55530236715013) (leaf 97926681115943859833552900)) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676)) (.fork (leaf 1630279) (.fork (leaf 56630151028807) (leaf 43435608825863))))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56629748359175) (leaf 98531217785703672605851654))) (.fork (.fork (leaf 118211393167559) (leaf 127007486189767)) (.fork (leaf 113812943986823) (.fork (leaf 127007083520135) (leaf 127007486173319)))))) (.fork (.fork (.fork (.fork (leaf 137221566992414602499211398) (leaf 1646665)) (.fork (leaf 99135754527527676485877828) (leaf 99135754527523827993837576))) (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103698209809360273544))))) (.fork (.fork (.fork (leaf 137826103698209809360257160) (leaf 138430640403998419151503498)) (.fork (leaf 1679437) (.fork (leaf 51132727140421) (leaf 59928551661581)))) (.fork (.fork (leaf 121509793849485) (leaf 121509793800333)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)) (.fork (leaf 1695823) (leaf 131406606508239))) (.fork (.fork (leaf 122609573945487) (leaf 131405532717255)) (.fork (leaf 131406606491851) (.fork (leaf 131406606491847) (leaf 122609439662223))))) (.fork (.fork (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))) (.fork (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158)) (.fork (leaf 1712209) (.fork (leaf 62127843434569) (leaf 62127843434513)))))) (.fork (.fork (.fork (.fork (leaf 62127843418185) (leaf 62127843418129)) (.fork (leaf 62127843385361) (leaf 101553310987325458780586000))) (.fork (.fork (leaf 114912858317001) (leaf 123709085573325)) (.fork (leaf 123709085573321) (.fork (leaf 114912858284177) (leaf 123709085573265))))) (.fork (.fork (.fork (leaf 123709085556937) (leaf 123709085524113)) (.fork (leaf 140848787191137255437123730) (.fork (leaf 1761367) (leaf 65426780905495)))) (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511432038939215052822) (leaf 135804250415303))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)) (.fork (leaf 1777753) (leaf 66526426882121))) (.fork (.fork (leaf 66526426882073) (leaf 123709622509721)) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 142662397276985583665217688))))) (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 105180088500219139439820828) (leaf 139103322218701))) (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 69825364418591)))))) (.fork (.fork (.fork (.fork (leaf 105785658228184424664121374) (leaf 123710025162959)) (.fork (leaf 140202833862871) (leaf 140202833862863))) (.fork (.fork (leaf 123710025097375) (leaf 140202833862815)) (.fork (leaf 140202699514015) (.fork (leaf 123710025212121) (leaf 141302345490653))))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 141302345474265)) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)))) (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6913040483) (leaf 7181475939)) (.fork (leaf 7718346851) (leaf 6778806339))) (.fork (.fork (leaf 6778806307) (leaf 7181492323)) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7181459523))))) (.fork (.fork (.fork (leaf 7181459491) (leaf 7718330435)) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834))) (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619)))))) (.fork (.fork (.fork (.fork (leaf 15504007363) (leaf 15504007331)) (.fork (leaf 15772442787) (leaf 16309313731))) (.fork (.fork (leaf 16309313699) (leaf 15235309731)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 134706081079523))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (leaf 134705544192165))) (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607))))) (.fork (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))) (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411)))))) (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 135805190037703)) (.fork (leaf 135805190037671) (leaf 146893563953245979992965286))) (.fork (.fork (leaf 1908841) (leaf 66528037642343)) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341))))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121)))) (.fork (.fork (leaf 136904835915977) (leaf 136904835899593)) (.fork (leaf 147498100659037338362216616) (.fork (leaf 147497805479605312215908520) (leaf 147498100659037338227769512))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627415068771) (leaf 67627146567723))) (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613))))) (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (leaf 68727060930637))) (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104127590605) (leaf 139104127590573)))))) (.fork (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732))) (.fork (.fork (leaf 148706731317236538923385004) (leaf 1957999)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))))) (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)))) (.fork (.fork (leaf 131407143362735) (leaf 140203773255855)) (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 111225898279995991999184976))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))) (.fork (.fork (leaf 111225898279994892218925104) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))))) (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 2007157) (leaf 68727597867109))) (.fork (.fork (leaf 68727597867061) (leaf 66528306044981)) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028021)))))) (.fork (.fork (.fork (.fork (leaf 136905641205941) (leaf 151125025727869210456785108)) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756))) (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))))) (.fork (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 69826975031351) (.fork (leaf 140204444672231) (leaf 140204444672215)))) (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393857718)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414)) (.fork (leaf 2039929) (leaf 113643749955258445950943320))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339064))))) (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (leaf 122))) (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615731) (.fork (leaf 8523833403) (leaf 8255332459)))))) (.fork (.fork (.fork (.fork (leaf 8255332411) (leaf 8255266875)) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))) (.fork (.fork (leaf 17114816747) (leaf 16846315707)) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084797) (.fork (leaf 68727732019261) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149))))))) (.fork (.fork (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (leaf 69827243728959))) (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951))))) (.fork (.fork (.fork (leaf 140204578889919) (leaf 140204578824383)) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (.fork (leaf 2105473) (leaf 70927023743041)) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358969537)))))) (.fork (.fork (.fork (.fork (leaf 141304358772929) (leaf 141304224751809)) (.fork (leaf 141304224555201) (leaf 141303956119745))) (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))) (.fork (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4243717)))) (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (leaf 4342033))) (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4210967) (.fork (leaf 4227353) (leaf 4260121))))) (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (leaf 4210971))) (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4342043) (.fork (leaf 4227365) (leaf 4243749)))))) (.fork (.fork (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4227369) (leaf 4260137))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4243757))))) (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4210995) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4227389) (leaf 4243773)) (.fork (leaf 4211007) (.fork (leaf 4227393) (leaf 4260161))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4227397) (leaf 4243781))) (.fork (.fork (leaf 4211015) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))))) (.fork (.fork (.fork (leaf 4342089) (leaf 4227409)) (.fork (leaf 4292945) (leaf 4211031))) (.fork (.fork (leaf 4260183) (leaf 4243805)) (.fork (leaf 4211039) (.fork (leaf 4211043) (leaf 4243811)))))) (.fork (.fork (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4243813) (leaf 4211047))) (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227441))))) (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445)))) (.fork (.fork (leaf 4243829) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (leaf 4292987))) (.fork (.fork (leaf 4358523) (leaf 4243837)) (.fork (leaf 4211071) (.fork (leaf 4407683) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (leaf 4497955))) (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4407687) (leaf 4424073)))))) (.fork (.fork (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4407695) (leaf 4424081))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4473237))))) (.fork (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857)))) (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (leaf 4424093))) (.fork (.fork (leaf 4440477) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4424101) (leaf 4440485))))) (.fork (.fork (.fork (leaf 4473253) (leaf 4407719)) (.fork (leaf 4456871) (leaf 4473255))) (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))))) (.fork (.fork (.fork (.fork (leaf 4489645) (leaf 4555181)) (.fork (leaf 4407727) (leaf 4456879))) (.fork (.fork (leaf 4489647) (leaf 4555183)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4424117))))) (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))) (.fork (.fork (leaf 4440509) (leaf 4407743)) (.fork (leaf 4489663) (.fork (leaf 4424129) (leaf 4456897)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (leaf 4424133))) (.fork (.fork (leaf 4440517) (leaf 4473285)) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287))))) (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (leaf 4506057))) (.fork (.fork (leaf 4407755) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4538829) (leaf 4407759)))))) (.fork (.fork (.fork (.fork (leaf 4456911) (leaf 4538831)) (.fork (leaf 4473299) (leaf 4473303))) (.fork (.fork (leaf 4424153) (leaf 4473305)) (.fork (leaf 4424157) (.fork (leaf 4424161) (leaf 4456929))))) (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4473319) (.fork (leaf 4424169) (leaf 4473321))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4407791) (leaf 4424181))) (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335))))) (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (leaf 4522489))) (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491)))))) (.fork (.fork (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (leaf 4489725))) (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235))))) (.fork (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (leaf 11543863340)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 483339)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138747) (leaf 1597451)) (.fork (leaf 1138755) (leaf 13422362635))) (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 14227767307) (leaf 14228217940))))) (.fork (.fork (.fork (leaf 1794059) (leaf 1794187)) (.fork (leaf 15033171979) (leaf 876555))) (.fork (.fork (leaf 1925131) (leaf 1138795)) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667)))))) (.fork (.fork (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 9663832080) (leaf 9866182672))) (.fork (.fork (leaf 83572547584016) (leaf 9663963152)) (.fork (leaf 10939924496) (.fork (leaf 94567664025616) (leaf 95667175669776))))) (.fork (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 9664159760) (.fork (leaf 9664225296) (leaf 13087408144)))) (.fork (.fork (leaf 109960827043856) (leaf 112159850332176)) (.fork (leaf 116557896908816) (.fork (leaf 123154966773776) (leaf 9664552976))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15771762704) (leaf 9664618512)) (.fork (leaf 16308633616) (leaf 10200743955))) (.fork (.fork (leaf 10201751576) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 12080021523))))) (.fork (.fork (.fork (leaf 12080799796) (leaf 12214255635)) (.fork (leaf 12215017526) (leaf 483347))) (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 13422362643)))))) (.fork (.fork (.fork (.fork (leaf 13422977096) (leaf 13690830867)) (.fork (leaf 13691412556) (leaf 14227767315))) (.fork (.fork (leaf 14228283476) (leaf 1794067)) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))))) (.fork (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099)))) (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (leaf 100065759117336))) (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))))) (.fork (.fork (.fork (leaf 112160387203096) (leaf 116558433779736)) (.fork (leaf 14698086424) (leaf 123155503644696))) (.fork (.fork (leaf 10201423896) (leaf 15771828248)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11543085091)))))) (.fork (.fork (.fork (.fork (leaf 11544059948) (leaf 11677319203)) (.fork (leaf 11678277678) (leaf 12080021539))) (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))))) (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 14227767331) (leaf 14228414548))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794083) (leaf 1794211)) (.fork (leaf 15033172003) (leaf 876579))) (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691))))) (.fork (.fork (.fork (leaf 1335411) (leaf 100067101294636)) (.fork (leaf 11543207980) (leaf 12550766636))) (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 116559775957036) (leaf 15771992108)))))) (.fork (.fork (.fork (.fork (leaf 11543666732) (leaf 100067235512366)) (.fork (leaf 11677425710) (leaf 12550783022))) (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 116559910174766) (.fork (leaf 15772008494) (leaf 11677884462))))) (.fork (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316)))) (.fork (.fork (leaf 116560312827956) (leaf 12080472116)) (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 12214296630)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 109963377180726) (leaf 112162400469046))) (.fork (.fork (leaf 116560447045686) (leaf 12214689846)) (.fork (leaf 12214755382) (.fork (leaf 548923) (leaf 1597499))))) (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (leaf 13423304776))) (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 1794107)))))) (.fork (.fork (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (leaf 1532011))) (.fork (.fork (leaf 1925307) (leaf 942139)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691))))) (.fork (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 14227767363) (leaf 14228676692)))) (.fork (.fork (leaf 1794115) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 1925187))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597547) (leaf 1925315)) (.fork (leaf 1990723) (leaf 1597555))) (.fork (.fork (leaf 1990851) (leaf 112163608428616)) (.fork (leaf 116561655005256) (.fork (leaf 14698479688) (leaf 123158724870216))))) (.fork (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (.fork (leaf 116561923440716) (leaf 123158993305676)) (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 13691150412)))))) (.fork (.fork (.fork (.fork (leaf 16309125196) (leaf 14698578004)) (.fork (leaf 123159530176596) (leaf 14227955796))) (.fork (.fork (leaf 15772319828) (leaf 14228021332)) (.fork (leaf 16309190740) (.fork (leaf 15034179680) (leaf 1794155))))) (.fork (.fork (.fork (leaf 1925339) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144)))) (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd690b7c4baa62f020df10738820a2755308010bf683a4c1d461f5d056e85b746a522a29176485e0415420e75069585cac3e560d730479833cc18360ceb0ff58d8a26a530e9304b987dcc1ae608f30fb5837ac1c3636298411898a616263a2985198294a54530e9315e4835cc1d160c1b10f88294c1092088b0545823cc2de60ceb040d8208c14660b1295e4c3a4c2e161f6b06f58212410460b1310f8828cc171621c9852985bcc12352ec997a48d5241d260a190738831242e16088b06b9823cc1836082b06758294c132a0d3304114bd2611921f151aa482aa413520c4905e087c2c2ee61ef29aa4cf9241ae60d2b06f5839d43d9a0b129f24c23241d1627f09b24c23242fda0e93074e85eac10d60c6b06b9823cc2de6170b0be5828ac1a561eeb06f58362c15e6171310f88212418922409041482da4132a0ad306c282e8a63131f1b064d826ec3f7638609b44c3794198632889d44c5fb464e20e929944c5fb42df208cb0665835cc2ee61f6b06f587eac10463f098b898bc263eba0e9c9b84c5fb41d261f5d07518f42414a5230985c887ca27a130de506618208c2df21f6b1484c35cc119531098bf683a4c1d160d8b05c5835cc11e616f30fb5837ac10d6091b1d384d0261b720cb89204c20041ce21781061a82a841ce93ff1917887d0c57e137f185b18294a4fe30df104144efc63ec60b1295f8c3a4c2e16088b0545835cc11e616f3060d833ac103636f090f8c23241432081904144dbc6104626f1858985c4c1ac632f186698294a45e317ed0b858a0c42fda0a8b12d885bcc3eba081b0b894fdc611920e93055483aa4132a0de5052983a8c67c13d718bf683a4c12e61f730579835cc11e616f30fb5837ac1c360c6b1d38c5c4c1d3a32718fae83a8c10460cc305294d1c61992099306c382e1c3e360c9b0bed834ec1b4e1f4710a08d80413da09ad075687ca452421f5292d8c5fb41d26170b044582a2c1ae608f30b7985eac18360ceb040d83a74104617130661892c61d460a529c58c23cc10d528b18ff68b2843d8637d09f98c7fb4107a0a3d041949cc618020dc304c683acc14c2082d043a4b4c610021f7304a58e4c65c4217809498c20e43d8931318526898c242630993075685f4c181936318bd583a724c632cc112e089f0464631ff30705835cc2de617ab060d85bac72412831874e8c0c61ae617aa9018c208c7fa326110bf54bf463ec60e9c9be8c31f41d6527d186988222c57a308f306054cf461ae60dea91e8c264c2f863ca096e8c310c106535d1871a836d42ee939d184a587ce253a30b5b11f08266c1d5a2ed1866382fb26da30c0119a8826b452c20bed074d87d1c198e0a9b04ed8326c1336093b05ad831a42ee208c104b0822c43f42174899a8c300419923e5104b085d8411820a9b1f4883a6c10761f289f28c332450a2324106f685d242e8e0cc70f8d8266c2fb60b5b0f9482ba41161285186648264c5b221f290bed828ec3e360b9b0ba38219c47230bed07568a8425b230cc906f487ba41162174906ad886461d3609da9f48c264c2e360a9b0f8d83a6c2e8e17a71ab08a582792309930bed828ec3e360b9b0bfd85d1c10ce0cd505f6837b41d5a3f609d88c332417d22f61066a83ab4140e0bed05cd82b1a722309751488c33ac11e6172a9088c25b42fd13e11874e8320c1245361184a58984611e60cea9d08cce043e512a11873687d4a64230cc904c9820ec100e08c70bd38a5843e520ded05f4835b419aa37e18fe987d4a4fc3097905f68af866c421fba99f0c220c3da523e186648264c1cb60b5b0f8d8266c2fb60da7066387ca43ea60d6d06f649b8612ea1f391570c22ac2de60b4a9170c30043fda09d505ea82b7c135a0bed12d085fd241c30c9b05c34fd8615661f5297b0c332413260d6d05f487d4c19aa0da71eb0c7c6c2ff52d61874d8231a6ac30ded07568e5861ada1f5294b0c231c2f4e21619b0082fb27cc31fed04e382a9c16ba3a618449836f4152532618bdd889863e360a7a9e30c33241ab6083b1880832c270c309b9053c4a186100208c90bc0820a411420c19069849e86100208c906f082f841c6123a187498de04404209229ad0cde0414a525a19b1082e1a734317730665833e263430979061e829e27d43086b1750c23cc1c3536a19b10824ea4d4308d51b0085bb465430da71150c7c6c2e8d3ca184e98390a59430e6d0f618263249430d731c50c292c3e7128a18bf683a4c12e62b2112e04bc862fda0e9307458b30456430d7306018280c41013d218ff6837743fba0a929290c379419f139219bc08e882524309150bf44c4861002340104644f8863ef21f389710c5b643e713621864d87d1a4c43171b04604e8862fda0e931a108280c7f823f8105294d0862fda0e9306118388c1806202185d98294a7f8317ed07498280c5a8127c18400823246582178105a8834c46c820e190414497062fda0e9304b987dcc15e60d73047985bcc3ed60e1b06358ed02658308c91d208f3066c8208289660c5fb41d260e8b06c582e2c1ae608f30b7987dac10d6091b1da0cde0414a60bb31fc08388c5a831f43074e4d50612da1f2892a0c2cc42d8208b894a0c25b4135a1f2890a0c33241a320b190f944d90618321f5106984e9061c32091105984c9062db609db0f8d83a6c1b4e08c71c20cd8041bd92841846483a4c2f920a529fc0c2ecc110609229bc0c36cc19860e229dc0c20d41ae92b818bb9823aa67031f1b0bed48e061d3a1781063585bcc15e525818bd482fb2730317a71b0089a0263030c01054d8276c11820b090ba449a061ab6083b04638ca061d620ab10664837b417da0de90fd487ca2510308150f944c2063e36171a9040c7dac18453f01851285bf41171370186328371413293b01860082a6c13b617490fa482c246a0308f1046049406140a08f89c80c20ec1562310185e887ca242031f290b68823025c030e0505dc4d806600209929300c30041536177b067d82304150a08f10bc24d0062f0208290fb9823cc1b1530018439829cc3ea5) (ReplayFast.packedGroup 6 0x9490fb88a20447d12535851c87ed41cc12935908887ca2626b0c01066483ac41cb6095b05ad87c6c1936099b0b8d85f6c1a760da7049d8301c198e08c11b008ef543e5208150484887a277ab0cc904c985dc473aa086906d683354182a1f529ceac264c18d209ed0fb28a8427dab0dad0fa94bb56100217ed0b6a87b5419be09af06e68360c109a0eab1f6c8248a71ab172d059f4a35652aa08c8986ac300419920da70bd38219c3e360e9b05cd85b6c15360a3b046087ca411e2090905a44a5561c320c1904144855619923b01074d820ec118e17a70f948d80412da0dec9e2ac33242e360a9b0f8d83a6c1cb63900982ac3ab43ea52055992085d227f2b17ed07498300c140608229dcac9a642f012b9585a682a7a672b3911049148e561c9a08f305554b6561182171b0f8d87e6c15c1299584cd8331a632b09ad14e8486565fca09190b8a888542e2e32949d4ac2fb465421f52994ac5fb443e20e8b06c582e2c1ae608f30b7987dac1bd6086b048d82c4c2e263315060e8ea22662b17ed07498945418060cd31bf849456104616df1fe04a4561cda0dec988ac332413260815060a87ca43ea60a3b05cd8219a642b1f1b06d348856100217ed054c83a642dce08811b74887c4158639a104c54bf96100217ed1ef2834041102091d0b8e89c127bcb17ed07498999446ca38e516328280c1c060c1d068e8208c6a8a1f6b0675835cc11e6088b0424831241ce23b849c72c200411920be10bf083a5c1c0217011f3c89c143e86203115b448d96100208c90bf683a4c18062c6505f085f841c0217011f3c883a44e092665840085fb416020c81070e82c7448092c6584008ffc410920c491a52839c47cf235450fa18d9a42f020ca1055085c8456b20d6311528c6941ae608cb1b5282be2634b0e9306f585c4c19a63d789b52c3a4c2e960c1b065c8ca9613060a529152c208c19d608f316984d29610020e931b628f894424a3e051a4c8294c4b0a0ea3110282b04138220450ba585eac19723fc1063c8208c624b2b810fa548496448a08c89f12c3a4c607238250b69836e46812174b06b98272c1bd60e6506c285c4a704b08c90bf683a4c7c0a2cc506b983a2c2e9608cb0bd582c6c10520cb9074e8ff0413ca0d690bb48260c3df20a53065e82cca6d8b2a4510628f814598a0d731dc28220c4a892cc5874985f2c1bd609950b898379465e120c58bf683a4c2da6254506b987bac1bd6171306c287d7417452d458b9085e026a8b32851d7c49516119217ed074983a2c18363b8504148294c103a0d691b444a91611923c451122ca4644fe13c4587498f81469320a5312c283a8c770a204586b985f2c5f52099504f28df62770b08c907458232c2f5608291fe0827947d5125858b89837ac17d617eb06b985dcc11e60e8b068d820ac69d209949942c20042fda0e930440832046e0a0c0305018208c19d608f304458da626e0b3ff11b4c49c162f9e24049d82c896418912b0584798c412660b1f7b047d87c6c193617db06d387fec42823de89882c252c11712105841987d4a7c0b08c9060d8246c1ae616f30be582e2c56f12205874982b4c134630f905b849016100208c90bf683a4c4df20e8105f085f841d2e16c9074e8ffc46d1217ab0435831241ae608f30485837ac1c36171305298268c16e126f98b6f8ebe6100217ed074985e0412e63d7106b98300c140628f98fb58208a61f308c904858342c1ae61773074587f2c56f3082904f28265246f30b6305894f5e62e161eeb0624825c41745397984008a2842f01317985a687d7a42f31f4d05b34f9e62fda081d060e828741c3a091d116c88bc47ae2084906248cae42fe20801046485e0417c217e10b648da246b720da31b8482dc418360d7304854d6e61d26171306f582fac1ae61773060d8342c14a60883191c8356416e132b98bf683a4c15ba08dd1fac85c4c1bd60beb0bf5835cc2ee608f3060d8342c1b560d1b0415833ac7ee2082306618294c7bb216f512ec82dc24273171b054d87c6c1d3617470bd38e102547333a905294c8e62e2609dd05f585dcc14d534398b7985baa48731fff0fa685d343e7d30398bf687d7415063b1897ecc35cc653137d984648c42410513bd984268320c67b30d7514888248a7bb31fff05b882ab44bb30c650f694e7661d260cc31fe0887667d420a529f6cc35cc3ed52ed986f58206c1ae616f3074582a2c41b122d984008232413020db105d885f2411ee1ef71a344836643e20c489facc5fb415ba08dd13acc5c4c76b33fd104914ad6616260ebd06f5835cc1cd52d59840a886626ab30c0114b083a6c153608c104c883ac41cb60b5b0f8d8266c1b4e0cc710b04896619160cf306a5822e268b3089b064d8336a70b30ab1075882f444611205986008332417220991160c820543e5217db041d87c6c1d360e5b054d82ac4533309d104604c666153608c090ccc332418520889160c4da662fe20848934cc2d6411713a9986b985c2a55330d7105d14ca66149608b8914cc200411420ea1047c4d2661bca0cc3041187dac15d60d73067983a2c185621f104ca4ec662e260cb906f5835cc2e953d198f94833547ac217da928cc268c14a5391990708256a52330e93074582e2c1ae616f30fb5837ac123608230b898330c15a60a52960cc3004199223e90f8d8396c1d620ab104c882f4413a21f290460820ec1d360a9a91f4ce7a419913de99b00833525bd308ab0b7982d2c117139e98bed834ec3e5221e984b682f442fd12ee984d6831a26dd31715040c887c4131617730bf98332c19a225009a74c232413ca0b15041483aa43da520e98fa18ada41bd60d73046587b6415f12b698bf683a4c16261713065e8358c15f208cb0665835cc2ee62fa9050d8cbc26cd30e9304b987dcc1ae608f306f58bea41c3626f09a34cffc43f11246990f88212270d30a5306b182cca60d30b6904ca481a62f021ef104144bea62fda1f6b06f58208c167a0b1299d4c35cc183523a9874987dac19d60d7304798306c2fd60a5306b182c4a7d53)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x94b06a5835cc11e60cf3060d833ac3fd60e23049185c4c16260a3319784c50e2ec60a5290a1c5dc418d20e11042887e441b9e1f8f0fd28b8041b061f4b15c08248a48871f4d06ab4e10e1802099306968f974118217710fa48a5742db6324106d687c6c14da357496c1c33241ab6083b1eda4e60e1cda0eb294c1c5dcc1c9531838600831843f421ff89741c20ac1329368386008332415620eb10f68837447e693c83860082ac41d621fa106108230251070a53066189482410728d505984fc0e1d261f51060c823e411960ccb06b985dcc13e61ff30fb58286c126209231bc08294c13060e8306484d80e16b6299505f64e80e18021f4d055883ac413a20a9104604d00e1d260e8b05c5835cc2de61f6b048d8248c6f021f0305298260c1d061f8f06e78294412f135fd860085d243e920e091a804c7f6173e2e0c90fec2cf41d393efd8400837ac2fd61feb06b9823cc19e626bc917ec20043ed60ceb0b75835cc11e616f304b983a2c2e560e0b115e4ddf63e420d3093bec302c76fb28d506984adf6167e337d840087ffc677a0ad7046b8335c104a0ce3125e837ac2fd61feb06b9823cc19e609730b6583aac175617ab060d833ac3e5617810604832d42f9a3f8d0bc6821b43dca09d905a24cef6149a09ef041282e7c7d7a24bd05898247c12c6090905624faf61bd617eb15e687faa4d7b097307458302c3e5622bd8bc08a354597b09750450834c2497b17c5067182c4a517b0ab10bfc882f644c20e5a9f9ec2644101a3919075849cf618c61f849d9ec398c7cc12b3d86648c8441d3609db0ba487ba42dd2393d86f683354158e0b9b05034f8f6180e099b05ad4d8f62dd20cd4931ec7fb411ea223d06ee82d72447b1fed0bba82ef411e9343d8ff585c4a487b0c01066485f0c7dba0a21049087d242db61edb0f8d8326c2fb609bb049d87eec184e1f2904dc831a4135a0a4304bc4fb7618020cc91c6e87ca42fb60c3b0f8d8266c2db617bb05dd885743e9138dd8fc885dc43e9216db18c487b6a5ebb0cc90b8d82a6c3e360e9b0b6d85d1c10761f49109682fb24abb0c3d05214e5761d220eb094aec7d244322296090aec308470c13e5d86648264c15362139074d829b4107617a714b08fb543e51345d874987ce41496094b06a58a6741ae608f30679837942f560c1b067587fac14a6171307518334c7f82082294cec292c12960d4b06b9823cc19e6174b046585eac18360ceb0ff5832e419f217131d448ff02513b080f0f828255a413b08c90749832942f660994938ec85344a993b1d96768a352563b16db0f6d87c6c19360b7b047d89476150a17849c8ec98441245291d8b6d8276c17b61f1b074d82e6c2d8e0da704638269c6399221d84008232412e60e8b120ecf8342f01381d8ff98302c1c160d73047985bcc2f560c1b04a585bac68ea23ed8bf68953411723c0d07118e7b63e720cdd18f6c7cf41d3921ed844382a1c1d0e1f1b074d8266c2d8e0da7046383a9c63992ced87458362c1ae608f30525821ac4a9a08b89fb6c2b4419520a309bb6c5d0c1d39276d870d8d1d276db08c904f987fcc2f960a3104ca826a41921256d8b618220c1045296d9d148388a62db17ed04b987dcc15e60d73047985bcc14961f6b070d831ac117234751236c3a7419ba09229436c20042fda29ad059882c442f0227ad84b987dcc15e60d73047985bcc3ed60e1b06358d1d47c2129ad8bf687fcc781a0d7306418d8c26d5b08010bf683a4c3e3a0c0305018308c3ed60ceb0b75835cc11e616f304b98252c1c16372d92a085e024e5b0a5906888bfd41171332d8ff68366c7c5a0b9b06fe827f41b8e0b5c9496c3a2c1051312d8fac85e12425b17a90f944f8b62e360a9b109c87c6c1d3608a70bd38dad452c13c2d84ab85c14181d342d84b987dcc1ae608f30b858362c48d13fcd861b85c143edd37cd94848292a4f9b170b18188c332579b0d730479833cc2f560c1b067587cac7f1939cd875085e02539b0be314984c7363fda0b2d05f6837b46d6a26cd84fe837f416b92acd84648c334431a3ccd87458362c1ae608f3052587dcc769930cd8b858322c1ae60cf304b989d361a963b4d8f9c820042fda1ed917108b536772a0e9c9aa6c2a0c1d39254d8bf685df441e9294d8b79831ac1d39214d8b79831aa7c9b0e930bd5821ac1ae608f30fb58386c6f0232a511d04b1365c4208b91226c29642f01384d8bf683a4c18060a0305114fe362fda290d1a3a835d412ea0923046e8e432471b0cdd074e4f63619aa17fb060387c6c133638b505ad83ac2431b082910f8837c41091368d9b50831a24d1b0cb50bc04ea362ee609ab05e64ca3611920e8b0755820a41ad208e905e64e23611ba173d074e4c2361a9a0d3e9046c23241d262f2104148d9043fe60e0b1e06835cc2de60983060d85bac6b41390d845a83a72521b17ed047e82df41d393e0d86a8820a25c1b0e770b8b82dbc4c620bd69506c5f3c2dbe39d905b74f0363fe60e0b06b985bcc183616eb1fba4c0363f4608329006c35cc1d153ff58636832225feb094b15e882cc24feb0d730ff982cc257eb3ed907454cfd63e36174710fa4f7d61326171b054d87c6c1d360c670bd38841243eb0c6d0f764fbd62fda0d83044882cc43fe60e0b06b985bcc2f560c1b0b758d1d414460923069e883d619fa0e9c9fbacd1d412452f75874d85e9a6eeb099314b082fb41d3617471f3087c6c3f46357586d387d4a4aeb17a70fa98231c52293175860087fb41b321f990bc24d9d6199209930f94837a41ada08b10fa983ab41ca134758749836cc40413875860d8386c1ae608f305258b4c414b208b893dac7c6c3f0e0c8c95dac7bc42f0133b5844985d1410893db58f9483744156135b58be182e1c184e2cb494dace6042eea0e9b05434fad6432a096e975ac8e441bd936b584c982a4c19260dd30f9987d4a456b1f4910c88e602596b0e4305fa4d2d66e6a0cc8925acf154118138b58600833242e3617db1f9ac230415221f289b9ac396c1ab61f1b074d85f6c13b6) (ReplayFast.packedGroup 6 0x3e9b840085fb42f66092319ca8cf643ed60d7304b985eac116a0e9d041a89a32513717ed0441823743eba0d7519758986a4e370e9305298b34c1466082505d18384a5a370d73047987dac1c362c1a948dc5dcc11e609eb0bf58384c6b2620ea930dc34ac2e560d7304798306c19d62c1b9a3a8388a68370ceb047985fac77e1281b91d48bfca60370e9d16698908c2f552feb8bf683a4c14a62b2306b985eac61c60e9d0b898ff447f0125eb8bf68306c1c360d73047987dac1bd6086b1f848248a75d7268110c885d2265d70e93069587cac1ae60cf3060d87fac14a60a330709483ae19a60ba29fb5c5fb41aea388d04ba49dae2fda1ff30515834ac16620d75046e87bd41869256b8400835d46cd61ec113fa85eaa7cd70e9d05a18294a6cd708010bf6835d412ea3b810f6083a741662173d07058d0e41c45286b9d958deac1ae60e8b146a8ceaa6f570d2b0fb58ac8c77022ff299d5c5fb41d2617ab1955835d42e561f2b0479833cc19d61feb071182c4c2e260a33059e8c38a655708010bf68fd643d820e9d05988302c1c1608f30b7985cac2dd609750b9e8388a765717ed07498fbf445fa171304918388c19a61f5d16694a4ae1ae608f30bd58306c19d62fcb0711498ae3fda0993068185c0c17f1222b8ffe839f2785717ed060d8386c1ae608f30fb5821ac7c21202b874e82d0c1c452fcb8bf683a4c1186174305298fe041d3923cb8f9c8d54c5b970dd9074e4d72e1bda27b50ba34e72e3fda3ccb04c94c72e199208a71a658e8425d971fed04c982a4c11260dbd065187ccc18253ccb84518328c112534cb866482a9c134e0e9b05cd8231c17b60ded0f7485d224e9709930b7185ccc12721ff891a5ce82c14a53d4b860085d6c2db617bb0fa48f92c1cf2092105784f92e18020c2105784d92e18020cc90b8d85f6c11821f29070485d2413b60e9b04038231c19aa0be906f64fe2e199217bb0fdd87c6c193617db0f6d87fec3e52363d0ba44d62e19920b651345825e43f760c9b0f6d87d1c6d1725810fa449a2e19920da90fd487d2417da2d6104ed4b22e18020ab11cae8230415e21fa106a44822e15d21f289f85c33241b5224529b85c23241d260a750695835cc1d160eab060d820a414a60809057185f3262170c0105588e57453312e0b8f8d8396c7905260b982a827b274170e8304914a82e199222b50ba482ea47906340b84c982d6c47c2099b0fe98bb424017171b0bed884025fe72cd307114dfce2fda0e93059185c8c1a2617b31dac4f7ce4f860cd51ec68301c3da2099b1b294c7ce3fda17bd049c4fbce2e8e308114d94dbce1936089a9379c398c11253af3872d8ce04746532f386d38219c3e360b9b072d85d1c147632809479c8a8414f530f386b9823cc2f560ceb1bb9c248c1c460c831bb64adce2fda3ab311b9cd5cc2fd93d738bf68868c6ae71f7d06be83a7272e73ce3071b4a5ce1b4e17a7043387c6c1d360b9b072d82a6c147636829939c30043fda09930be882ac41cb60b5b0f8d8266c14f609870fc38369c12ce0c0706638d804456523b3862c82e0a7b670801176c8212460460d7115da4a6ce2e8e0cc70f8d8266c2fb60b5b1b4149ace2e8e0bec9d59c5c4c16260da317e848ace3ea634b305ea8b0ca69670cc904c987d4c1cda0e1506e18b0cc13da37a3066a87fe4516231d31f89833d43e8a0869160c494ce59a6383306b987dac1bd608230b8987c0c154624329d19c332413260dad0fe989f0c3e512c3387368370c1d1924338fb28ea8a706708c90bf683a4c13260e8b0bd58306c16360829074e8294c17ca0c3306b182ccc3ea617ad06d6827b263a70c010ff682e642f320a4f0be882ac4417a0bf89969c356c5b060b9107584b34e2fda0e931da98294c18360e1b06b9823cc1bd6086b10fe82c4a76a717ed074982d0c14660e9d12c982c4a6aa70d59045c4954e1d2617ab060d8d58a62a70cc713298266c13a2365385ad82ac24ca71747066387c6c13360b5b055883ac417a238b49229c5ea46c060eb09429c8e4c161220589029c358c14a53f9387588c4d41cb60b0904e887c6c2f36253491c9c300413220b91125a4d64e104a0b1292c9ccf442f55399391c68208a53270c01115a8e6041d3631810fc08308462693a9386648369c2f4e08670f8d83a6c17360e5b054d828ec15623a0318804fc4e2fa20993130982ac418da0e5b05ad87c6c13361f8706d38259c198e098d1b0087d4c1bda1fcd070a83aca4c2709930be882ac41cb61f1b05938369c12ce08131b0087d4c1c2a39829009c23243ffe086d04b4833a413293be38464839a460d133e38bf682a2c57e216f3059e8206c162539e38bf683a4c2e16088b0545835cc11e616f30bd5833ac1036346305894f38e100208c906d882ec42f1138e3854187ee251c72b0506754c38e2fda0e930bd58306c6345376387498292c1a960d73067985eac18361feb1ab1c868c14a5256386f688a842fb5296387498292c1a960d7306798306c3fd6171315d182c4a64c7171305898a18c14a6346385198358c5e1208229431c5fb41d260cd30751887f4104537a384c98369c12ce35c295d1c268c628533a38bf683a4c1b160b8b047985bcc10d6091b18d1c92c41d3921a38bf685c4c16260da306b183a7275470dad04194aa8e7c460dce9951c5dec3df60c8506624b28e3e3617fb066a4928e742217fa9c51c3a4c1d160b8b06b985bcc3ed60deb048d898a41c452b239b6183a4a66470e930b6982b4c4eb12d2385898ff441c45252386648f2443e520a151d888e4f27c470e9316118360c14ca09230fb5835cc11960c1b14414b08e1b0638229a11c306c48473ed907114e08e124631250bdc4c08e11920deb176c835cc12e2292c93e1c28541ba20cd51f1e82ac2478709950589838cc2fc935c3875987d4a4b8717db051d87c6c1736174704338bb0e5d6a09929b61c7dac1bd60923066985c4a65871f6b049148b0e2f4e3cc39f6a8a582598708c90672836547e06340304144c30e10d20cd49061c3a4c1496))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd4d05a68a63c112a0825067787cdc2dde17e71f6d4a63e651e0b9f1d878ba9c1cee280704698af6c4f4e25fa9947c200411923b0f1f878823c17621fb10be4824046e75208f85cf8af6a7e1f16ef069f8368c190627589d87c341417ad2b0f95ed82cfa661f0c010ff68264c758e2f5d05f68a58455760cd5046085d1c3e8e0e9b1f1387c6c19360adb068382a1c138e0d270f938c6042e9209bb053d837ec130e1f8706d387eec170e0a67174387e8414c22b571e7b8e3dc2eba0b5d05318b2841a2a1f5304e182fe4151a0eb916e8833d279ef08950be28eeec3fde30069c7bc2e7c3fda0905196b839dc57b6099d12eb8a01c1c2e0813075c8b95a7aef08010600823241d260b8d1d638bd7417da29611f8583354118217470fa38331c1d360ce51f1387c6c1936099b068382a1c138e0bc70fe38349c3e4e31810ba485f6c13760a7b06fd87e1c1b4e0a6705ad85bc42e120c610fd0829847e6e2b5716eb85f1419c624bd06f5835cc2d960d45075285ec4120a2d369f9bc7fb42eba0b5d15ab85f0c59420d150ff18270c44552d3795ab8a4dc1c2e0a4d05b34a4de119217ed07498b75c2f8a0ce3125e837ac2fd60d73047983a2c159616cb075585eac1836082b041483514168a0e9d044282af42f9a09690fd68f75e6e020a5296ebc287c149a38fa92ebc7fb46342099304dc827e41c2a0a8d0fa9833d47e621f8306064cb5e2fda1fed04c982d7414c6093d165083a743ea617ab0469890cc1ae62cd30f818a3e256af1fed04c985dd43eea21670bee834d41d7209b9070a8b66a42af1f4d1f854f95e400e1f52972bc30043fda0e930be18c79c63963211074d82a6c3eb609db0bbd87bec150e09c70fe387d242e9216f1104b831042f3a0c5d124b8af6c7c8e0bfd04e7828941bd617eb0fba8ba9c1ae608f3059a8364c66460eab05d5820ac402617cc924bc224c612e0b8505784c25e567a30c6904bc3004199237e706ca8a82c782e1f291303829a46bfa1ee9054282bc41bda0cc1061087d1c56fa0c9b051287eec13f62ea71c938234c11c93c1784c985f6c14761f1b05cd85d1c10ce0ded05f6839b46fc137e786648264c567a1f290bed828ec3e360b9b0ba38219c1bda0e6d1fd34c79e18020cc9061489a2c498e3ac717ae833547c4e1f490ba485dc43ee217a905f68a5842e8e1f47074d87c6c19360a8704e3829ec1bf61f870fdd8c99c11820a610fd08af6c167e21678ff685dd43eea17dd05ae8b284137a37269933c30043fda0d9904a7829e43f8a084f062c8830c7e01206785a682cfa7f4f1f530469828945d4d27a7874d82d341a9a0d3f1cd382c4c5d4e17eb07418e472734f17c504128c01c760216ee9f53c330456f92ea7940d8f6ea6d4f17fd064949a9e199209930f76821a42f520dad066a8f61c1cc61f530fac830544a3920a78bab8360c1bad2f27946a895aa6e4f0c0105848318417f20d149993c30042e3608db046082c245f0e0d149c93c30041a420921131e839e27c4f09930b6d8276c64821f1b074d82acc1b4e3cc29e13c300419921fed04c987d242e9217710fb885ea411820bed14b082c242e8e0e9b0f8d82b6c1a4e0aa710dd85f6c14f60dfb06498b91c137a2f87072983452758f0cc904038281c1d360b9b04ed82b1c6d1524c7866482ea410d2295c9863c332413261f2918e585f6c792208930f8d82d1c2e8e0bed06e982eb26a8f0cc91c4383a6c4bf617a9194387d227c8f0a2505894b91e3fda2a470449826741cc52a478664886ec76f60e9b0fa485ea44bf5244786008c60411820d15063087e844c552f87860087d242e92397b157d8ba1c3f420bf89ec3c33243db609db064d83a6c3f7608c704bc87ea43dd92e878600831841d1126878b8d85f6c6bfa1f289943c7b6c17b60c9b05cd8249c134e26f29c43c349c154e26f29843c3004199217fb0ffd8201c3e360c9b074d85c6c2fb6092704ed82a9c3e92174904498ebec11820e090f9487dc41cc526078fa48881c2e912a079afe87dc43e5122078664895ec63012c07859e832f41c4638079b0887ce2500f1f6319ed4c01e57b60a1e9003c36b4169a296097fdc20043e721fc5059885ce41a6216c1110e85c442eb135fb851287ce24bf7099304038231c2f4e0cd51fb087bb25df7080106ba8370411713afb84788398a55f70c01066487ca41d121771066d8dbcc118138fb8600833243f420e09058487ca419ae0da90f984edee3fda16db05ed87c6c173616c704d38daea4af709091bdd4e5ee18020cc90b848feea42f70b4d173d4f9ee3fa60bac973dc3324523a39ba933dc7fb42e360d9b0f8d82e6c114e0dc713668324a48f70ccd1cc04e1ee154e21bb04fe8324a40f70ae50f7c4feee11820d091bddc5dc43e5127bb9e6d83912777717c50412832dc76021f369eddcfcec1d252dbb8fb182d8c63b525bb8b848230273771f4914b085ea4642121bb8ff68271c154e36bb85ae8324c17ba0892955dc31b4797532bb85308230245771f1b0b6d4f2ee4ac60cc90636881542e120d091c2187ca241770d4d063b4fcee63b60d931ded4dcee427631db11bc83a4c1bd617eb06b9823cc1d560ceb0711824cc14660bcc909dc5fb41d26081d140d89f6c1d060cd30b8982fac2fd61feb0bb9823cc19e60e2b067587cac1c460c350b9e829d24fb7341b04914ef6e603617ec95edc5c5c7db533db8bf683a742f560d730fb58388c144a2b2316694c76e4bd62fea90edc386c14a53edb873f8cb6a5db70801146a88bf43d820b30956dc92f41a3d32db8bd988b6e69b63e9a9e6dc5b9410512cdb98a982fb269b717ed144d8916c46b60e9d0bd5835cc3ed61eeb06f58388c4e360a25159148d6e2fda0e931f2d8986c1c4609750475833ac117a291a9f2dc5fb41d26173d059e82d0c12ea0a530f958334c19e61feb07094916e18360e1b06b9823cc1a561f6b04358de6e7ed60e2293cdc25cc3ee60d73047987dac4eda092296cdc7d4c14c62dd092cdc7d3462a60dec94cdc25cc5a361f7290cdce43412e9) (ReplayFast.packedGroup 6 0x9bb053d82dec15f60dfb04c387e1c2d8e0da7049d823ec184e0a6704038231c134e0cd51f1382e349a4249a10fa9836b49e421eed063482d742f5a08510fc8942041d721fa3100383214121a0e0d359090c842de27a41355085c8c3e4608530bcb87bdcc5820abea4d0c7fb413260e531d0f85b8c15660cb3070a897ec192609ad05de833d43e9a083106c65aa863fda09930be187d4c1b5a1eed063485eb410a238b50fc883ae49e420b5d04a18c034400e0c850486838341cfe6b21219085bc4f4825720a790c5e8c7a420832ab90c2e7c121a0e0d359087f945c196b218ff68345417f20a7d18f98324a86431fed05f18324c2f7a16c4a690c2004180217ed04c98326415320e990ba7838bc2e5e56210fa9836b418d2214305108393cec431fa30622558863fda099307298e87c1c2a25fb04ce890f4189e09ad155187e3af8430cc904c989fbc171a279f36e08394c743e16e318438d51c19aa1f71060a838543e9216db0f6d8276c3e360c9b074d826ec16f61f3b0fdd823ec184e25fb04dc82a143f5209ad17178c4b2db832d5f049e892fc2de279c122e0c5cbc6c7d79c1840082324ed820e810fe483a5c2f2e7ec0a0e0c2d341c2d7ec1b760835341a2d6ec194d689e8442f176c18bf683a4cae820c9d0b9187c8c10a61ef7316094b06169a0abeb160c35343e9a1fbf061b8200481820d7504ba87f54196a22fd0bc08c48412460973060c835cc4ed540c1869585cac1ae608f307458ca344ef957418600833241326724118c082f8c16120e9b0460836ec10f60807046385e9c2e36267b066a87d4c3e361fe506d685b6c2e7609b90f7687d242f5a1f7106d4835343e9a08d9053c839fc63fa7a41976a87d7ab48309d706b788234175d72418bf683a4cf2022faf046992e043e3a0c53047b830747f2a0d1f06f787dac11d60ceb0b75837141ae61773047985bcc1d161f8b04a58382cf7021f4d0feb5ee0651aa2ffb04ec8dab297030e7729c05ce06169a1fb6a9c0c23241d2648810652826942e3e1fef067783714cd022fff05908aefc572a08010bf683534133e329906b9825cc2f561781074e87f5477b1668186008332413261709046085c6c3e3616db0b9d85eec114e1f49046c942041b5209d306a6835e4133e0aaf062c8b08a91034f01167f8207aa1033a610ff6582062e120c6d046087bb44542171aa780d9404180263010590823045ffe171b0f8d8bebc2e8e0dad10fa58c061802560106f185c246a8e08c106d68cfd42e35650185e287f1411dd790184c987dc43e9216db0f6d87c6c19360b7b06d3823ec150a1f530fd182112ac037c01250096804169a0a1ead00caafc3e9a0cd6a500c2164577e08ef0fb88ac743e917c019dbf87d243ee244010fa68eafc577e09eea200c2d342dde2bbf184683a4c78560a5305718bf6477fd3fff8fa68275a5fff0c0104608d1641d113bff846483a2c2d9625ff0414827642dca0b4492ffc23241d260e8b049583aac18360b1b04148294c2dca1fad059985f3411860eb4967fc20042fda0ad50b6a8c5e41d260a751b85834ac4c360933151c4edfe10020c010bf68264c2db609db05ed87c6c1d360b9b0b8d82c9c1b4e0d5b04638269c11821f530590836b4400e1eed0bd68bb2c141a3a0306a687e8c4f7e0ad50b6a8de7a4f7f09ef16df8aefe100217ed06ac8256447012dbf87498eafc1a7e3c2b052982b8c65320d73049583aac1d6a17cc9d5fc2f5c557f080118b68b3b41172178115708bc9a497f0c0104c985d242db609db0f8d83a6c2e36179b06fd8369c100e08c7046087d4c19aa0dad0f7687ed4121a0e61129a830e41a29363f840085fb41d260993064c82a641d3209990b73834dc2e9e0e2f06808f37c1a9e375f0b7885d242db609db0f8d83a6c1b4e08070fa98335411a60ce505e282ce41496094b06b9823cc2d960c1b06758a5b412893cdf98c083a6c1b76087b0403833543fca09b906278b30c4885375f846482f1416720a4b06b983a2c2d9627ba96afc30043fda17c305ae85b1c3d8e09c706e387c6c19360e9b05cd85b6c2f8e08a70b93820ec1b361f490ba4885ec60bf397b046082c24182636a69bcfcdc2c3ebd279f8ff682674743e25af0bd1836b4523e0cd5184f8224c76f621bb045385d241d361f1b041d836ec12f60bfb04638399c3dda2433070687e0c1d723326984fca9bc7a4208331efa8319c14ce0e670f8d8326c1d3617db059387b6c4c0e266f0fa44a47e3ff60807064d83a6c14ce0aa71e90890ca743f0cc904c98394c548e08b30f9983354100e0a07074d82e6c13b60ac70fa485ea43dd927ef8600833243fda099313458eb1c5eba0cd504608f89c3e9217490fb885ea43f420b090b848a58417da0e9b0ba387d1c117609c7069387c9c3e360c9b04dd829ec1bf61fbb11b782674437608b3060948dbe3fda099305ae8f98411b23b3d04e9835e41ca60eb91b9387ef4784d266f8ba48e5ec18252a6f86008229c134e1f1b05cd85c6c164e0bdb046085d242e120b0906094bebe3fda09930fa9896bc1b4e17a704ce87c6c1d360e271d9e496be180209930fa98369c174e17a70f8d8326c1d3616db0b9382a6c630221bb0ba4896ec182524af84228ced4150928af952787d242db61edb04ed87c6c19360e9b04dd8369c12761fbb040383354144a212e9c97c360c12463125043c484be2f9e222f1d274b8be3fda09930be1825e414f20bd312ae488be7c4e0b8d048285b7c2fda0e9310e782c8c10a617970f7b8dfcc2e261f0306f585fac1ae608f307458302c639e0d8306a687efa639f34cf04374873e173e2ece9f67cde6c12452ecf873b8af6c40cd26cf866487fb42f860dad0fd48833c4aba0a789a67c833c18d20e1106c88820c186d20cf86648264c1b5a1fa90fa9825e41c2a09b899a7c2d34117d234f8bf683a4c2f560c1b058d8e1a41d39294f86f585fac1ae608f30745820ac51aa09949d27c7ffc14fd2a4f866487ffc2ee21f710bd4836a414fe17cf073f835fc2dbe3d7710ab82834661e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f4d06f6884e4198e08c104cd8308416b608b0b5a4c31bc160a0caeb9a4c252c8c615349950383322c6931f4d1d4950d261c1629ad0b7982d0c2dd60e22baa4c264c760221550fb883a6c52ba17a71f6a5252610021f391bbe87f62c29309930fa68c54c75263df31bf082fb2ec9317ed07458362c1ae608f30fb5821ac40554a498400823242e2a0be504148378417c20930b624c24641b114c498fec87ce2e8930a952dc45512617120c950fc4511261992618904c9561262f6a08c0b424d5c2415254849a9c49c1261992291d10f6976243e921749074d820ec118e296106f685ea43dd21f28adc4c3a5468ea0c1b1d4c8e5caa7130c0105b08238411817d89874d97626138e0aa7284453626199209930b638271c3e360e9b0ba3820ec2f4e296106f698626135a0ead1cb087ca2bd1309d90bc05ba261d260c53074b823dc7f2a2bf510f85ea262f663f94ad44c26b46ee96a8986008ccb4e5130d610fb082302c51308010bf687fc41092170b0645835cc19e609730bd58352c3e7209d906ec8b532e1130bd9074e542263fda57091c3d82a4c3eea08f5063e828f416b95709936687fb2ce131fed04c982f8c13c66b0985ae85e8c3ea57309846482a7c3f6e0e1704145f426125a0c8eae84c246410916d09a378997c4171a3211074d82a6c3eb609db0bbd87bec3e9217490bd997824120a5a08af04c33241b2a16e925f887ca4149a0c4d1e48834fab4130cc9290483354567a24a2a904ca82c19926fd1240487b3c117e1f5f055f87edc1c2e3c170f948981c14d24ef0a404c3324149a1fd7061b85b5c16ce0a5706ab8f05c3e52260705348d7f4150a0af106608cdf297e30cc906ca85ba43e5217db1e4887c6c1cb63c833af8c275c109a0dd6b2f8c39dc1afe17cf04829fbc2d3e30e930b8982c4c56e609a305b188762fde30b9f37e885b7c561d4ef19afe82a147d4e0af0b378c5d7416b946f1873b953c2f5e30cc90666891ec456a3aeb074d82a6c13b63c8315058396c567a3a10ba78cb6ec162554f186bf963c2c9e308010f9c827646e5958f185a68c8441d360a9b04ed8341c150e09c70f9387d242e927ab1060087fb4de620cc106108248411e20d21111e898f42eea2abb05ae82cd4173e175d04829e5c42f666870bcb8c5ecc199216df073f85f3c9ce26b310f748966cbce309bf062682f5a9ce32993110385f6c782e1f1b1fc591cc41af217fb0ba3833541bda0ce5188a85eb411a62a0d11a7835cc3ed60823105383134137d68718b6f839fc2f9e63b1110385f6c782e1f1b239885fec2e8e0cd506f683394622a17ad04698a8341c463ed911a758ec610020cc90bf69acc43dd20ae9159e954c43e3609870fc3833d41d1a0d4307118a66c3ed60d730bd5839ac1d3a091f335885c5c2f0166b1847185f641d797ab1860083324557625c30f948981c3dd216e907048acf41bda08c10ba387d1c18420d211ae887c6c1936263d0bba8204c170e1ff51098834346f456f31860087fb411820a613d6859cc64d0e0cc8a398c332412121fe51e8c5acc618020cc90f9485f6c3fb61f1b064d85d6c19b60af10fc083a22aa630b470ba3904c28a6308c9074983294134a0ad704cf82abc2f665e30a098c7bb47cf60992af18c2244725d6e318664830a4115217b32918598c618b208b8a318c5fb4a6c21f3905ec822e41ab20e9ca918c33241326503105d4821a43eca1f490b6d8276c3e360e9b06d38231c3ea63a4f073687bb2a0637d6139a885b34749e4fd137e8c38b4167d4fd1866494f442f521f490b6d8276c3e360e9b06d38201ceba153d185a68eb1c17da0cd50ba387c6c1b4e55d0bae8c3354aba30c0106649fd443e9217490bb887dc42f5270d117ff829843f421fed256882d3452c20e9b068382a1cf5a31f750bba85f741a694ad184668a58417da0e9b0ba387d1c1a0e0a8704e38349c3e360c9b04dd829ec1bf61f8705338ad5ae1a3099318c0830541d363e56bfa8c2d347c4d5f5187498294c73b23422bba8c7f9412720bf8b3a8c3ae417f147518b6d85d22f6a317ed074982c8c2e460912b9a8ce93c18021fed04c993584171a73910fc085dc43e9216db0f6d8276c17b61f1b064d83a6c17360a5b065d826ec14f60dfb04c387e1c2d8e0da7049d823ec14ce080704638269c19aa49a10fa9836b49e420c690f7682d7415221f91048283ae49a422007073b85b7c121a0e0d359087f94cf220e17045f82afc153e5a40b3c8c35fc173e0e7f05eb85c5c62620b6eb9c8c264c4f3e5c9107298e87c2dc630871aa3833543ee20e15055987d242db61edb04ed82f6c3e360c9b074d82e6c13760b7b06d387cec3f7608fb06138249c118e25fb04d3826e4495e09ad136788f444d4d5c91b9f0836b43e9a0bd7068291242c92327ad0bf65124618021fed0be194c4416ba16c70f638271c1b8e0b4d0f8d8326c1d360b9b0b6d85f1c114e1727041d8366c3e92305f0ba454c46127a24bf22e09b784a1021fa325f0914442dbe4a113c8851446c1020c00bc88d4b041cee334f15ca83534838208c905a6834fc2dde29ad0fe2968441642501106b78bc8479815a1194368aefc76394a1186a683004141a6081073b839fc173e09bf06bf8a6b44f42313105b79404416426fe1143683064624150118600823045ffe171b0ff28b28adfc329ad05888a1b41c620c19146a82b44b7c3098b0bb985fca97c31f4d05eb5cf8613261f5317d785e9cf2020e9b18c05b78618020cc904538329c154e09a70f8d8326c1d360b9b0fa685c6c2fb609bb053d837ec3e761fbb040382f6c11820cd50fa482c8416121f7106d48345413863327075c82364120a0d790f818248c3ed60ceb0b75835cc11e616f304b985eac12960e0b3280839dc2dbe45c105eb89e84100217ed0bc094d844d3217ef06f783a72a6c308010bc08256411717d6194578e93c120a7960a6b0ceb1c4fde0cd50bb88f89c3e917961860085fb43fda0e9304c99f0843f0217710fa485b6c3db609db05ed87c6c19360e9b05cd8296c1976) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f390f9094d82a4f3254d23188388c1686316cae3cc306c1c360d7304798292c3ee6086b12a6918c2b0f31f253cdc8d1d418360e1b048d835cc11e616f30ff987dcc17160b3106989b6e496b25bb986648264c1b4a0ba506cf83abc119a65b9275c83352db730801046485c441a22241cb2dcc2c14b5720e6ebcdcd2d641b3e08cd2e5c83abc9d725fe90582839bc90d26eb9ad5c834c29d7317fb040387c6c1d36171b29c4938e2b57308c91b2082d44c172254d1e6690ae672f23a410414572e611921fa524348316416620d31219c8b3b42e220d73041485f2ce95150b99676820a2c17308010464821ac18d608f30b798362c15e66cc8b39cc5eac10d60c6b06b9823cc2de6170b06c582bccafd143398598834c42e220d11110e534e61d2617ab0435835cc11e61ff30be5825ac1b160e1b059882e0c14a617110fd29b8e694920994a71cc2a1cbb117639846693624c5b26839074d82a1ca7b16a3984c9831cc3f661f52a91cc2fb44b420c0ca11cc20044a9a48690bd5831ac1a620d730b7985c2c15e62d4506c45a0e615362139074d820ec2f4e444914b05ff668fb21fecafecc7e94130a0b83045c8a60c1ad567d984928981a8fb309b5063682dd4185a0a352d645cf66164a5cc8a9ecc30043fda08f50fba828d41c6a584905ae5d76619920a9b109c83a6c12da083b3dac8801c3e5171d9866494e2415362139074d839b412da5b58a76cc262418021ee10fc085b828db30e8b1c51835cc56456ad9a9c48233415360e9b316cc20ec118e17a737548a582d9b31f4d166d533663e9a0bed14b08aaec2e8e0cc7074d87c6c13360adb04ed85f6c16b617491303822c413a20e88bbacc87b4aab15759866698724f5e14759b94483002f6b3257504c956d6610765c28b5acd972464214b59b8ac82d34909153598b8c98d66665a4848a1acc200411920d31059882c443e22241caaacd76241d364559841d9ffa2f2b34659045c565663e727c59045c5256612b25e88b8acc5c6c15360d9b0f8d83a6c17361747045385e9c1b8e4258b32cc3384b4d14659840085fb4166264f12318925242d82081d0bac50966169a31ccbe2cc200410920c490650827042f0154598ba785c7c8b314459840085fb4e7320ad50b6a87b542e3e0d750695835cc1d560c1b1a3a824141d263395130d83a0c14a60933051982732e73317cf22cc54e66120a173905128830afb336ca92eccc5c6c15361f1b074d85d1c10767228a2ccc2414f3330801046494a6417621fb10be49fa64152a7ce8bf4cd6064aed2726907498248c1c460e83122d8fdac50821fab0499828cc75195299840085eccb0326819224c9a3a4aed20d7504ba87f544d1944998400823242fda0e930552826941b921793228c835d412ea1fd5268c835cc3ed6092307118fdac2e7a1fab063585dcc2de60ccb0bb582bcc2d8622990bc053466100217ed04b985eacc7d14519840085fb43ffe0d2b059585cac11560d730bb9823cc2de60b0b075582eac2f561f8b067582d2c10da0e9d04918388c1b06173d059e87cf43e721739061282f143f8a17590500828242f9958198bea8ef62d03317ed3a74834ac61e6172ab00ccbdd46c014019990a8396affd308c7391457fa61992099306d282e9419a957e9842483124100208c904b8835c440d14be98400823242fe22ea8b1f4c3a74156a1780bef4c20041a0a68e934f495da48dd20d7504ba87f54b3d308a10bc05a7a61d2a3475060d8246c1ae616f30ff9834ac17160b3104ba87c4416222860a374db3a451aa0e8b06c5835cc11e60d2b0fb5821ac7d9d7ce98bd992ea4ab516ce9bcb4834c299d34ba938745d3a6100217ed06ba825d42faa1fd536b45a3a64f360e8320745c3a62fda65a9389483a7281d30e930fb999244533608f305a18876aaed317ed0749834ac2e56261b06b9823cc2f560c1b067590da612460c8307418f9aadad31f353ab4535a6dc626d08bab4c5cd4470155698bc89b9a2cad30e8321a48294af2d31ff306058382c781a0d73047985bcc2f56172b0b758de6adcd317d10658539a62fda0e93040e87d74d75216c2bd34c7c94e0915a69b71891bc2d4d30d73060d8d1d2e4d317ed0fb5833ac1ae608f30bd585cac43354c6985969e1a2e8d317ed1edd87cf4197a2d22bc34daa2443da7d891340521a63fe60c0b0705835cc11e616f30bd58252c2dd623ecbbd4c30042f4e2973074d87d841ac23198b5d4c28cc12254ba98bf6976a4124633d9067587b7456095da98bf68237419ba2de906ba556a67b7665a98bf69a6a42e7a1f3d13705a6a62fda0e23130d833ac12ea08f3055e8e742bd530bed3754d11241bd94ea98bf683a4c3e7a0b43059e87ce414960d4b06b9833cc18361feb05298334c12255ca98be8837e2d9530c0104b0952a2e9531f6904ca552a62ec208c0b254c20043e7208b904ec89132d15317ed074e9f4a412460e2304c19fca6119217ed074983a7416861f3d0f9c8292c12960d7304798306c10560a53065282a9413297d29840087dac19d60d730479825cc12961f39045c82f644899692984a589a645a617129840085eac18d60d730b798292c1a560af30f9c958a612ea2efb1ce6518a62fda3fc1074e8388c3db23806b914c33243e9a622986f6839b412da5c29b2e487ca2d8531fed04c987b8c1bc66b08b214c2d742dc61f52bc14c7dac19d60d73047985eace6915029846485eac10d60d73047985f2c1b1621f115bc55f263dae0ccd046f51f26a7920cd52de4c332413261f6504348ea52a79309930bfd8281c3e360b9b06d382b1c3ea60dad05f65972645860992a2e4c3a2c1b1659c986b9823cc14961f7328e4c21accd9161c99f8588ad283930cc9041d825ec3e520a1506e885fe2ad9324470ba459b262fda46c98f9c9ab245b955ac986f182d72d59308010f9c89a64bd1152c987459d9241ae60c83196157326a6921f48b664c20a474821780ba64c31bc1c3e0b051f7a832baf1930a8304918396451c548c984b682f4440aa3241070487d241802) (ReplayFast.packedGroup 6 0x91b07118248cf4aa2fcb273482e0c1d3a0cd3059e8244a906b17b305128e074a3aa28d50598834c4d74a6bd50fb5833ac1ae608f304b98252cf3a96bd58bf68388c12464ea918b69e75414960d4b06b9833cc2f560b6b0ff5939a41d3979d584008fc046bf649d58b6087c842f0151d587458362c17160d73047985bcc14961f6b04358246c68ea0e23049185fb473da2cecb96aded5410060d97057b834bc1cbe083f0fbf82ffc131e0bbf0bd982334709a68390fb585baca7120d730b79915541d160e0b04be8a3541a620b5105128dab2f6ab56552f2a8a354c6a94b55846385e9c6c022ec2b1aac23241a62364105a8820a4c1723a4111b98e5e2caab17a73f2a51556ec7268391b008369c2f4e1f1b074d8221c138e53d8bf2acd804c5b15e558ff98c8c41ae617ab11b9559561b162f211c5888dcaf4ab785507495695652820decb52ac7e1c108e1f1b064d85d1c174e2ec2be2acc8c41a6208c91b2082d44c172254d179090ae2f0ab7bc519525615617f2179504025215618020cc90ff690a543f2a0d550baa82c642e320d190b87824dc1a1e0d8f0bc787fdc111e0ce7057387ca4119a17db0fed820ec14761f1b064d83a6c1736088704538336c15760e7b054d8271c9c72387b043395c2415266c29338493a14703a6eb9040782cc41a620c0f0708825448ac94295ae4a85c5c81295c958600833242e821f410438831c41c5216f705fb829dc126e08cd0f928a47416914095860083324982a0d4105a087f8410220c110508834a4162e0b97062b82b9c119a1f2527428e074dd720de705f382c14b22a0c43075685d944fc159158ff69ed641d3609c705538e1ecae120a93350a82d74147a0e3d0421839e43fea0c7b05cd85e1ad42b1fed04c985b8c3f7a0db50fa982a34174e0c9b04235305618020cc90ff690f941baa0bd5064f830fc127e0adf0b87823343e4a4e851c0e9bae41b5e0b310698825bc1c220951058288b844a463c170f94825b46b9543e58ff68264cddca095d06a9821fc2f1e08cd0f928e72c114e0aa70f8d83a6c2e3608c729c482fb4135a31cab772d409411a66ce506678257c1b3e0d0f046687c949d725fe9217293a141d5d42e58582839bc703a6eb8b672c30043fda7ba506c787fdc111e08cd38529a0e49b1262d92b8483a6c9d0a381d375c9d8e415b60ebb05438291c1c8e0d2705538203c16620d3106078384412a20b0512e182b34ffb2526505ca834948acb4165046085e8417420b750ffc828d413860b5ca0b2c30043fda1f81071a82a2416ea0db505ae824e410861ff90b868343468e21ff4a932c33243fda387b054993e943fba0a3d291c82dd4135a0bb5129187ca41b2a096d06f685d1c3e360d3b06d385fa4ce120a88a7d2c7fb416ba3b3d0b7183a14ef097ba58f9282d34cd496ba5840085fb49d0a381d375c82cc41a627585046885d44c172254d20d285d0c5f960e9d18b6833ac2f0208f304a589a62834b080107118a66c19d61781047985b04620966a5860087fb49e4a0d9905cc85e64165e0bcf27428e074dd72084f0598834c4149e0e1104a882c14e14a0df906ca83854ff0970a5853d839ec3e360c9b0ba387f6c174e5ea8a792c7fb41326635904818340c160617030fce85efcb24a538905b08226c19364e851c0e9bae415760e7b0fd7834c4b44a176eac92c3004e44a1f81071a904949d0a1faea092c31443fea0d871c0e9bae43e360d310bb7832ec14f65a2584a882c14eea217f8b912ce07416620d310708825449d0a1faf375c85dbc160a358b38a28f52c3e360a7b1b25836542ff150258ff68264ccc8a0a5d04818340c2e06175304a98363c3e4a73c4bde2c5fb41c46092305a18d532e78b08c9074993a14703a1faf0598834c4dd720e1104a885dbceb0a0b051a3a8294ce28a0bef2fa2835cc12e60e8b0bd589534d4f20e4b04a585dcc11e60df30415833ac1c460d3304ca85e94135209790648820a42f761fbb043d8330414d21f1b064d83a6c2e360a7b06fd87b6ca71256c90bfc57d16100208c90749827cc149617cb0fb5949e418d616f305799a9e419fa4d390511834cc132a17a504d4825e4192217bb0b6087c6c1a720a7b066c82fe2e28b096504bc85eec3f761f1b064d85c6c2fb61edb29c49cf62cc8b0c010ff683a4ce10a4e851c0e82cc41a626eb907089fa14eb0a0a53061982d34bf0a0d990bcc82f3c3fee094f04278293c3e4a096505829fe16a20a2522afc2dde14111e1f2531ac5de169b1262d92b8483a6cec720aa7356c8283c181e080f0b9282c1412ca0a9312918218cb5117585860d8286c1c360d730bb9823cc2f160a4b062587dcc10d6254d3cac5fa16199e0d0f0f9296ee29d0b7c851a3a8306c1c36091b06b9823cc2de61ff30fb982e2c16626db906985f21690d20b310698992144a9a78c934545921610d60c6b047985bcc1b160af336dc5c21618021fed0742978141b320b990bcc8333c179e08cd066483a4cb8f234750529921a418660b31069896ae44b860e11307c82544149e084f0582944143e52096d050a837b451e60df8a882c26b4b7920bed15f0829e2bc0b0c010ff683a4cb0f20d0f044782334d0724d89316c95c241d3676390fad822ec1a4e5c791a3a8294c90d20b31069896ae44b860e1104a88303cc1f2080f058295de4172a0c5506928383c3dca6ef920fc8392c129617730479837cc1ad6082b06758265412460e23043287c0c17060d43064885d7419820b5d046c8230418720d79193087fe283f364f10f9c8376462d96ef986008232419920cfd12a6934e42f56086b06b9823cc13e617cb0fb58362c132a0a2304328350c192208290660829a411821f2905d0826b43ff228f305f6583e63f4a43390b88831641ae62ced0be59b8e2aef30e93040782c14fcf20d7304b985eac4a9a463107258252c2ee608f306f9820ac19d60e2306999fca4132a175d0bd282194767a2523064883ab48cf17e79852587daca4f20c6b0b7982bcc2dfa6a78a33cc330417da0cf11b465a9e61002))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x171306f587fac1ae60cf30bd589d32f43b0c8f0696839dc3dbe0b7f3c0e90074497a69f135fa8247c13de092514298d2d416123134bc0ec20041bd61feb34f6835cc19e6744d0bc05007619920993365485d8412c2171b054d87c6c1d3617470633820ec2f4e55ed04f683ab4135a1f531e3087ca4122a173137b6557b6199209930736825b4c29a1f52b4f6c5fb41bd61feb06b9833cc2f560d4b266683a72dddb66ed0bf682bcc6cd2294cb376c5fb412e60af306b985bcc3ed60deb063582c4c2e2628630fae8d4a2d9db098905cf903b2e9db17d121b682ac48a5a3ef314b98396c3e3617db0fc38259ce61940ed8be7839fc2e2e552cb7b6c30041182089b064d85c1c108e0d6729b68a2c410e94b6d84f187b12e6db0d653b1054db62eda09f5064650db6199217d13756985b43e3617db058387e1c1b4e09672356827b4b35a096d118497832c2db0c0106648396c1b0e0c670658826441722179122e685e841742746d05d387e9c10ce0c9b04cd82e6c1cf60bbb051d9e232e8db0cc90ff68264cc75a09ed0736825b43ea61f290fed820ec18760c9b074d8266c1cf609c705dd83ae417f20df905868270c1b2a0b5d1f989fc32c75b09930bb683ab413ea1f530646838541b860c470ffc82e6c1af559ad8bed826ec14f60b070fc385b1c1b4e096723569aab2dd5b0cc724468266c13220b5b065851ab6199209930bb699032d55b0cc904f6825b43e520b9106588256c1ab60c9b074d824ec120e0b87053382a9c18020cc90ff68264c13da0e6d04b687d4c3e521f6505c8831a4ab9a0b5d04e192cb4181a0d21049a52cb63fda099304e98310c1d724dcd0bfc85ef414fa0b950f89554b61afe652dab1682cfa8a5b094706a387c6c1d360d5b055883ac413220b9106008802c19916e2d867b87f7c2f664c4cab16c20041192778d3416836041b620bb10f809d12445b254490b858322c151633e306b9833cc2de6084b06a58206ca799682d840085fb4879a0ad50b6a83204163a0e750bd9886541a561f2b0455835cc19e616f3042587fac169653cd925e93122c79b634d3ce650f362f6643f4bee6c7d7410455dcd84dd829eca9e94dcd84dd829eccea155cd9f9885e0c181945cd96ca83002f39b08c90bf68b4c44f9a08f306c5820ac19d621f10424831241be24be90414825cc15e60aa906b985bcc132a0a4b063587ce411721ed90bbc8e64ad99b488d2ec65333617b21f38ba66c7d546c0240190658513362fa253f5060f834943fca0cc93ba687c6c2fb61f871619832348f923540bba6c33241cb617fb0ba3832c419aa0bed06f687ea4782e3540b1a6dda343e2a0a1928148ab32da9b0e8b04458252cd0e9554d874a8d1d418360e1b06b9823cc2e160a4b0fb996562c29b08d30f94822a44a655e4dab8494f62dc9b0bfd05ba53936432a0d6ebb26d1d64c691564d860087fb4174e77a9064d82e642f320e7b2e545493616de17b310ca509363ffe094b11ca8830ad89b17d133c653136ef1a43f4ba26c5eac1a961f2b2426511363ea60ead040693a342fe9484d840085fb44d3208b90f9c83a741b820abd073a53e36137e778d842691162af1b1791072159e36c71a6555352a97c341d360c8d056d825b47fe9638d866482fb44b865a54aec6c33241326171b054d87c6c1d360e5b041d836ec2f4e0cb12ab482e441d721f2920e4825b41b86260aa746c5e0c1269768d8400823244f9a08490624837c413820e71285c5ca3619920bed1aac85d1c198e1f1b04cd85f6c16b60ab1075885b444611788d875c87ca4142a0df8a446c30042e8e5f0d0f8d836844c417f0d8bc182fd2be1b0cc90ba38331c3e36099b0bed82d6c19620b910f948285447d1730da80687cb2a61b08010464832843de21f390414880341495750d840085fb42e160c8b06b9833cc12e617ab06a585e0411721f39072c9c222bc1b0cc904c985f4419620e5b06ad82d6c3e360e9b04cd85f6c160e1f8706d38259c1a8e0cc7176187cb418da09ed3206c26b41d5a1f290fa9828545162273111f454036199209930be8831b413da09ad075687ca43ea60a1516ac8370c51623f12b5fac3ac4156209d111c954fd6c51245c910f850fd6b3ea0deb040d8bb641ae616f304b983a2c15164be91234567d62e260b130fb18eaa46c9151f5874994bd4ce72171310d18268c14a62553070d8246c1ae608f30b7985c2c3ee60b8b2bf454bd61bd6081b1811835cc2de6081904b982a2c7b6554f5875c837e2c9eb3b013aa483a6c1ca67b58b47ad2dd448f60e9b0fad8276c150e3a93243a936d2deeb0b252d348d8041b4e08670f8d82e6c2db60a3b39ec52dd63dde0c4d046b54dd6199248c9359889a2c2f524cd8b6bac23c43ee267310f8d8381c110e6f30bcbac5fb4f8ea67d90477892f41bd61feb06b9833cc12e617ab06a591b22eceb0d4b2318559d652c646b4b33ad21d4aeb146758faa82954ee695a758bf6825cc15e60d730b798292c18d623cabe3ac28ec4b860b9b04338d802e8eb1f6b0675835cc11e678758bd5961d612963b4cb43ac87c4b2b1487585aa8d804456a174917058369aff6b0cc904c9820ec118e21410456832b415d947b58be88a2f2f76b17ed0749837ac2fd60d73047985eac18360ceb21b48388adb6b4631046b536d618020cc904c99b3644b36096d073687d4c1b5a1f290bed87c6c10b60e5b164582ac41d6276b58f86839441c421774a35ac7ce413b25360ad5ac5fb412e60af306b985bcc14961f6b0635891b411716cb58be5820ac1ae608f304b98222c12965958ac5ac35fc2e2e0e77073f942d6ba6a0a25329a82f5c3e0a59350bd753cd6191e7735860085d243e9236d105c88264411820af1053099cc42eea1f1b06fa89acaba6b4d35369ac5c1416dd4d35a41a82f5aea6b0a8b2cac554d6906a653599188bc84b5723b7cac9acf93470ea34753c64918a2a26b0ab1043082302826b0cc906f687ba45eb96e358bf683a4c1d16098b06c582e2c1ae61773047985bcc12d61f6b06f585dac10d6) (ReplayFast.packedGroup 6 0x4559074d82a1c3f8e0b7505fe91334c54552a38b8298a8ec79a096ea151c332419c2177514da8221c190e0a870743825543e0a1f1b064d83a6c133617db06d38316c1ab608c714b08376c1bda1f490bd48d9d28e47522304aa82cfc199a6943123d8cbcc1d360a9b05439588cda470c0106648264cd9b2259b04b6839b43ea60dad0f9485f6c3e36085b072d83ac41562310b3b5a5388e1c3e092504475588e1802575d33819ca32f44749fd33645688e3e7208b904ec83764577d5223851282414b84542238fb98ba84a6f95c23a2a19550cea860a9f045f9ad0c1ade170524119553496054823a5818200448725d9922ac85f441d360ebb0f7d90b0c9e8645c305258352c1ae60cf307458322c43e20849062485bc497fa0a1f04f882fc4e6120e710bc05170e18021f39336483364143e1fe525fe9dd341b421f1b046085f6c1a760a7b06d38259cbb9a0e910ffc923f419620dc329e48d02ce9f942c38464825cc3ee6342d06b9823cc2de2170b052585f2c1b164bfd0f9c887c4143e0a450624827c4132a0aa9398453d0e2f56086b06b9823cc2e160a4b06c59a1d2d687734331e692c0ae6873475060d8386c1ae608f3052587dcc10d63b4cbaa1c3334d5115543859f83334eeb14543859f8333492866943aecc91d6292870b9f2f215c50e3ed60ceb30a1c35cc11e609733c3a5790e2f6666431fca957f4a886098eb321dbbb4c7060a0d2ecc91564849a0e9b0fad8276c150e58432a218223c8f3a0a55279a5510eb4d217950b829ee0c8d0558438bf687ffcabfa08b90f9c9be0c1c9a0923066e9d1a2df070cab0555835cc11e60e8b04459a1d2f707683932aa83a6c3eb609db0543919d2c7070af537419d60cb4d217950b8291a0aeb077183369a8966c1cda524d30a494fd43fca091eb8c1c303c785a17d119399b36475e60ab0b741c2de4ad062195064755a0eb4d217952341c300413265d9922ac8aaec91920e9b04ed83aec1a0e0a870f9385d243e926d75379894dd43f0217710690830844c0e223d266c85f6c1c721f1b195182d1c2fc60e5305d659c0e135a0df504c88a744a26a1774a581df6643e1d73038bf683a4c164617230429838fc157e0ccd350182714120a08010bd98384c1bd61feb040d835cc19e616f304b983a2c1a960a8b343a82e3c164a09250bf79d7f4163d6a0384829800c98d217b30709828941bd61feb040d835cc19e616f304b983a2c1a960a8b343a99964171d7003863a835fc9bf960038f828ff3410de08010bd9828941c260deb0ff5835cc19e6097306a58b13297fb17d10ff28a734ee9a21bb0f8d8278c8f9223e8a6fec39fcd3f975fdad7e822e2abfb1f6b0675835cc11e6097336a65a7f6d6fa3a4ea4fec292c1a960d73067987fac2e260b13047185d8c61c576fda6be95bf61a96376306798268c68795afda4ac87ce2d5fb17ed07498292c12960d73047985eac19d62863102983a72e9fb0e5b05ad87c6c13360da706039a8e419a948fd86648264cd4720cd505b285d943e521f5305b68370c2fd20eb30ffc8c60c3e8a274ab5bec7c643e9a637d2f4e54df6f77a0e92b1bec2bd4144a17172abe825dc8f794d7d9aa99e074ddb9557d86008332416821fe10408828441a520b2904738205c172e0c57042083904e99a527d060285c143e0a0be706f39437468ea6eed30ae549f613260cb1072d8256c16b61f1b064d8266c160e1f8706d38241c170e0cc7222687fb4120a2ec31619839b4191a0e8d043e821d41a5a524d057351ef6120a7dbcbddec25cc15e60d730b79837ac18d617131eb989462fb7b0c7f05cf91d7413660855072a87d5410e60a73073b962f48a7a179f05bf87fb413264cbd1b008297412060d03058183674d7ea0e5b04ad87c6c193617db0fc38241c170e78dd05fa8fcf412694cbd86d38219c3e360b9b072d828ec80b958bd8600833243fda099304ea8375417aa0c9f061f824fc173a1f5306d382e9c10ce1f1b064d82e6c1b0e08270423828ecea7a09ad0fb687ca417a20c8cba9ec5f0c2fea578d05fa514f62f3e41dd2b2e960f419da08ed341e9f8f4dc5a0d8ebf1ec3004199209930fa98369c174e08670f8d8326c17360e3b059d828ec987a45cd04e883684e99a17e91184530f618020cc904c887f04e99a0c691880560f6907a683da1fa85e3a907b0c0106648264ca7ba09ad0fb6825fcf8ea1f530f9482e9c17a20c9b3a6682cec132217e906d091732a7bb43dd21fa8363a87bb0c0106648264cf8ea1f5313508369c12da1f1b0f94838ec172274cd0634827443f8245cca0eec5d849dba1fcf36545bb76f8ba1712a76ec7fb41326171b044d82a6c3e360c9b074d8381c1b0e0847041d85e9c16fe1f5304818340c16060d9d3c6e824d417e978dd8664826b43eda1f2905e883a32a1bb0c1b070d835cc11e60a4b0695821ac909a2d30abaec3ac4632a728ca3aec30043fda17b337769c174d0ba795d272e8375417aa0bb7061f824fc1282170f1f5a85c14d899795db6768363c1c6e6e9d1e168a274c2bb511d3c0e82c4c2e26599d0bf653976ccba0b372b2ed0fd43fed665db1ce91e741cee0c8f10ca82dfc16de097f31c685f44dd597c5dbc148368c13462cd312a98dd8c10460d73045c825ac4765685d84db90fd41a1d705d84c485e7c12fe7f9ca02ece16419917f9db1ce9fa743dbe0b7f341c87f3cd952479d86649b364d7ea259b04d68396c12da3a10b1cec5c143e0a0e7726ce9447416dd4d9d8bf69e0741626171305b785ebcb33b1f6305b183a7461c64e9d06b98296465317e9db74e97a762e2e4f8cb74ec7f3cd5394e9d840085eac18d60d730b798292c15e63930b54ec284cddda17173d0e85d74f23a0e77288e87b7c16fe0b6f0be896274d95217613666562763fda6bf518a998d2465a60e5b04ad83a6c3e360c9b0f838271c2fb61f8704b3824ec16ba0cc905b791ab413da096d0f9482e4473aa0e490fb88fe4c13de091f14b18d54af23b170f0bc7838dca23a74ed060754476d25208f306758386c7512)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x92307118320c7f8217ab274e835cc16221ff305258f8841c615b8b8be59850c10554b8b84f987fcc14960d2b05988bbec19215d8b93969a62c12e60d730525834ac11720975072c90d4ad317080136e985e0412960b4b047985bcc181608ab165e53a2ec5167a8b045f9e9a4b16a5a68bd45c39dca51609d73d34942d4b4d1528b8512954d2c517630b2085832541cee0bc50fe295c2c62627de9304583a6c13b6403332808387cf8ea73d8b045c231ccaaa7a5306f69d3243dde0e6d3aa455c2e13260cd7327a8235af6170cc90b8d8bd7442721f1b0f7491d42c61717ed07498300c140608f70feb8308c3ed60ceb0b75835cc11e616f3074585cac1c162edb06ba5042e1cee7a0b13189475451aa4ce91c0e93a14eb0a3474bd05da82cf3320dd6b505d95541d3609db26748d1d485667c7533ec8335ad81717b314355302e171a66e3074d82a6c13b608bb075d833ec3df60a8704e387f1c120a57f305eb57fce3fd6781d06798352c6aa557f38fc683134149a0b9f25f956fce176e53890fdb52fce1cee6ef3074a85c543e2a0c95146a8a53c1d160d8b06b9823cc14961f6b04358fe542fda08b928f9c7ce42e260b130b6e832f41d396ef3bfb9827143e4a0925059290bcce5e60d2f04a7983cc169d72f3873f9c3cc2f6644f2a179c30043fda17c304ea83754173a085d37268237a89e768f30b7794e24f2e968f3848f969d4ace970f3a71187bbcc1e717b33776959d2fee70c01066487fb42f865eb304ea8375417aa0d5d041f8290412820b9d042e8237c15be686305ba9a954f8ea638d0ba387d1c17fa1f1b064d8289c12767bb32a3982924dce61f2906d488b82dce70cc904c985f0c12da088d06468350c12a21fd104f4825bc1c720bc30b9987b14183e0ad90f9c8df3440f55473866482d2490e61f2904b682ba4191948738749822a4135a4ab306d787d646b6a08d339b682bbcb8f2347537598294af7670cc905e287f14183e0aef2ad982d2412121f2904d692acc3eb2736d1ada556ce199217c30fb8829243e52096d040a82234191a1fd1071c92db417855eb38fe79cacadd6708c90fd28316411722ced04a5820a411e60be5174152ace14a268b2b959c39fcb9666359059f50ace183659c9070d572ce89661f7304798386c68ea0a253776512cee1665389059f562ce3ee22934b459c26b416ca0c68b859c7d249ad26733051285eccae66091f201995bf4cc615733a4fe992a2ce671fed051285ecca666175d05ae968cc8465533384009d4cc63024033066085e04d3da69f0ba99c3a4c8c666b4924fe87ce4cd920dd90bd587eacd8660d730bb98364c3ed60deb0bb585b0c2e260cd30411518ce68ba0ad9048f568ce1802318133ec83484447a7c75069f508cea23a6b4924fe9ab22d86717ed074e85eac10d60d730479825ac3ed60e1b05c18d1d410460a251669500ce760267d93e3a87bbadfa70deb05f585fac1ae617730479825cc1d160d6b0605833ac86b2433938e950f4e10020b312dc9834c2dba70801045c87ce4b3a60c0b047985cacac5159d3840082cc493aa0d30b8e9c2e0c124551d3aaa69d58cddda61e310ca96b8adda76eed10619878c8db26874b369dd8e49b125708bd69cddcc2fd95ad384b982bcc1ae616f3069587dac18d63ecebe69c2d3461195cd387499a3a4e1a60d730ff987dac86b2092305c594b241d0621c8b869c3a2c18365a62b069c2d341a9a09d73bc68375adea70ceb0b75823cc2de6088b070582124fca60c48b5a9c2a7ca8b2099eb9a9dd54ceca5535384e382a9cd09143538bf683a749a320abd12505354e580e17ecbaa9c23241d260ca5055283adc15ae090f0682824642f660e2520a9db2d413297e53840082cc41a620ac116a25d94e1cee4652ab29c3894c3c61788a329c2894b8a57a5384038231c52c20ded06648264cd6b2321105598c30ab8a717ed074993e4c16461723061b82e3c1a0a091906899214e1bd61feb040d835cc19e616f304b98352cea694f93bdc987f5c131e0d052afe9ea22f7275d93064756e4e3d8259e8b5c9c3a2c1b160d7304798292ca3914393946a90d62fb270e9b33715764e120a17ed07499e04c2f666eed30f19ca4c43e20e8b06c582e2c1ae608f30b7987dac3dd60deb04358246c2e260b1314318294c7ae60a333ee682e8ae52717ed07498312410924be907458362c17160d73047985bcc3ed61eeb06f5821ac1236171305898a18c14a62a9905199f732de2708c904148244474820a310fc682b42f6270801046485ecc432a61e328fa83124109209c10560839c4f8260d73074585d2c2f560829055c835a41462080b06058282c1c1617730479833cc2de61f4b06e5827ac2fd60c2b0b7585c4c16263be314318399471c62a98be09c23243fe67263051887e341ad20ad12df0820a2f02708010bf683a4c2f662195377685e04c3c673e310f883a2c1b160b8b06b9823cc2de61f6b06f5821ac12363262b9f1c23241d260c49042487bc417e2595929868292c12960d4b0554835cc11e60cf305e5820ac3fd623c2b0f1c5c2c151633e306b985bcc103617131cf18c38acdc70cc9041d8231cc4515ae3acac8292c1ae60e8b040082324189208492bb1835cc12e6687507258252c2ee608f306858302cfec6082905b8835a415820a30bfb1c200411920ca907388b514146157638400823243fe6090b05259a1d411721f3905b9827041942177305b885fcc15923f6cbab1c20041192673920319d98c1892084904b8835c4a61a17811890825cc1ad20b6906b98edb2ecc7170b0645835cc19e609733b3a5698e1d26435932b48f032e4c70801046487fcc2e160b3106988312410920ca9056085c841ad23120bc31c218c3f466428b431c30043fda09d506ea85dd411bd4063862c822e4760a2ced0525835c41ae6750d04b995fa2f7471f8518ba82a8c14e22ed90b8954e8e186270030fe7839dc18021fed398191c8c13aa0dd505ea87c7c107e0a4105ce82174af9208df215185c3c184a17c3048295534a546) (ReplayFast.packedGroup 6 0x9ef0b788202418120d492d3a9ae4c2f0208290660822a415e1737b9c9082b42a6f70d730479833cc12e6094b0505935ee3e7259d3045c555eebd760e77273d85f6c14761f1b05cd85d1c10ce360105cf835fcaa6a638d2f38539eee4f60b9f06bf9f64c13b667d90ba49cf642de2587ab93dc7d546c026f7506d385e9c3e360e9b0b6d99f642e920b9f0b78835fcb0f717ed07499eeec13de091f2e3c91ad419c60a4b06a5835cc19e616cb0bd587facb3757bbb8bf683a4c12e60b730fb982bcc1ae61773047985bcc1bd61ecb070d831ac13de091f0671966ee122609a306d18294c1d3a1ee506ec82d12fd771f8d2a9a57aee153660193d8553aeeaed609b3042a8395416aa1f551b00839cc10e60a7319828369c174e17a7043387c6c19360e9b05cd87e6c1cb616db071d8221c2f8e0e27059d85bec2e4e0a9b04e3828ecb2360b8d28ad830c41a0a0a4d0fc68313488766863073b839fcec760a2506bf82e7cc3c66eed289d964ec4c0e73d929ad564ee3e1e091910ca947d4b5c5513ba4ad8981ce7b2091f24fe91ad4f2ea68f4bb1dc30043fda17c306cc82e643f3208cf045785e7418ba09cf051282ff4ddda1f7504da94f6c2fc60cc505a7510ee18021fed21799376c1b320b990fcc82cdc119e0d2f045785e7418ba0a2537769f76c3fee53db05a7823143e1217e3066254f6e93fa46b5139e8253afbb709193dd1947d4129d4ddb840082324a3b60db105d885f2411ee1ef72df99c76eb0360e36a8edd5b6c144a6cdb055f9ed44a7120b8f048c9214aadb73f95045f87dac19d6538906b9823cc131e0a2504b98222c129609192cac5b36edab60d3f054f8289418026eed276c87c3cbeb61fc1046082c84fd3616ef2b7e94d82beb70c01066482d241b4208c1041085f0486b609ad0f94824244c02535b850f959d42ddd435b866489a8418d23540b6adc23241d26538905129256c194a0aa504878246482a5495b864782464a3a5515bbf2d87b5ce00642f2bf2ddd96c166e0a57340d98d22ecb7090506649916c119e08af05ab9c00c139e564d05279abac1d620ab105129cbac456a17492a2dc36a44115645ba34d9c16c80b60c37380191d64157d705b8feb9c00c8eb208bea02dc5fb4a736700323ac9b2a4153e1f0f051293934ddda61e327a19e88c9e360a1ea9cdc300415ae569b04ab94e2413ae75f1042682894ddda76fd046b9fa6c118208210be0823c44c022ee9186a5fa6e18020cc904d083684b1660b48ab4dc5fb41c4a709aa34dde46cc6920ad70feb9e26c12ae260739ec8335c11ae0dc524fe892f484460deb06b985eacdb69789b871285fb4c6920ad7384ddbbb4c3c6219527a187d5cf4460cd7278ddac6c43e20e8b1676835cc14960deb28f95ac6e3fda4853042496564162617130b788292c12c60d730f628306c107266f1357e5e46ec6920c36ac8dc5fb41d26781b059185c8c3f2608530f7b822bc1c7e0a1d05c98384c1bd60d7307459906c186e7003051282afc8eb248eb06668a5cc171e1f6f10f88281490a5641b86828a354dfa5781b873b9406ab03709192b295a06e14ae700323ac87edaa03717ed07499bbac18060a030629834bc107e1fc30fb5833ac1ae608f304b983a2c1116094b0bf59a7ac18620d05146a98c2c117e59eb04c794e244c0e2adaacf5c3894dea569eb8feb9c00c117e475924758263c1c4a0905343a5bbae120a776b207596bac3dae70032be490bcab5d71fcf29755abae19c20a253975c86543fed52eba2759b3ac8eb2538930758255ad9d774eb05129f3a2e9d709d73654983ac3e1d44ebb87582f5ce0060b3f2475c3334cce970ebb07598d2412ad60eb87129bb4a81d708cf0f8f82b5ce006764d054f5ddae173e528aabb5c30043fda53a339a9826241afe4c0b3b35981ac17321799059b8233c1a5e0b5706829f6ac179e0d4d3852939ac62626cab3cb491ba4b5a60a4f04a8970acd0d65854a735d41ac139d766b860087fb41baa0bd505db87c7c107e1ed706829f6ac15be0d4d352a931aca0d608dea635db2acf2d246e92d6982544b8560a8d3435ca3541a86261b2415541aee5aa4834b035c3a4cb15657ab062987f5c1a0a630b19a755eae120a76ab39c08ae54c1a67dab3e6952eae1002097305f983a2cde261780bed5da3a4d3560e951a3a8306c12360d730b7987fcc17164358b4d5c3a4cb9a628d528d5c3a2c171652c906b985bcc3ed6091b11a55daae18ea60d33bc6882ecc5565ad32e55933a4192a0bc5269558aae152a0e9530159b2aab9570d4d04cf5b2ae1d2a3475060d8386c1ae608f30fb9974aab15717ed048293d2cf9967d2b056b8295cf85609d7219582a5468ea7129060d835cc14960d2b045c8bbec1aea09750f6e90d4a86570a2526745f4ae144a422aae95c7fcc1a56482aa695c20042fda7c5523749e5a490560d2b059585cac1156261b06b985dcc11e616f3042585eac3f160ceb05a58248ca456081d066e85ce43e421fd8a915c5fb463da2ffaa115c39dca0557c2bbaec94e22b8570e8b06c582e2c1ae608f30b79834ac3ed6086b048d8fe3290570d7521e9825d2a05717b326e5580ae100208c90f649ad4c153e0af538949762c97160d7304b99b74cd316094b05a5823cc2de60c0b045582cc43d820d74a6e5d5b2caa6a7ecb054f94e24d5b20a9b04cf914c41d36504b3d2982c1414dd7ecb8bf69c4a4b5a64ba93c0e9b92aad9717ed049282c94ec966ad92a9a87fbc19de0a9f2d3a9c4a4fc957ccb8bf683a4c18060a030629823dc3fae630b0611822fc3ed616eb356c835cc2de60bbf04b983a2c1c164392a7a5c5fb41d26484b04e282494a2960c0305018314c11ee0c1d0feb8347c18461f6b0475833ac2dd60d730bb9823cc2de60e8b0fc58252c1c167b80a8a5c2f5c1cee0b9f2a9a5f92e97525ff33725c3a749aa60b12bb25c3a4caa6a179304cf87fbc19de5a75282591ad41496094b06a5835cc11e60cf30bd582dac19d61feb07119eb4c16264d530b615212ef6160b9f27455412ee286))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17050f8285dbc3f5e16fd05129bfec7c9a0ceb0479961d2c4af0a130b7e82894a8ae0e9b242b9041c2edd54578be18276c150e1fc70fa49415c2e91485786ad820ec6d05505785fe9dc1ac0af09c504aa82e5481ce16fd20839639aef2f0b7f2bcbc23241d261fff230b9da5c114a0aa50ff38205c1d6e0db70ba785c7c10be0a5f06af9ba9c133e09053f5387fa42e321f19048782b5c184a0c4d0bd985bf4413a5a072e435da5e2fda0e930fff9925c193a0a9d0fc985e5c10ae1ef706fb82d7c13fe09053f5387fa42e32636705c75925e2fda1fff2d8b87c74113a0e9706cb823dc15ee0e5f0b7f9ba9c177e09050bd997a9c3fd21f19297387f5ab62f17b3048287c5c2e2e3a4f04bb9ba9cca2e4d170be79069a9a2f17190f8c9645cb42d651784db87d3c113e5016ac8bc20042fda4e17064c82a641b9e17f70b7e83134125a5398a70bc5b7cefce0c77062699d9a8c2f0b4d210b5e85ecece4f66ad0bc355c2dae0b67052b830dc3fae5016a10bc7ffc2dfe09ff054b85ddc145e085f05ef85d342fae0d050fff9da9c129a0dbea80bc31fcc02f179f200bc5eccefce0b4d1fff9da9cf9a577e7b3f383094c34d67e7b4f387fa411aa0d550b8c97d9c428278e70f87828ec1d360b9b04e390d9c10ce088f28139259caace65012eb35a79efdce72e72f539c764111e0a1328135fb9eed4e72e72f539eb9c15360e9b0bd38d804d5cd7ae7a3ac94e2412ad6ae7b8ec9a50c12ad72e78b7e9329aa5cf0c4d2e738e13285cf360105a69d762b9cf1f6b0b75835cc2de6097307458382c86b178e7846a9fed2b1cf1fed04c98340c2e06176f23da820da81cf0af3138e9a3a2becf17190f8c8255a9ecf088f063b82464b2cd6767840082324ed4e0db105d887c0413925667071b58d9e184a6566a1b3c263c161e76a6aeb3dda9c90aa0b8d30b38323aaacf09c720b35959e1afe17b30b7e92c9ab2cf381d375c9519a92cf172529a99969c70f561678f9294d6282cf535333848e1eabccf08010464836c417626c48ab33c24648ccd666793e89b1228ccf0c251c0e9b1241a62170b0445835cc11e60bf30bd58306c19d6254d3a33dea9ce6f55467846495a9c703a0b31069893a14eb0a34752dd3895342f56086b06b9823cc13e6170b06c59421c74820ca9211c56e9e100208c928ea9f81c9af60a4b07258352c1ae617730679837cc19165726b2d3c7fb4f0c60992bcd3c20041d0246a7070b5269e10020d81235387edac34f16fd35935069e2dbe5ea6bf53c5eccbd4f0a2527535ba9e15ea4126a753c5bf4910d76a7862695a9eb64e7b0712a651a9e18ea62a6bd53c5c2cd4d274c6b553c2e2c900e16f3048d8d1d2c54f17b3057e85f3c1afe0e7f3a535329ee14e74a7848285c5c173e0e773453838b445b568a7852697a1a914f0c3135be5c29e1c2e1f0f065f821dc1d7e0e9f048b85c64dfa24586ab93d421c15920ca9384392eaab64f0c4d3ed55ac9eca4e4b2784969214cc3c66eed0b8982c4cb2b20b630fb18292c1ae630e2b293c87c4125a0e8b06b9837ac2e260b1305b187d8c67454127b7139089c113e5a26b713c7d3c105e502707399809c9e0e0d553c035689e199242270b948284c2f6616fd32e35089ed78e702706aa9fed41d360a9b05438271c154e508929ec825f4904f17b326e35c09ec04e50278bd99cf1ac04f0cc904c999b4c115a0bed0ba38231c3e360e9b0b8d85b1c150e5e4cb5e3c26cc1ce673c78b7e9371aa78f171b115d85d243e9271070faa9341a9b8f0c7f0b6f85f3ccb8f0b9f0f6f9e71e144a0d7f0bcf824143f9e7ac704bb85c5c910e1fe90f8c85c641cfe0bd7073b9231ca18d7ac78b8b839fc141a09773263839dcd98e1fe90b8c9c31ca18d6cc7b41c9751c818d74c78b858a4ac111564c7bc6387c6417ad78c7b41c91d6417ad68c7b6a38395a918f7ebb3863df424a3a550c78f8b9fd1caa6940c7be8493aeafe8f0b8d06269dd1c2e320c8ebba3d3aecfa127347056f92d541d360a870fe390bcae68f434705e79c764910d4347b41c87f3cba8f538924435b51e18020cc90438831c414520e290fb385cdc17ee6e473f2385cb4f70e0919049b5f91eaf0e09193b235b91e145a092d3b23c24dc2e325c4705a48276c1d365847146a9091c900e2f21371a5091e171a0c4d3e435711e124a0b25055b822dcfd765c792a9a83134dd0d584785a485b6c13b61f1b074d8369c118e360105a68bb0c14ee0c4d2e6955e1ed30e09370b8c98e1af70f0a2d30f19bbb42e2e610728c382002c70f17170b6f825dc2f9e4ebb32c39e61c149a6c0ab2c3d661c9d754587b08393aeaf30f38d50f875661e2e5a0c8eb4c3c2004c3c66eed28c3d74242fe27b130bc05fa1e1c4a652caf43d741c17ad6e8787499688cbc0e7efb05258252c2ec608e306b9823cc14a67c0705b5833ac4ad97c87a5aa829dab90f17ed0ff98292c3ed60d31059887ce41c4679d50f9e96ad2910f5807275d5c21e2e426c48a843c2004119208290648835a415826c48a783dfed4caa977078600823d43eea0d21195d5ec1e2f56086b0635835cc11e616f30ff98362c15e64392ae83c30c4dfa27002a683c33242e360a9b0f8d83a6c1cb6083b05589516c1d6171078b8d88a84826961079c6a8323a820f747537fd5f81e940e17ecaf03c2b94b7160e932d3a9ae4cfdf628d50bb18f75ab40f082b29bd830aa940f097314cd8c5b41ae61f3d1c505f01e2fda0a4b04a5835cc11e617ab06758fe541d397807874d938e2b00f0a1304829c01a900f51ab07495c01e1cfe79fb33fd87d546c02634905eb5bfee12463781064183a0cbea167fb85a682f5cfa125dfb32aa9a0e41d360a872b1182554f7067d08aefddd7648ab25443074d82554150e32f336915e7ee18620b4d3e84955ec16aa09250592839dc89f57efb8749969d48d6a6b9305258252c1a9628d506b9823cc19e617ab0415833ac3fd6091304d18368c14a67f290f728208cbfb20994a27dd9b8c1d361f5b04ed82e7c1afe08010464961ec123e) (ReplayFast.packedGroup 5 0x500f868292bdac01f16fd048294bdaffef0905237b57fde11fe09053bfb53fde120a4db6bbfbc7ffc192e0b770bbf82bfcb7ef6df706bb820bc13be0ddf0fbf833fca5ee1efd3d3b5b7de100245f705c0838bc2e5e4af6a2fbc35fc100271f7074083a5c95ed71f78bf69ebdc3e3a08f7072f820fc9b6e098f0b8c91a9c8c6e08bea37bc7bf4a5ed7af784009cbdc1b024af78b7e94bdae5ef16fd3adb54bde18021fff0f8b996dceeee1f4104d887d9c2e6e1f770b7b82fdc1cae70f72353821dae1ef0c75331b829dc119a6f7705099209adeef172d34bb824daeeef1fff22bb834dc3e9e0acf0417828bc125e1f2f235387b3cdaee172d26db85fdadaef77970bd998cdc2fee17192d1b515de92ee0997067b9d6dad2ef17b33cdb525de3ffe4177054b85ddceb6d4177ad3b8225c1aee0ddf057f9b55c145a6237063a9e9de2f6670b6ad3bc200411926db706d882ec4179209b705db827dc3e0209c9052b8284c2f6646a724d398edcfb6e779729db838dc1c4a09192f3385c2c11160d73047982fcc2f560c1b06759cedc189a79c7063b5cedee8ce6666a9dbc5c64e3b163b7851685cb4e3b57db785c682334cfad6db78b8b9d6da9b6f17b3319b5d6de144a17b3225b596de2f660e772cdb5e6de184a44b6acdbc264ce36e0b533f5b5c6defd6e082f06ef91a9ce16d7eb7851287ffce56e64b7069b82b3c145e092f235387b3cae6e63370bfb5cade10021fff05408305c152e0997235398cdcf34e57370673592de1cee44b78b6f91a9c3dbe50b7047f9c2dec66e7336a85bc7ffc8e6e1f770b7b821dcd18e57373593824daae6f172d06709de5a8e6f6b2704bf8e93cc20e0b7f291b5ccde15fe4e370b9f58cde1c4a17ed3f1b822741d2e0c1d068e85bf47f2a6e893e0387dac19d60d730479825cc1116092d2cac5f8de2f9e16fd0b8b9ac9a9c6f089706bb87e7cd46d66378626920da8c6f172d3bcb968debbae5388b51bc7ffc16ee62d70bbf548de3dbe5016b11bd1a9c11be0cbf074f85cfc139e0e17341b8341413ae1f19381b93aead06f7037300b520ded54e75d6b81bc28b4806e46a7054f500de120a46a7045f8385cafae09893f4355f5e2f664ca6b3ebdde5cc7ae098907129e85c14ae1f19049693aeac7af0e370b8c96fccbbaf0a9b074d85e9c85cd75d7866485eccf76a6ed7049485bdc10ee5ed7049b85cb4ef2e0ce13ed58395abdaf0c2535935bb5eb5ae0917065f83afc2e7e501729ab9329ab5af63573bab9f35c11fe0aff316bc2a3c2e5a5016be6bd755c3fda7157206b836743f3a0d8f0b8c9435c169a76a726ab9815cfcad50d786709f6ac106d40d7a00b9de5c2f1e0ce13ed5828daeeaf0cc9059482e5c18ae0ae70b9695e5c19c27dab0bb354d5e145a7d56b1abc87c41c4a4b26beabc3894e9e15d57a3539841adaaf46a7280b5355eaaae76a7041b5555ea02e7797075f5155e3ffe1eff06ff85dfcaf2e1f3eb8abc7ffc18be095f0baf9945afcaf0d8f29e39039cc4ae)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x418f843b87bf4a5ee48a706828395aed1f1fff244796a3c1a467c0f04ff56a3e3ffe528f0b7f82f7cc01d528fa8879b23c120a5bf726db85e3ad91f172d2353822fc1d7e16fd311b5123e3fda5a0f304782974911f08030fef85ffcc01d608fbf87830bcbfed7f0f8fe795c3c2f6e0af706fb9803aae1f1fff268785bfc13fe0bdf0bef93fdc1d1e500f0beb9ffdc3ffe4557067087cfa9a1f490f0f8b9643c147e16d7068296fdab21f7c0f06919203a921f1f1730879443e147e7c0eb087c7fb4f81e0e5d069182ffc120a52f70f7e83afcae6e5c0f0bc75683e3ffe09e10fb387b9c152e09970fcb9f03e120a5bf6ae07c7ffc9fee0a170bdb85b3c13be0bdf0fef828fc120a71f6a407c2ffc146e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8e7059b85ddc19ee09f73e0751e3e173e448f051687f3c3e2e0c01066487ffced1e1f41049487d9c2f6e1f77057b837dc831e0c750b96824dc2f660e25048285bf4a16d) (ReplayFast.packedGroup 0 0x1fff28278226413ce17370ba7828bc125e1f2f3e075413e11921fff23c7826c42f92))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 4 ||| neg 20 ||| neg 32 ||| pos 42 ||| neg 43 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 4 ||| neg 20 ||| neg 32 ||| pos 42 ||| neg 43 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 39 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 4 ||| neg 20 ||| neg 32 ||| pos 42 ||| neg 43 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 106)) (b4 : f 4 = false) (b20 : f 20 = true) (b32 : f 32 = true) (b42 : f 42 = false) (b43 : f 43 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b106 : f 106 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [8, 41, 65, 84, 87, 90, 113, 121, 168, 193, 207, 212] := by
    by_contra hno
    have : (pos 4 ||| neg 20 ||| neg 32 ||| pos 42 ||| neg 43 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 8 : Nat) ||| 2 ^ 41 ||| 2 ^ 65 ||| 2 ^ 84 ||| 2 ^ 87 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 212).testBit k = false
      have h8 : (2 ^ 8 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h8, h41, h65, h84, h87, h90, h113, h121, h168, h193, h207, h212]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b4 : CertH5.Sinz.extAssign p w 4 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, true, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b4 b20 b32 b42 b43 b45 b56 b60 b84 b96 b103 b106
