import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 738254851)))) (.fork (.fork (leaf 1275125763) (leaf 4496351235)) (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 13087318147) (.fork (leaf 9866109059) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))))) (.fork (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203)))) (.fork (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443)))) (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 21441483431939) (leaf 39033669476355))))) (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)))) (.fork (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))) (.fork (leaf 83022725570691) (.fork (leaf 109411004637315) (leaf 91819355463811)))))) (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541129293831)))) (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541129293829))))) (.fork (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40134926016521)))) (.fork (.fork (leaf 40134926082057) (.fork (leaf 79791760533807327459983364) (leaf 84122371432583))) (.fork (leaf 84122371432581) (.fork (leaf 118482109776551452418818180) (leaf 1138699)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (leaf 111610833232003)) (.fork (leaf 1155085) (.fork (leaf 42332338626565) (leaf 42334217707533))))) (.fork (.fork (.fork (leaf 42333143932933) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 86321394720901)))) (.fork (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253))) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 112711552966797)))))) (.fork (.fork (.fork (.fork (leaf 119691183188135269071143044) (leaf 1171471)) (.fork (leaf 43431850270727) (.fork (leaf 81604190059559036492267526) (leaf 81605370723237347941498886)))) (.fork (.fork (leaf 81605370723245044590043146) (leaf 87420906365063)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))))) (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 1187857)))) (.fork (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))) (.fork (leaf 79724190736521) (.fork (leaf 97316511015049) (leaf 114908697059465))))))) (.fork (.fork (.fork (.fork (.fork (leaf 97316510998665) (leaf 114908697043081)) (.fork (leaf 114910844559497) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)))) (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))))) (.fork (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))))) (.fork (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 83417800140907063963435012) (.fork (leaf 83418980732527781374738436) (leaf 83418980840614172431630340)))) (.fork (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))))) (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 99516339626117) (.fork (leaf 117108525670533) (leaf 122109330011296305306026116)))) (.fork (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 84023517438318590189256710))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84023517546404981246148614) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 118209782145159))))) (.fork (.fork (.fork (leaf 1253401) (leaf 13745439023113)) (.fork (leaf 48929945346069) (.fork (leaf 18143619768329) (leaf 48930482233367)))) (.fork (.fork (leaf 48930482233365) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)) (.fork (leaf 119309428007063) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))))) (.fork (.fork (.fork (leaf 1946378259) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595987)))) (.fork (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 6107160603))) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 6107127827))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))))) (.fork (.fork (.fork (leaf 15944730714125) (leaf 33537051025429)) (.fork (leaf 51129237069845) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805))) (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843)))))) (.fork (.fork (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 18144022454295) (.fork (leaf 52229017165851) (leaf 34636696870935)))) (.fork (.fork (leaf 52228882915351) (leaf 86441664369572614550765582)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))))) (.fork (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))) (.fork (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 35736342732825))) (.fork (leaf 35736342732817) (.fork (leaf 87046200935750735069642768) (leaf 106113677910169)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106113677910161) (leaf 123708011454623)) (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 123708011454621)))) (.fork (.fork (leaf 106113677861009) (leaf 123708011454617)) (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 54428308889603))))) (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))))) (.fork (.fork (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 88255274414894044026257412) (leaf 125906229436549)))) (.fork (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)) (.fork (leaf 1368103) (.fork (leaf 30239321546759) (leaf 56628540153895))))) (.fork (.fork (.fork (leaf 56627600613383) (leaf 88859811120685952352403462)) (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127005875298439)))) (.fork (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 22542605918217))) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))))))) (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 1417261) (leaf 59927477723173)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))))) (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 105015105904783) (.fork (leaf 131404458745999) (leaf 129966536164050399005032590))) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))))) (.fork (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 106114751783085)))) (.fork (.fork (leaf 106114751783057) (leaf 106114751766673)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))))) (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 33538661834773) (.fork (leaf 64325524299827) (leaf 29140480991253)))) (.fork (.fork (leaf 33538661720085) (.fork (leaf 64325524299797) (leaf 93089501971846011145191444))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 134702859460787)) (.fork (leaf 134702322573477) (.fork (leaf 134702322573461) (leaf 131779851142528144019587220)))) (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 34638307680279) (leaf 65425170161715))))) (.fork (.fork (.fork (leaf 34638307581975) (leaf 65425170161703)) (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))) (.fork (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))) (.fork (leaf 93696104730988573316399126) (.fork (leaf 135802505322675) (leaf 135801968320663)))))) (.fork (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607))))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 66524816023605)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (leaf 106115288719541) (.fork (leaf 106115288719513) (leaf 136902151184567))) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 136902151184537))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645))))) (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))))) (.fork (.fork (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999))) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8657575997) (leaf 4362543137)) (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985)))) (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601))))) (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559217) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 17248559281))) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))))) (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 46734412161093) (leaf 55530505183301))))) (.fork (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55531042086981)))) (.fork (.fork (leaf 97926681115941660810297348) (.fork (leaf 117111747289221) (leaf 136617030286625992909299906))) (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286623793684693124) (leaf 1630279))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56629748359175) (.fork (leaf 98531217821732469624815622) (leaf 98531217821735768159698950)))) (.fork (.fork (leaf 127008023109831) (leaf 118211393151111)) (.fork (leaf 127007486173319) (.fork (leaf 127008023044231) (leaf 40136939708425))))) (.fork (.fork (.fork (leaf 48933703852103) (leaf 48933703852101)) (.fork (leaf 48933166948361) (.fork (leaf 48933703852041) (leaf 57729796874249)))) (.fork (.fork (leaf 57730333745161) (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608))) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 99740291233317385788735498)))))) (.fork (.fork (.fork (.fork (leaf 138430640403998419151503498) (leaf 1679437)) (.fork (leaf 51132458688581) (.fork (leaf 59928551710789) (leaf 51132727140421)))) (.fork (.fork (leaf 59928820162629) (leaf 59929625501773)) (.fork (leaf 59929625468997) (.fork (leaf 51132458639373) (leaf 59928551661581))))) (.fork (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932)))) (.fork (.fork (leaf 121509793849485) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788))) (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 61028197523471))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 114912858267791)))) (.fork (.fork (leaf 122609573945487) (leaf 131406606491851)) (.fork (leaf 122609439694991) (.fork (leaf 131405532717199) (leaf 139639713815582235803861190))))) (.fork (.fork (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 1712209)))) (.fork (.fork (leaf 62127843434573) (.fork (leaf 62127843434569) (leaf 62127843418185))) (.fork (leaf 62127843385361) (.fork (leaf 123709085573325) (leaf 123709085573265)))))) (.fork (.fork (.fork (.fork (leaf 123709085556881) (leaf 102158438020456222074355730)) (.fork (leaf 140848787191137255437123730) (.fork (leaf 1744981) (leaf 48933972254741)))) (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 134705007206611) (leaf 134705007206549))))) (.fork (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 135804250415303)))) (.fork (.fork (leaf 119311441649815) (.fork (leaf 122609976533143) (leaf 135804653068439))) (.fork (leaf 135804116066455) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))))))) (.fork (.fork (.fork (.fork (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 66526426865737)))) (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526426767385) (.fork (leaf 103972048137830297584173128) (leaf 103972048137830297584173080))))) (.fork (.fork (.fork (leaf 103972048137830297584074776) (leaf 123709622509781)) (.fork (leaf 119311441764505) (.fork (leaf 136904298930391) (leaf 123709622509721)))) (.fork (.fork (leaf 136903762043033) (.fork (leaf 136904298930389) (leaf 123709622493337))) (.fork (leaf 136904298930329) (.fork (leaf 1794139) (leaf 67626206978075)))))) (.fork (.fork (.fork (.fork (leaf 67626341195803) (leaf 67626072694811)) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407855771) (leaf 1810525)) (.fork (leaf 51132995575837) (.fork (leaf 68725718491165) (leaf 105181121531399715726983196))))) (.fork (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261)))) (.fork (.fork (leaf 139103322218653) (.fork (leaf 121510330736797) (leaf 139103053717661))) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 105785658228184424664186958)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105784551419033653416149022) (leaf 123710025162959)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863)))) (.fork (.fork (leaf 123710025097375) (leaf 140202833862815)) (.fork (leaf 140202699579599) (.fork (leaf 122609976598687) (leaf 140202699579551))))) (.fork (.fork (.fork (leaf 140202699514015) (leaf 123710025212121)) (.fork (leaf 123710025212113) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)))) (.fork (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968))) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226)))))) (.fork (.fork (.fork (.fork (leaf 6913040483) (leaf 7181475939)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323)))) (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7718330435))))) (.fork (.fork (.fork (leaf 7718330403) (leaf 6644326435)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235)))) (.fork (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603))) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15504007331) (leaf 16309379299)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (leaf 15235309731)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523)))))) (.fork (.fork (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 1892455) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239)))) (.fork (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567))) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 146893563953245979992965286))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 62129454227529) (leaf 62129454227497)))) (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (.fork (leaf 147497805479605312215908520) (leaf 147498100659037338227769512))))) (.fork (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627415068771) (.fork (leaf 138004616012003) (leaf 138004750229731)))) (.fork (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613))) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957)))))) (.fork (.fork (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 139104127590605) (leaf 148707174052606756505026764)))) (.fork (.fork (leaf 148707174052606756505026732) (leaf 1957999)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 69826572574799))))) (.fork (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 149311710749391465442230446)))) (.fork (.fork (leaf 1974385) (.fork (leaf 70926084153425) (leaf 111225898279995991999184976))) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991730552880))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438643)))) (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157))))) (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981)))) (.fork (.fork (leaf 66528305913909) (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300))) (.fork (leaf 112434528969722038816768052) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)))))) (.fork (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664461525) (leaf 139104664330421)) (.fork (leaf 134705544077493) (.fork (leaf 151125025714356761367576756) (leaf 2023543))))) (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511223)) (.fork (leaf 66528440279095) (.fork (leaf 69826975162423) (leaf 113039213253971786519593046)))) (.fork (.fork (leaf 113039213253971786519593014) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310323415) (.fork (leaf 140204310192311) (leaf 135805189939383)))) (.fork (.fork (leaf 151729562424653919393988790) (leaf 2039929)) (.fork (leaf 66528440393785) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736)))) (.fork (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615723)))))) (.fork (.fork (.fork (.fork (leaf 8389615707) (leaf 8389615675)) (.fork (leaf 8523833459) (.fork (leaf 8523833451) (leaf 8523833435)))) (.fork (.fork (leaf 8523833403) (leaf 8255332459)) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255266907))))) (.fork (.fork (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599003) (leaf 16846315739)))) (.fork (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732084829) (leaf 68727732084797)) (.fork (leaf 68727732019261) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)))) (.fork (.fork (leaf 139105067245789) (leaf 139105067180253)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))))) (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423)))) (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985951) (leaf 140204578889967))) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824383)))))) (.fork (.fork (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313)))) (.fork (.fork (leaf 70926621089857) (leaf 141304358969537)) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201))))) (.fork (.fork (.fork (leaf 141303956119745) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4210951))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 4227341)) (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (leaf 4227345) (leaf 4292881)) (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733))))) (.fork (.fork (.fork (leaf 4276501) (leaf 4210967)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043)))))) (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227361)))) (.fork (.fork (leaf 4325665) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))))) (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))) (.fork (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4227373))) (.fork (leaf 4243757) (.fork (leaf 4210995) (leaf 4276531))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4227389) (leaf 4243773)) (.fork (leaf 4211007) (.fork (leaf 4227393) (leaf 4292929))))) (.fork (.fork (.fork (leaf 4325697) (leaf 4227397)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4292939)))))) (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4292941) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4211027) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4227417) (leaf 4276569))))) (.fork (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4211039) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4211055)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4358513) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215))))) (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4358523) (.fork (leaf 4243837) (leaf 4211071)))))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4440453) (leaf 4473221)) (.fork (leaf 4505989) (.fork (leaf 4407687) (leaf 4424073)))) (.fork (.fork (leaf 4473225) (.fork (leaf 4424077) (leaf 4424081))) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473237) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4407711)))) (.fork (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4424101))) (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4473255)))))) (.fork (.fork (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4555183))))) (.fork (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4522421) (.fork (leaf 4407735) (leaf 4456887))) (.fork (leaf 4473271) (.fork (leaf 4424125) (leaf 4407743)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456895) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4555201) (leaf 4424133)) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4407755))))) (.fork (.fork (.fork (leaf 4489675) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4538831) (.fork (leaf 4407763) (leaf 4473299))) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533)))))) (.fork (.fork (.fork (.fork (leaf 4473301) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4424157)))) (.fork (.fork (leaf 4440541) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))))) (.fork (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4407783)))) (.fork (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4506089))) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))))) (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 4489727) (.fork (leaf 1204235) (leaf 1138707)))))) (.fork (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070))))) (.fork (.fork (.fork (leaf 12080021515) (leaf 12214255627)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422911560) (leaf 14227767307)) (.fork (leaf 14228217940) (.fork (leaf 745483) (leaf 1794059)))) (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555))))) (.fork (.fork (.fork (leaf 1925131) (leaf 1138795)) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))) (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576)))))) (.fork (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543085075)))) (.fork (.fork (leaf 11677319187) (leaf 11678146606)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))))) (.fork (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))) (.fork (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14227767315) (leaf 14228283476)) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315)))) (.fork (.fork (leaf 1794195) (leaf 15033171987)) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))))) (.fork (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616))) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 94568200896536)))))) (.fork (.fork (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776)))) (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 116558433779736) (leaf 10201292824))))) (.fork (.fork (.fork (leaf 14698086424) (leaf 123155503644696)) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432)))) (.fork (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11543085091))) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363)))) (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))))) (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 745507)))) (.fork (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579)))))) (.fork (.fork (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 95669054717996))))) (.fork (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076)))) (.fork (.fork (leaf 116559775957036) (.fork (leaf 11543470124) (leaf 14698250284))) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543666732) (leaf 136350985551916)) (.fork (leaf 100067235512366) (.fork (leaf 11677425710) (leaf 12550783022)))) (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 11677687854) (leaf 14698266670))))) (.fork (.fork (.fork (leaf 123156980039726) (leaf 11677818926)) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406)))) (.fork (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900))) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092)))))) (.fork (.fork (.fork (.fork (leaf 109963242962996) (leaf 12080341044)) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116)))) (.fork (.fork (leaf 15772057652) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630))))) (.fork (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 116560447045686)))) (.fork (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 123157516910646))) (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 12214755382)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16308944950) (leaf 136351656640566)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 14227767355) (leaf 14228611156))))) (.fork (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603)))) (.fork (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))))) (.fork (.fork (.fork (.fork (leaf 1990843) (leaf 16643981371)) (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 14227767363) (leaf 14228676692)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))))) (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16644595832) (leaf 116561655005256)) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216)))) (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136))))) (.fork (.fork (.fork (leaf 14227824724) (leaf 14698578004)) (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 15772319828)))) (.fork (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 136353669906516))) (.fork (leaf 15033172059) (.fork (leaf 15034179680) (leaf 876635)))))) (.fork (.fork (.fork (.fork (leaf 1925211) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 942171) (leaf 1990747)))) (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3ffca502898e073381d481e0e078e43c803c9e90f424b91ffe52774467024f81cbe075103b2a3b3c1dad487a125c8c9b47ff948f90a4005210291029180e740e77075b01e140f840f8603e401f291f2e07cc03e703e780ca207c5639501f450cf009e621d914934a49e8514028d014580a300ee647b7a3d6d098a05ae2446a2a3e27641318687d491e08780ee64263016b8147e343e911b387545a312235147c0a3f051d83d6d1dcccaf51edf0b9f6912948d9178c060807db81ff0a4241f96a4668f0f03ca520fa917a3aec0ed00ed7a4270fff291483fbc0ff207d929093fdca913a1d3290ed48790c4348761ffe087f072f039980e8c8748074b8279a8fa43ffca422873e075d83c3c1f5c07d947db83eec13cd46ca13cd480e13cd459613cc520e43c8cb7fa90521820a28a86060fcb51f92902a3fdca28a86061f9d520143b4145150c0c3afe1ffe51fc07f7945150c0cff72a3e8cdc14303074087ff81d140ec80fde43fa947b91f5c07f103fa145150c0c3f1a0800d1eb42054fa185cf2326da3708baf031103118188e0e9603b503e7c0fbc07e6639501ff90cf051d7077ba13140b5c0a3fa3a14394021e01468a39e51b945a3013182a632b0a8f860a3b051f03dfd0f6ac37e0270b0d850cf28cf6433e219e819ee0cfa034501a841a8e0d1e2572045fc7bb684fc95990b5685c1040068d92203c1d1e514543030e7f85cf2326da2e88bae0304818281d9c0f9a03ee01744174e518a03bd213140fc8c72a07fd219e00b5c0a3f253e22c6c0c0c0c3e4360a3619163e067a067d0f4a50cf20d76034d01b502c8c473403df214585fe604f58f4107e4639503fe90cf004c6058d818180878051a061f2f0790d828d8645a3019e819f40679034d0138109c2bdc50a8f4a7ca8b823e1ca28a86060f8d516468b39459508008b9e454f815400aa20606a2bb040042048181a8a2c3af81f4e515e47d3132d516ac455a1f4d45161f4cd15a28a20fbf8322819e016ac47c302631452c0ee8851a021e13d59278c86cc433d0355c16362b6e147e4ac242a5145190b20e9ee8f872a12a28544fe146c06749c4b092f42530399e6fad1f0ca1f08672033a015080a8813c643662366d0cf40cfa034501a601aae0d6e033e01af0a25288ce072f01d48a1f83afe8f8650fb63ce8f079168c50ff426314470a22e0eda074d81f481fdd30960c9c8cba065d81d201d9f2f9e9dd0064e688814435196e065c076b4be7875d01f100fb12f560800892e687e2233c08d0075a07631440516364848058f8604e1db43a792938246a1ffe074603b282c6e5b44dbb81cfe0ebe9bf9040047ff94371081008ce03ad03ae81d8c0765476783b58098c0ebe63950f0791db4cf5645a3019e00a284a554547814680a2c0518074f23abd89d81d5a0802892f47ff942bd104c08d6046b82368128e04a403a901d990ed2076c020602078098c0ebf63950eb591db68b46033c1430095f48dc6436a038ba098c12200b480761458f82e7d997ac5c9036a01b700e200e26038d01c9487268a97043f11e8c3aac2e7d0c9c8fff28422178819740cbb03c802edc0bbc07f8426301f958e543ad647fda2d180cf0509b428a5099a84c21468163f3e7e1dec8b1f27cfa18700a2c051807bf21ed1a10a86d1036801b946040375760068371d0dac0e3b06074a2f8320ca498497a19391ffe503345b302d9c0b680e8703c601f601fbc87f5026303f198e543ad647f722d180cf005cc438aa1c591c5c8e2f4368836980da806d6036801c440e320e1f036e037181b7e505f058fd0468200210058f860514054b828fc14760a3e03bc23de90f64843c02d20df907a1207e948bf9311511b6047002cca20596758841e0423087ea3e1940ec0ef08b1b181001255092cccef0b87b01e809ea3cee173e85a403f4abc41860405e64319017b82cc53f4c9f3e851427d093f5d098c4ee826fe31ca89c0a8b46281322c6e6a0c24bd0c9cd0154292014940fa007d2433c014680a2c05180773a1ee10f5cc4ee181001905241d30950cf0500f60262e9f19f70391e125e8b9f6480a14680a2c051805478152809e804f527f5a11809fd8bc06590e0dd74227606d403b8a1dc90df206fe070d838980e4a4b4402c90ee95750c064115c7224385cfc0bb6159f894e9aba4fe9a7f408b8c16373eca780cb75d036a037180df206fe070d838980e4a379a05cfa1dc50ee4c8f455c72190417eefb421ffe07fa03a303e5a713d1f0c162e411927d0214509f424e074263016409a5ec72a2702a2d189a824fc343e84ea2a612a19e0173e864e67da211889528862502ee02ef8949286d1028d01b4060401df29f62051a03be4ea285cfa193999eac2cf4547813d00c4a0c4e02ee02ef894928516036881f011bbc0dfa87df4e060f114e259ead4f9827c9a1d400f08079027031384279341001080c0e7603a411fd679353e391d7407c407dd13896793539c49f148ecf27134e7085cfa19391ffe4e2527ab337d1182c0c17030603068197607f847fda13180cf007e567b0a21989ee40ef658102369d0da847c381d747c327b18dfcd1636333a258901c5589244d66036881ea91efc86f5022c814d44efd1f0c1634fbc29eb885a407ebb1f0c9bfd3d5e8f860ef6451f8797509ea4f391e7f4e36273813d45131c0e669c11092f432723ffc8f864f264292014981cec078407c381f101f2c87d003e9337d1098c4e72433c02d189e708a3f1d14213d40f328b1b80f50ee742d203e3d163647c3203d03d1d2ab847c30df621164670a8715451d81b440f7086f51bddaed187ff93c880ff407469c53040145cfb1f0c098c4f0a454f82a9c0aa80556073d83c381f7c07e066fa339c90cf00b46058d901e81e6c84f5253e228fc94d41dd6173e864e6774a18900c4a0626079383eec0bb80bbe07ff337d10cf00b46202623f399dec8a3f1810240a2524c1df10b480fda4200a6fb1671a871642b283698718c8e1f041d010782cd53b9d8f86e76a08008b9e6755a15400aa205d907dfa19e09db68b4602d70e7f43ba43e99163647c3276502b691aae8d5b433d033ec1a36068c0a8692a51147e0774421e045fdb8bcf3ad6ae606d4036e038980e4a317803ba216900fa8bac91d65317240e2a87164368836980dca06f0070b038fc0dd40de70385038f89d5ece4695b147c31ba5338e4152e7ffa8f8647c126f7b37909ce4cc25433c02c6c9d4047c319a5cd8b9e032dd746438378115b101b500dc00710071313a549d26ff268f8630207e3f04014497ae1ad2ee63788038aa1c590da20da60378038fc1c9c06ea0385038f89cea8a97054701524147c48901d1492b38138e05c121f08e31908380464422c11e5a52aa2a3c0a952b6a9bfa8b469be90400449723ffc08100409024f01d440eb40eba03b2a3b581db4cdf44263019e0168c2b702722af0196eba321c036a038981d7cc7b5671bac0800b48076042dc017390e2a87164368836980dca06f0070b038fc1bce070a071f12b76447534bd8f6ace374244016900ec0ca331e94a1b500db84e390a87ca55854b81526640cc4e874f43ffc162e41192718a2c7c3b2d38bd131d38221ffe4e2c458f8f96858f83ffc0ff4078e03ec81f6a571d1fc41ffe4e13454f83aec1f0e0fae03eca3edc1f7604c607d322c7c9c288b4602d301dd1302716c21636ac0e8e540ebf03f281f900f103fdc4302839fc9be88b4607e74dfd8787cb7f99a5cd17a3e1c7c087ff92dfc75ac07f803fd03e580fb5337e09eb33521f4f32da1ffe0fc747d381f941f8c0ebf07e74de783a54dc19e0f03ffc1f8e8ebf07e70eb580fca07c607e3039fc098c3d90458fcde4a65ab3791162f34b6168c4ddf43e2b1ca816ac1f4613cc47c31e0f03af81f4e07c603c481f901cfe4dc5424401318304a8b562611219d0146e3d010ae990f5472dcba1908bf90f69200c8866379547c30a1d130890ce918d20802892f47ff810440824087f044381110088a04a5072f839dc1d1c874903a603a689b5a8740639502d583a7427989b548b1b0e8147c319a5934b58e5435ce43a7219e0098c4d9c42d201d091cde8b1f027a45cda3e1859189b20854209e321b311b36867a067d01a601aae06bc96d147c3199d111585c548abf8f6d4d7243e9219e0098c4d830773a28fc163f32d2080285a407c7a3d1d163e04590df6213d070e807154717a1b440dac06d006df8209d75ab1e8e8f864cbf65f3819e066744d574244045bc0b4804c626b2929f10a34fc6e0a280a97051d810058f863efd5f9b11248163e07a247bba11648b9ab87472750b9e464db1f0c098c42cf0b23135090a280a3e1e6c21dc57a6c4361577a01a610c408c3f433d030780c200d763e65149794f9040145cfa2a9c0aa80556073f01d780f8807d807df02ee8177e47c6433c0131894d40775451fca6487d383af88f864d251be483afc0fca0740266da2d1a682419c80ce8054207e7a3afc0e804d1945a3016b8287484c6058fb9fda66c1336a61343ffc8f860e8e03b281d981e3c07da2671a1508278c86cc46cda19e819f4069806ab81af01ffe4b681f8f4cff5e0f1340016ac3f3e146f33de8f864cf9261131ca87fba8a366f2b47c31aab943aa3e190060c12d33a50fea4cb6639503fb90cf0ceb20a340518028b01de10f6490251ef54cdb639502c7c99bc87d2433c338587ff81fe00ff40f9607ef4ae3a65fb01300cf12b0a1f9d32da0fe407f5996d0fff07cb23e6c0fa132e6125eccd04b2ca251894dc100539b68dbb436f21b441b4c06e5070b0379c6fd28548054b05b3013ac8827444d8de448f041d381db530960c9c8e2e03940f350859c1d680f080f8707e301f1a659cdc2dd1453098163e4c3a4244014688f8604c6262aa21989940860003028455929448678035e233e81a3c117f988d040163e18f6412ba64c712612b0f740fc2cc8842a4019d8200c8e4e4727a1b441b4c0dbb0376017042124c625656f211600858e4ee9082ca332567a15240da806dc02b881005125ebaca63efa1c550e2c845e022c022b80da20da61c6321b940dd4083a1777094e8200224b98f860645033c129f514760a3e07bb21ec1961648461e692df9022fe06986622a19e811bc048a023803518094488164533026b80a8a84fa142d49a263e1818000c0a11564a51219e00d788d7b467d033f81a3c067e08bf8ace8961f2b9a0800892e63e19211879a4b7e4034ca34d919ee0cfb035143eb8263015c40eeccc2907e7a19e0147e4a7d427a8d5d05c62400d261521800962acb4896733c268f6b47c303228181631a419d25f3c3ff80fc00ffb98410fcf43033b76826303f3d13cc4be725f7a21988f8611561ec832fc4980e40de4244016901fb6bdbe03d622c7c8b9218132567a1b500db80e262412cb9282a402a6c200c8e4e4727a1ca10e5486d106d301b501b5e0dbb03760369c0dd00b1b03d62fb54163e045903d0b1230232414688a687cde22ac3d905feda14500a3405180f9bab9b2087d1f0c0ce4054209e321b311b36867a067d01a601aae0d6e033e01af097aa4bd60a5112da07e7c2c6c7e7c2e7d0c9ccbbd460b0305c183414a225e6259183f2cf3647b8004e1427021ea91efc87b444cd8135897200535079fa279c14b410aa09d50b9f432732e6d178e06250627013189752077c4a510ace85d283dc0027023d5d0f80afe5026b0e32566aee9f2147e3a7c4723a1c990da20daf036801b940dc830201bab81ed91f9c94a2553514a225c72ace85d283dc00270a13815fca4b90972304598fbf155c9697040061728b9e820022e79970484c60b230aa6879b204e142702bf949528c2e52ab90fff0263016a1ec841005173e8fff04cb8133013340734075301e181e360f1e43c901e54081a081f05dd8178096d48b4625230eb583c4d2918163f2d928f86164602702f36645bd2d4d152e054c054d02a388f94bd90451f83b791dfe878942d203c59959e86d4036e021f9e72d2d450cf11f2a969c04c60ab9c841832292d2909e204c6952904c60ab9ca45836a038b80e501568216705b802e721c550e2c86d106d301b941c2c0e3f0375038f9d31c1005125e864e46d38371860400496424ab2c68964a08c7425b010b8104ec005423a81b95277c86d103321c148497a19390dbc8dbf46d301b580e280e2f02e72199012b616fa08029eca041f100017a9e11421934c2e31810400da3e1819f92c5ecd2e14760a3e07bb32c243d8434795dd4baa21aec8d77435e235ed0cf40cf7067d033f80d140690034c035b81a8e0d1e033f4af48200a24bd11ac08d71d488e9f82d248538200224b91ffe47c31bbb30fe41234847e047f01289102c8b4e42db014a1e674bcb528d6f4a608fca2321ffe47c307e3b2b498e5513c2171c475e151e054a054b813d009eaeaa671404409454781528152e04f574bf0fff07e3b1ca87fb4df4160c41005107423de125cc7c304ff2237808e004a2484021a3919ee0d477b9d0b9e464db21050c8a4a9445d7817600c440c460623819541d2c076a02ea019480fccc7c3058d818187808caac24640ef7832731f0c0a34043c02d201fb1163e4a330c098f4810da806f9037f0386c1c4c0725178830d541efe8f5661cd90e380cbcc30582ef040045cf329fc94fa8a9f02a8015441cf40f0f03e103ed88f8609e607d32181895060b1b6e9505901d8e81e9178a2edf68f860f078f8309e60200a2e7d911a4a554553815500aac0e7b075d01f7017740bbf253722c6c7d3d04687b20ca6547d3a2c7c6e1886d403880389a3d843e9d8f86334b0b23129610c8207ba428b0f4d8278c4456199d0fcda235d29250da207117441040145cfb284d132e04cc04cd039980ea2079105dd81780163f29160c38071c0723a5eb830307899e9021b501bee06fe071d01c94945c87894327218700c0c0c0e1ec821931193485a4078b2bc291c9cc2ff4368816e8e0a4190432643b790f128606099602c6c944c4a1e443347be8497a14580a300f0643c0af4e4129c84767a6f47c31f8d122f88f860afe199d111581dfebce2429a911ac7835240493428b171e9021b501b4e0dc606ef81bf81c360e26038d01c941cfe49ff03bb2c080092a84964eacc7bfa3e183af80fc8051a24f8221985674867c433f233e819fc0d9b06bd84f1829451f1e8f8649e224eaa45fd1a368d1e433d033e80d30067c035e052888f6ac9d60f4d47c3061d04f190d988d9b433d033e80d30067c035e01e997d888459790949d20e2b9263a3e3c24b9125e8b9f464da19398f8605711796adfcd0b820600038aa1c591c5e86d106d301b580dca0e0f070b039381cae0dbf02b81268c0b243a951d4310c081eec865e5175a1799908c3d361754032f8860a2f1a0844819650f609c090533825390a8a84b12f433ad40f4d3efd7b210e7f075f01f9093308b1f1e9021b501b4e30208f730776428d1247d10cc499260998e4ea49101e999318b70d038d01c96490419398f863f1a23da045fc927613c61f6a83cdd92dc0b1f1e9021b501c360e260392924650b243a86032f325d492a4aee32f370d76433d01a60752a0f7661828f3483d851f0c92cc86d4070301cb07a40b36e21d84952839282c7c1936c7c324a3125491aecc3b0433d018400d820659422c8eb29187e8ccf038aa1854773286d16fcb494b46c3233e80d342e941ee0113f07bb51f0c187e8620460f018417c1424bd0e0287044bc821b441b5e06e5038c01739173685ba581f06cc46cdaf4d80cf40cfa07bb21a600d8206bc029a8138509c0b7011ecd03cdd0f608a5a054f21c050e0886d106d781b940e300b1f6fe505901e2887a683002f25a48c218005c7e0b1f1e9021b500e34bc9a8f863d9059a58fbf5567413c65e9b01b311b368f7643d3219e819f40535034c01b040d7804e142702dc047b340f375f6087b0858d9231c919841fe247c21d8191920e9e42d2488fa47b2219915f5232491e7223e0b21082a0c0c0b1f1e9021b501c360e2602c911f0c91c085a4028d0fc688f860afe1d4a83ddd7a6c13c6199d4492a3e18cd2c8f8648d5057f0ea540ee4c456199d0b8a90a2d117a8f86054209e321b317a6c067a03b92355c8762ae3a1d1e0ece2462a1818163eec76909048b6457d077a4303010f0163e3d20436a01c961c7c4f190d98bd36033d01a601aae04e0645604e1a1d702c7c7a4086d406d381b700e20071a0392922ae447cf8ee1d5ceb247594c7a1438aa1c591c5e86d106d301b580dca0e0f070b038fc0dd4070a071f036fc912005701d6a0e2000b8247df4587a11600ac83a6877333a29748d06067b2105b89031092e464da14840a440a46039d01d640f0a0f8607cb819440f8ac8724433121f115ae0ad67b21487a6424149b87c7321d01dcc85a408b7a5279ec85211d0ad8edde90d40f8e6423a16901dcc8b1f0c0990eca16742c981636484807732193987643d90428d02c7c7a4086d403928bc4190a40f6f642983d6d18ce4305202ea18f80cbcaec785ff434308010b9f57f5a1904507c8bf703180319c2f48927045372ec7824447a2a1d93d9086a72353d0cf40cfa033cbcdba3e6221988f96480c07df81e581d3607e007fd01ff813cc0fcf458f8f4810da80da7036e03898604011562087af6410b480fdb62e4920948fbe84590f5905b802e721c550e2c86d106d301b940de00e16071f8379c0e140e3e0200a24bd78a205c104e391ff0104e841c041d91fed08c8ba4720390400433a1201d0814472a0f110b9e6401a2ebc8e541f9a173cc7ff45d711ca83f251f188fe247f58fed42e60803040145cfa20e8083c3a2b240505718fe50400440791ca873fc455a3f7410010812472a1d7d47d123950f6418a308488051b8169413cc07e163ee22c5c7a4086d4036e0e37c0802c5cd5c3a40bb9f6a83cdd0f4cb70c436a01b7008b20b1f1c3a11735089821fa1f4c8b1b1b48a27980b4cdd228f908f0f079731ca83c4d1f1915f4ff6dec842a7c1f4ec72a0fc10762078bc2fea3ce8788a395479d9591ab2e858f84b8d3ab2092f4f749f89a101a2c7c0c00eb02163ee2b67fb6f39e1a3ebdbd467f01b389e3419390b4807d559c911e9c0b9c8598438aa18c09e0c19390b7205ba217f865e822cc78085adc20085a32f2585cf23cf80f40176a08008b9e47ff82638131e04c8026501cc81cce075003a901e101e1c078c03c723c7c0f200f26079381e590cf0060604f311dfd0a8413c64366219e80d30dbba163e1196098c477c0a884778828a028fc6c86843c0edd0b1b23a10dbb90d308699434d219e819ee0cfa068d81b300d440d4f06c3030fd0c40c74b421e045fc8e5e0b1f23b0a2d19d04cf4810da807251c3aa326d0b48078a578831d45197e0611033103bed09fc07805e03bdd7864da19651dfc8cd7173b0ede43c14326d0edc85ae0308019651dfc8cd7173b111a83c1414680a2c051803b721e090f0085ae02428190489d8c4e205370c0805596ba260df206fe070d838980e4b0c021936853202a2a19885db4196608008b9e47ff819140ce806042385a2638131e04c803990399c0ea40f07078703c5c0f18078e478f83c981e4e04c6238781db9146e05a6058db6a2824402798163644f387750c9b47ff90c188ddc8621032a832b81d2c074c03b503b5c0f280f9f03ef01fd00ff807f9637883bdd098a3c1e45a30a63585b4416f04f34186851b8169872ff0b821ffe46d8430403a3c0e920ece03b401e441f3407dc03f883fdc1fdec6df2163077a82628f079168c2987616d105bc13cd061e125e8fff2163118dc8c74464c6367a12908c681d9a125e864e47ff91ab516cc0b67074381d141e3607d807ef21314783c8b4605a382c6c8d7484f1054d813d48b943cee13cc334b235982c7c7fc28b97541db020828a028e80a3c0f7a43d92fcea03fc3ffc8c6807f803fd01d181d1c0f1e07cb01f68783c84c405a302d1c0fd489e6051b11a648cfe8a9b058dc40d87ff828e80a3c0f7b47b331a487e74ff8a173c8c9b456b015a00ad23d361e6921a610d328d36433d033dc19f60d7606bf01af81b2c3f4d1fa905daa26a82c6c125e8fff2327a21986040bf1a036821b491b4e86d106d301b500dc206e9037601bd81c8c0e5b06e70f6f46f923ed5208e01e790f5084592322919250c9c8fff04a7823b811361076424a212c111f4048505bd83ded0cbcbf470533014e0186c16d32a9733d507ff8fff03d443ffc0ef287788c69094e453782e38120c5b52152c05460497a29782f50894e42e41100d0c840906045b2ad787ff81f208c681f2a1ffe0ec603b2b1461098c4626439e03adc0f0c07c403e803b9d16ae4628229a8f8f84f302c6e1004279a310c24bd0c9c85b902dd126ca30081cc01d3c077c039883b981dec0ede074f81dd48c2a8b4675ad0b1b19a59043d146c16461f6a81520200c8edf43b82393d0e548b1f022c836981b5e18131c5d21bb00dd112320802892f62ef91709119c08d6046b839781d6c076903b602c6c16ae3ab045a381d85163e0a3622f381251124e8a3a028f021980eb0c1781d5d064e4370a371920d286d1036a017081c9c7bae0802892f443f8221c08880e5f073b81d281d340b1b05ab8eb59168e074262e7a2c7dc5d51730163e45c908c904f5039b228da03d419391b768dbf436881b581c9c0e2f79ab0b1f22998e8688b788eba07c345afa2daa1e140f980b1b05ab8f6418400a62a8b5e875115b80eb59168d14ea6040fbfe08028b9f62afa2a9c0aa8055602f283ee8783c8b4605a381f5516364598428a02a680a3c2c1847afa1b501c4c334b0b23456c851b01e95125e84f422b3a21987e3445814803239391c9e872a4368836981b5e06e1070f01c480dd04114024a21665120c4a0a125eac18603d01b501e6c8dc6037c837dc0e200e2622b603d7d08f20a5a024a21665120c05ba04a730bfc4d644d6266743f361fa38ce8d090a1eea207486d406e3104410dd08daf0395040199e242c6c75ac8b4605a381005173ec539229d2265c09980792078b228d8821e8548054b02a6c200c925707272393d0e5486d106d3036bc0dc206f60374102c88220878144330fc685de80c3f430a813b877fd080229c42a6a087d14d885b50ee61fae8b4775ad42da821f0b9f432722f1c0bc806240312818980bb80b5720262eb59087c302045a381b410da48fda4368836980e0a0e1e0389015c40abc059a42e0812442d0439fc0eec87e5075f81e241f4e0fce03e301d00098a09e6228322a6c87768b461f7f2c08108c4604e8a009006439421b501b4e302065c944fa227c22d18163f13d60a6a17250f610514227b82d5dec842d186ae8ff6e665ab2557a410b460b9222d1e0fecf079168d132e0c82048589c50b9f43208121489c43020024ab080d0dc2a3c645fbad0585cfa1b410da4a3bf436883698176c06e10723837ec875a84944503286e872721ca10e5486d1036a036bc0dc20da703740c081939415c41636333a19a58f6f488ac4482223e21520152c0a9b02a70dd9919dc3af807272393d0e50872a4368836980da80daf06db81b841bcc071e072381bb01bf60da703741121474fa040145cfa3ffc0c38077948b78fb547e6c07a843cf21164891808c6624903ded0c823aac043f220ec860e8c2745ef82f6864bd0cd588bc2ed14b1522abc7fa8f80a0802892f42260226c104e894e42433ada87ff8ebe56041100a1ffe0514051f8da6c0ef2917f88370fff223c2131088a41de61ffe400107ff82bf888a4077962382145a23743ffc88d80f7b623507a89b4d9117971541904090a053522310c0805596254c52a3ae36836928efd1b4c0dfb29652ec905cf21881187e8c1e02fa042197c04534a173c8c9b46b72df146b7c3ffc0b48116f08bf81fa90a3444455d6ca37390da8407a03cf310943d451034125c892f464da19391ffe407a03cf21ea1884a86d406e701ca00e5c44264299029bc0a6a053804a723ded0cbc894f1e9b10cd55da28cbe02512196508fc06685d6f440a2f510fff03928bc417db23dd707bda3d99866aaed1577a441387ff828f814760f6647bdabbd079a4aed1431021a610c200c1e033d035d97c143ffc09ea407a0f3d063e880704014497a119508cc8458045712dd82e342098200a24bd1ffe42071bab81255092c8f66428ac3f08200224b908e008de040b21289135c162c44fb84de91f50f7b8200a14490a22885f09b9068c048d223f808fc08164251213400a500545450709fb8200a215c10b409db81a305a51e808e8661e441001125cb89f02482dfb048fc2e791a368d1e433d033e80d8206c8035e019210c928c560c290ec542ed4100156743c581c4f8205979f2897b025e045fd70220d1b48e2019e88b5ce871ec8428d8bb1c18107b2085a6821f076042d203a796040b7820c0c1f1617cd0eae1aeca0c40d7941fe1cff0c9a541f439f8366236691b36867a067b833e80d300d2f035e0138509c0c27d09b30b9f430e0179937aa303a0c7c0c965d45aea190b840e5a45973718830307e69788305540bcc8c7f84090f9a86473dd703dab0dbc86fc04e1427030d850cf2867a034501a840d820c3f4310218541836f7d608008698434ca34d90cf40cf7067d819e41a360d46035101a3022fe3ddb5ee72eca853d8151086c04361434c21a651a6c867a067b833ec1a360d46035101a321ab4ecf8200419e519ec867c433d033dc19f4068a03508351c1a3c15427bb7040143272be350c823ba544878151814dc0c964413a18c018ce1270432f305dd0b74089b047b3afb9bf20f3490d308699433d033dc1a8c06a203631064d08e0048a040b226b850b4100109c284e057480f3657c7609ae1725835d91aee8816433d033dc106e0d5706ab02b6d71442b1e173c8bae03f221de9831ebd90428d016900d828d8647eb219e819f42f10433c81a6809c284e0618681ef986182ff31e7d3ed90f53040043df2f75c135c1bf51ecf04f513af076285fd0b9f4318814b9eea42e7d18fe9bde090aee966ea224be125c8c9b47ff82d7816be05b002d903a180e880ec7078d01f240fac0faf03f723f7c0fe00fe607f3824d812760650065390b7c3f14215e068c267c133cacf21b4e9567436a37d082633d90a16683bbd098a42d72169a40190e50b25564e70b4602d70f0790c081fda859e07f643020279a087c28fdb9fcc081d6041220116e04c6216301fd9163609e6858b060480bd0645033c10944087804004200a181875ac8b4602d201fa185368514054b828f8147607b143de2f3496fc80698434ca20590cf40cf70423026b811fc0cff06bb01ac484fe8562042b22c7c6ae61bec515f21144104e8e2f420e179982002146885148d7646bda19e819fc0f4e434c019f809c0881644d701ef16e1886d40392bed9a132909dd0cf406980270309fd17cc09af03de2dc310da8ae3a173c90440bb5040045cf210a809b00adb45eb85da8200219e419fe0d06040b22bf86e1886d4082202e790bb4b4a805f301360571c07bc447f0115042b410010d6086b14359219e819ee0cfa033c834580d320688040b2aa6809c284e0426c011d07d00842802a2091a820a010e80c0c3ad645a3016900fd0c22b428a028f8147607b143de211c009a037e41e692bbd00d308699469ba19e819ee0cfe06bb01a880d6206c6035702e790ab01044056da31680bb4850042fa0150061fd08911aec867a034c01ac00a342f4509c3051a05cf308380bb48be61b86810051b4e07251175a209d0c7c0b1f045706fb17732b874576381c55090c387b4368c1458947a1a6519ee06b120893d1784110c360ce337d06f1b092f44bf813084a742fd82d0c928c5004246b5e4b0b2620fea181a08cc24bd0c9cc19642900291c0a480525029301d680f0807c907cd03e6c1f3e41bb03e9219d00c0841d920f3a1450152f077e83c241b447032a6090da80478546b0a9b051b0cd2c2c8c41d1437aa3d1d163e4d9210cc41cb454d828d8604086d246d301bd81e8e845904efa276d0c2a04d67a430a361f928fc680f32b020427a81b410da20701054f21478147407ae43dc2fd1d3e4afc660cf00a3f20d9ac0810da086d103808dc2c54f41818835a07ae428c0cd2c2c8d06ae08f20c674bcb0b9e60cca4f190d988d9b5e9b019e819f407b8434c01af009c284e0554d0f8ec0f5c85da45e72d039f6a85570163ee89282a4417b1ecc4191969b0316955f505f882fb0636173cb78e19374186476703fe90ce806041ec8228d9fe4c326d0c0c410f5ec8232b80ed407fe451b41158a8822be851f82c7d718d05bd200cb2550e513f3a7e8f0b9e464da1888173c8c9b462381ed55fee1e8282c4064e581021b411b4e9813436881b5008c206e906e701ca08216197a0b84302043692369d30268da6036a022fc0dd810820497a37381c5d0432173e8632152d859a85cfa19390c100c17030601e400f9807f003fe104c10c8a0678051fc144854791e0a09a818181ffe355745a7a35b91ade867a067d035d80d980d8609e30de2c2ab89536604086d0436881c54163edfce1ff686041aabb0491604086d246d301ea91c2e0b1f02e0811642c55046c46be401d46e321b5081248a9b058fbab5851b3f38854d409283030fa78497212841d1e0e96665706747f11092f4248823b824e42cfe46aa24be783cc09244334103894105cc8497a19390cb405b91b91a2e18129c8530750140fe451b07cdd1e5c0ffb6ae940fa43c281f306ae83b9a173e864e607322f18182c0c17060d03b3c0fe00ef647fdac0810ce80da7436a02c6c80f40f3f427a8ce783d55038d0ea235741d3d40e0478d0d5d0777d03790ce9037681b60f2e1aba0efa85a3902e86ae80eee458f8604c583086d4036e02c6e065c1005173e864e430e010b010b6e1a280f4163c206306fb1272903020b7005ce4717a1b581b7e3a740200a1dc108b2387402322107043f41005173e8997026603b791e2cc09d058dc0ae8497a11e47a6e170a0929407a03bf213d4163e092f4df621c551c5e86d1036b01b941b7e0eff5e712116414de165108c9051e051d01e051e0cb7e41e692bbd00d30867a058d8f4b5fa3d01e50ea20785078d01e481e5c8ede433a02d1c146c0f16603f2147814740781478322c6c7e74334b0b233f47858d901e80efc84f567893d47803340611f0482c7c80e43fdb433a0fbf877d43b3c0f9807f0077b23fed0ce80b4707eba8d7c56088dc6458d8cd2c0da816460819afc94aae428d83e6e8ffb7dfd05a676ed4059464b22e1845d81c96125e8c964723a1c950da206d40372839381c5c094e5bf9217390b743f5e173e864e4312018940c4c0f2707dd81770177c0fce6014900fc71428afa08028a9a054d819e01ffc86041e0f21698168e077c47ed2125549ccb3d50370a2e1808ca8466436881c4425c2885e0b4338a1200b900701ffc86041e0f21698168e077c47ed28af91534235f5609061c033c0e1bc819c5919f92c1695e81c24bd0dc28dc6436881b501b7c046542332ea4c096c4b86125e8725439327b950da80daf071701b90f65c1005125e8475041f1112827a07a88200a24bd0da006e559f104014497a3ffc08b208c65ff22ec21168e369b03f52fb5446be2b0443cf21b850898089b03688209d0dca0dd702420253914deeb6a08b2123608cb369b7e8f35ce45a382c7c679e1fa625441dda1ffe3f1e7f928ebe56f0219e064e60eda42d30e9e85cf217d409c08698434d219e819f40d76036603618661e1882125c8c9b5f7e8fe210a420522052303e5c0f9c049a049d01f151dccbfa41fd5822dc7f58867a033c835d87f5e8cfb069b0f3641edeae371e8d0fff034a01aa0951c3ffdfd343ffc2c8c8877033ca19e81a4e0d4e25470a3f051d014780fa28f6f47adafe652c8c8877033ca19e99ed4df9079a4aef4034c234d90cf40cfb06a30abbd0b1c0c3f5fc58f80918aedeea173cbd2402fa8a1785cf2326d7ed48622062301f991deeb2731fbca59190cf2867a03640a6506b401ffa0800aaeb451f828e80a3c07fe47bfa1ed5191e86c846cb219e819f60679069b3b3e85cf2fc017eb685d105d384a510ef4be020360a19e80cf216461da18c9cc2a3cefe67ea68eef5fab01fd90cf0d6820c8a29905ecc3efe99723f3782688315c0bd88c8f4307173d864da18e8135e0c8f42fc218a8f98cdf905de80620461fac4a07db88698469b2f8090cf40cfb06bf836599864dfac7aa016467e330b1b7e3f0b9e5c5121b051b0c867a067d034b81aec069a1e6c8138109c2be3b026ca17690ac20aaf15b70b9e464da1390789e2f40187430c4915f2fc717a8e55722c8c3ed52ab93e08173d0c9b5c512dcf87daa06c14361236195de8067a067b833e81a5c0d7606c701b300d2c06c6034d0f36409c084e15f1d8f6b9193c0c7a5a87077659398f825575cf7e87de4ab3a421e01f880fc807c5197201e9966968b177d893ee019723eeb9c668e2891b0c8cfa034d3ee29e28216981ff407f603e882c6c7dc6bdbd22ff3e320270af9f8270419e07da68f971f6c07c58270a1381135ca0960a6aede616363ed50b1da2be83090f13c3104fb09162e0b1b7d8b04015dd2a2438121e0827444d0e8bd151e054a0bd2213e4b1941e9909e81c5a20e33ec078a10a5a677d0b9e42d20fa89568c3eb75f05045fd5d9abe051a37092e464dadeb07d58117f45af816c00b640ca71e9322abde9642e791a368d1e4b14a19e819f40698035e013817c9c176a7c123e9f4a8f22be849722e791936be320270a13817cfc8b5f02d8016c8194e07e85f4022f980bea09af061fa1ef11e9c86c146c3af13c0a6a2b8e433d033ec1e7486d4035301aa013cef6f26f583e4e7a4d040045cf2326d7c7637ac1f242f9380bb48d7646bba1af10cf40cf7067d01a280d2a0d4e06ab81b041a5e0d5603600366c0c40be5b056da10a87ca088164563a1068185e091a432ca1421e744100119368837040b210a071440612030c22469134c8cd76ead0400421504d9820022e790bd20bd70269052d5b9941001173caed1061fa80140d82867a0697035d809b285da421502f5c56dc1001173c85f505f781360413a2005056da20dc40b41a610d348d36469ba19e819f40cfb067f0346c0d2406aa06bb035fc0d980d4f06c301a300d5c0620461faf8287a5a3e0b0200224b9173c8c9b5f01218610bd00cd7066b02b6d0a8a8ac74427810a4123484b523c93e03173d15c9457d0a97457d0679504ea58710cf405f5242705d0661f0b9e434c21a690cf40cfa06bb036182528176a0fcc85a603ff219e02a628afa0800892e5ee5a1b500df20df703928bc417b983dd707bfa13e00f6a89ae1ee90205919ec867c467b833e81a8e0d1e08bf8f76d091408de511b091a44ff211f80a5041ae173e8c67052d042c117bcba66133604d003daa319d232426b811fc8b2e0a6abe361b9c0728039601cb86eda33125d370400451f028ec1eceb7070f7d04e15ecd04e0827a07ac9ea70c9b8497a37381c0c0e2e039402a792e740a4e04a72151509620b86029a2333db91c10011936a609032caf690102c84d94269018e018bc323e08008b9e464da1008109c042a04d322c1917ac0669191f0400559f0b9e854d040191c9c8728439521b440da80daf6ab33ce743390152015340a9b0803219e01c9e872846d301b501bf60da7038d0f5487aa809e61ea88b8fd10cc3d531eaa8f0781f9e87e205cf2f078604007c503bb228d80f4cba191e808f16079ac0f765eb1a45fd1a369629433d01a600d903d3d09c10b9f5e888247d6e1486484324a23e80d308c6f033d0289d0d9804da15753b059e0f07e69e0f0ebe9e0f07e49e0f0fa79e0f07899e980b9e83688dba868da347d5cbe067a067f01b040d9c7b360cf2867c433f283190cf40cfa067f01b041b360d7b6f150649432422f5817dc176a090405360a210a5b282706cc46cda19e819f40698033e3d04833f2827566ace9fe6f2030fe183c10435341862086e7038b80e50dfca173caf5c0bb50b9e45f382fb8561030fe1c0c0e2e0859a2e6d125e864e5b8ca43810ce05d660da80725064d2193118cc063128e506c846cb2365d0cf40cfb067f019e41a6cde5a1a368d1e433d033e80d3006bc79b306741be4b7958345234693740067a067f0365c0c929b9833ef092e45cf21241123e88df047d812891a36867a0364048a80c9085da45f3917c8497a37381c5cbcc60cc41516783c078979c3045904eda5b34232c1165c5e43af80fcc0fa71e5621450152ef3361aec069a17490b9e83b9228ec77d4ec5174a41739173685b9269b04e04270a26b8135ea0960890255e0f8a07e403f10f3110ce80a8707e7a28fc71561dda457c886603d32279879728a3f051d828f80eec8f765d7107b0820023f3d74323cb003bb228e80a3c0f765d8587b09b8621b501b4e0b1f78833c2604f30f1390fc43c50443301f140fc807a6427a0f2817156f08a78448400491b0d5cc6e188459036a0377c0dfc3c6c1e2c0f2110d308d36433d033ec1a36068c08bf8247d092088fa1dca83dd908fc08fe159aa11b840b4100509c0ae94026b03dd90a6a3b955c5ba10b00da2082743728375c0dea0e4e072d0e321089804f05d78a1191186c2ee30e42baf88497219e50cf89551433d033e811f4068a034c035381a3c3b950270245fc1eec85080248211f80a8a84a9566b0d76435e219e819f4068a034c03479beb4e8a5d484574d15f4bd017f741f140fc807e207e7a19d074320b1f1e162ace82ba607a65e1588af908008401422c8f0c40fc2bac91d65238bd745206d606df811910838082744230e31440b41005722a841c02e085bf02324c0883bb4369d0da837194870214e0bb0414680a2c05181e10ad5d03bb41dd91eecbc050f610b9e464da3ffc76ec86210311019540cac0cae074b01d300ed40ed703ca03e7c0fbc07f403fe017500ca407f94263054c5e024319ca5641641bc6cdc34812cef990a283bfd428d03bdd0b5c0a360ffd3bf7028d03bdd6ae82acb1dbbab1f8803219e01c9c8728439521ff90da206d406d7828dc0a3206e106d381ba01dee87b55d57375784f30eeed0ce40a9a0803219e01c9c8728439521ff90da206d406d7819250dc20da7037401b211b2c8d97433d033ec19fc0679068d834d81ab60d1a1dde0ef04778c37d61def302019de8df550fd88b17415d397f077bac080677a2bcf0fd908665c7f3ba703ff219d00c9286c84365236590cf40cfa067d819e41afe0d86069b0356c2c8c3ba9058db71e820022c69dbdc2d5877368afa173e864115c7232590c988bf614372168513de8c670b250b1f1ab9bb8d8497aeb247594aec721d70459029a852c8716ea2eb4368831f85dd247820802b7f3438aa38bd0da206d60707836fc1eac84591d14811910ae0041c1c56a216c413c16406ebadefe47a237f5102d06411d46ab8e858fbac085cf2326d1ffe3b1c4304018240c140caf032c03a3c0e920ece03b401e441f3407dc03f883fdc1fde84c604f30547876b49646433ca19e80d820b1b187d3b4e428a0ed580a341dea76a03b4f42d7014580f7c8b1f64a70678051b0ffa9d9c83fe90ce812944360a36190cf40cfa033c81a681ab4ecf60800851e051d03d9d0f7cbb0909c304e0458d810015e684a06080086781d9501de916360c3e4360a36190cf40cfa033c8346c1a2e0d5a08bfaffd8200228fc0b5c3b1e061f21b051b0c867a067d019e40d340d5a5e6d0b171aba3ac087ff8eb580e8c076503e501fb813ccec22381045f20d308d36433d033ec1b2c06494324218e80c7267de31de10275b8384e09c3aa59191636cd2e173c8c9b434c21a690cf40cfa06bb0361830a41bd90bb504b04a540e4e828d077986dda36fd0da206d607270381c6ecc2a7a125e864e5bb302a7914bc0a5f04a7219790b900c3604bb219c509e0971a050f9ed197540df9022fe3776174a234d919f6068c67350b8e12ed092f44c3013004a74eac9d0dc107023241005125e84590e05811915d8e041c04a72209d10b6e8b637e8193a125e8e4e439521b441b5e0715037402e6d6fcc173a125e848802d70ab2c3f1292e3481d2acb90da8096e06d3ab218497a36f81b9c6f021d0c0b1b6b9d0e5e0763b8ca9810228d8797410050858085a144f378d5bae8df686f10386b436a01c550e2c8e2f470701c940da20da6036b038fc1c9c0e5a0375038f81b7eea3e0c822eba571d0401421710f5851f84949cec386b9d318e945d38c325909b4be0e173eaf10431f0cc490bf28bae173e85c2031f02cf90c988bf645d708ee09610cfe0617149f981023a88f738ffe8497add746fb4113b5810011385cb4253a0ee094971d14b7bf832721180117c3a671bafa2dd85a38065e48af818f9175c1005173e841e152e0abe82dc0e24174be889a749f1ee71d288e241113404014497a231d08b008ae04a72209d16ee04b04210b763884484510858410053dce3890420f020e86ebe923f48449144852f04e982dc01005125e8b9f430e0e17d11340aba041d0dd7d08c88afb491face5017be045802c302c385e2c1824430a225390a8c995a08cc92787081045802e2058882bf22f7c8a241165cc84ce89744887014814302099d121c051c0cb3ca1c0f040145cfa15500aac518616ae1dda71948b1b66573a1505cf219f923a85282173c8679433f219e819fc06c10364035ec0c9086494c2902f3c8cd412207406873a07cb81f3871a41f1673fa8f17079302d580f2c86746d2b0b9e464dae7790bac0bae074783b380ba20ba7064f832980fc8b9ef05ab0ffa833a0ad18252886c14361236190cf40cf7067d019e41b1c06c6068b81b2822de06484946864984972e62109420e961995a2c6c73fc24bd08b239901ce5a1b440dca0e1607270396873160b9a42e204629c0541005125e8dbb03848395808c8889a022702278718c885b042d0e6d51c9e87294395236980dac0daf037b01bc80dd0e0d2125e8b9f43272e66c17348b8702e201979129c86e646e72373d1b4c06d4036b01bd80e3406f204e30277913b68585030d015180bcc91587059064e42e482dd80af8065e42c4214e0186c070c4278236bc6f7c38bd706286d6044d036fc232424bd0c9c85c96ff70b9e464dae5b9175e065603b501f9972fe0b560ffd04004497219d0532891cc03642365d244a867a067f019e41a360d1a08bf8247d0b5237ed0fd9040145ab0e3481f4c07e2075f01f181f8c07e507e701e241d7e0fa707e7a19d02ba605711c88221980f4c84591c980e54d102e182542e08dfbdc8ac1005125e864e5c9fa2518728086d103680383c1c2c0e4e09708209d0ae01c0b032f211911074053023e9393c080304015c9ca1b441b760464420e38c68497a1b941c1e0e1604a7215c00b880a6f1c6885888497a19390b923921436881b941c1e0e160727015c038160588432f216f00b38e08a0802892f46dd036ec08c8841c04af01141718c842c1c8a06095713ee37a1b4eb3bb436a02a38968c6fc45c7e11ec42e48e4210da20dbb1c6f84658497a2e7d0c9c861c037281bc01c1e0e16038c838fc0ae0182542d48e37c08cab14042c421b790c2a0bfa02ce02cdc1b4c0de71c7507201129c91e0432d029bc61bc24bd0c9c895e02de0257c0cbc8ccf066f85b9c3cfc36fd0c3d04590f4d04004200a209d108c0816433ca33d923a81551433d033dc2ab0e3420878e1d60b3847820d300d2f026c84e082a2045fd28eae28a1636d55e0a6a14460de006f56fd5127d0803040147e7a19d0713e07a643f0a4a2408b23874104f09db485438b7854d8401967781192125e8dbb038081c5408c88a9e42e722e6d12bc260120e505c10f76b7f382a204f190d988d9b433d033e80d140698033e370a82c62eed827a0f57827a1786823884894712c0b9e4324a31580c5205da4e04121f86bb21af10cf40cfa03450347890ec1005125eaf424413a22b871003885058b21710170e2ec7129d040142180216c23c0844e118f0b9f4327218700bf2387045d705b805ad0dd2d20a6b85f5c32383182b8b87182e086fb10acadc761636da4619b630de0da80e3a039283038325424bd0b9c97736f1305a2458b2336c0bf830de080288ae022c0209d24fee0820802892f45cfa18700b700b5a1bae8ad880b9c97731bc40209d0e2a8e2f4457010b010b606d1036b038fc1b7e046442270253923c085c40547014e4162caf2342fc8c378497a1739242487154717a1b440dac06e506df8119508cc8455231509c604a7229bc4edc10050e2ab82b4368810b083c4309857d424bd0e2a8e2f436881b580dca0dbf023221138129c8a6f23c1092f43682369d0da206d406dd81c240e2a0dce04a72113816ee13934232216185cd41001125c8428047d813810944947d0d31092f43272116408c88dbb46dfa1b440dac06e5070b039381cb40e2f02e082e6916ee0b7604a72197914de115323c10b1a02b0856e85ab10718497a193916ac68ea0da0908e17350471046f91b4858d1f2584e309db8497add2d413e85ba20e505c462810b9e433ca19f90cf40cfe034c035ec09c284e042689ef9837425dcd1b5e072a200d117f6e150a9a080324b8d092a9cce1c9d092f4327237381c5c106e45b302d9c5cb42e79193686c84365219e819f40d76036603618666030fe6f3a9c1a0bc32de48e42c18544efc2e796f4637ac1bd721a610d32867a067b835d80d4405da426884fe8270226b9441c2e790cf2867e433d033f80d3006c106bd8583c270c58d510ce06795412819e80d4213fa2f0c9b374eac91408200a12552276848424ed0d1a6e1506494314831592f8c2ddc2e74b96c200c35d80d987bfe0c12580e0e5010066eab06205bc10c9b88380b9b870b2385d0da20da6038a8393cbb6cdde8933c1bd50dec86d106d301c540dcc0e4f62a70b9e461fa18810c2c528e1aec86bc46bda19e819f40cfe0345034780cfcce6a125e864e42e102e180cbc894e43181c098327233b80cea197a0afcb75f4384a49a080341739213815fa1b4e924d436a037380e502d1c2167051e5cc104fc0a8b0dce071701ca062a442ce1c9c872a4368836bc0e2a06e824e70b1f428d150d1b9b81dd16e800fbf5598019d0146c373f45a32b0382d70d5d1575c326d1acc8d67433d033dc0d820d9a6e410fa65b9a01819b7e416906e5e1f52087806060918962a8fff221980c0c162a5002a1854163e05c10df621c550da212a46281064e471701ca0b7bc30fd45be18820c3030fe0e2a86d1070783858f3b4bae0870442382e6424b9147c0a3b051f83d790f72877442482247d11bc478a0da80dce674904f41e8f2b3a02702dc18270c13415a3c1001123e849042140106840b42e790c24099f0b168c3e83090f37820022e796d2288661b7621508150e13c64366219e80d300d571b77071b5ae7410015c582e7a0800892f45cf2daec6b9c898e04c78132009920e6703a901e101e1c078c03c803c9c13cc043c03b7213186d888514029f028d80a2c05180bc201e590f048780477da59100cf005ae0812a2968559606d406e70381970ccda99137c8645034d233e81b0c0620430905910fdf41001173c8a9f02a8015440aa4073e07d703edc15b489e6035623569400a8cf7067d018540d620d86031021849b3b4da886b9c8fbf44f32b03820022e79131e04c803cb261a513ccd8261ffe076503c701f642c8c89e66697040045cf2263c2f781e5a08008b9e47ff8d981153e055002a8815480e7c07c203eb03eb80fb28fb7056f2355d0d58867a067b81b300d6213c604f304a05400a8612030a81e690f4889e702e08131825480b1f18a021b441b7607150232211180af285b505cd22e5d0cf00b5707dfa1dd1146eac0e08008b9e47ff8d821131c098f0264013281cce075003a903c1c0f080f0e078b81e300f1c8790079382e982a2004c61b1ca14506c860796433a027986c1226fe147e0a3e051d81db90f00878244f3026fd0d3097c90d33363645438426c9e34326d13cc09bf434c21a650d348d37433d033dc19f40cfe036601a880d8c0d86035701881187e8ade430901840155c0efb432ca1e291dfc8ccf066b8bb68163e360903cb231680cf00b5a17132cf602f203020054f21db9149c0a5a028d013f83c0428d8babc3ffc6b9c076503e501fb86bf68aaf056f2355d0cf406cc09e30279967d4d7c813cc35e2599d019e815bcb5ef03608983daee4339819ce0a8768b90b9e456f215b966a235df457302b7d0cf40d5f4360833e8187686bc291506cc09e30cce815bc856e42ac34a88200227986b6cb34b02a10146066740ade42b72156069508816433d010a99be424b91936b55745af02d7c0b6205b203a201d881d8e0f1a03e483ebc0fe00fe7049b0d66d0ce4067402a102a1c0fecb59f1ad281001173caf3e02ed2d1911aae86ac4357219e819ee0cfe033c81ac41a6e04e04270a13617a4c2198098c043c0777a16b8147eabae155e12304821a84e83584131813cc3592460f02abc246086204b2324714360cd60510cc08770ae4859190cf2867a034081ac00d6a06c10310218485e1007e8571f84064fff4d5946ac88eef428a028d80a2c07f643de219e00b5c356d427a8b8b5604086d046d3a1b440da8071506e72f33879d2a1d90c240449031024a050d82867a6951051a05cf227985e7c05da5a32235690d5c8cfa067f036181a6eaf960dc206e8677b09e60200224b96a2688ce0467811a008d2046a049f0397c0ea2075a075d03b181d9e0ed602020b4c1091004c51a8e221986a748672033a015081db48a3f66ed0b9e567d0cce815bc856e455701d8116b6351f1a9021b050cf4108646a302f9817de05f618f828b2c0a280518051b03abd0eac8eda433c2d588a468b9e85cf2158038c8bbb667ac8514054b828fc0a3c0eda43ab219d0596e8aea69d4886604972326d1ffe34eb4290014840a440e77075b01e141f0c07c803e603e780934093a0b23221dc087806794773219e8098c0d2706a7025f8687c34f24339019d045a41f460a8a8514028b028d81ede87d142d72e2d99a59646820022e791936b480167d0cf786978334b199d02b790adc8aae02ac0d2a1102c867a02b1010a4109e0d0e034801b040bb48620461fa35dd0d7886100577815d819ee0cfa1a2e234981a3c0cd6066b8cd51125c8541029f012d409448957428d01460473c24b9173c8c9b424d019440ca834a4056f215b90ab034a8433d01b040c408c3f4f9aa17d01aee8cf703600618820022e790cf20d76671f040045cf23ffc1aae86ac46ad21ab90cf40cf7067d033f81abc06b406bb01a580d6206b6035c81b181b0c0d37056f817690c408c3f4309017d409c089bf451b0146018b609a642ac0106867e2bd1608008b9e43390339819ce067402a101510683a345c579f0176968c88d5746ada1ab90cf40cfb067f019e40d180d3702702138509b00816420d01241a27c1001173c8ade42b7215600ac40bef0b110816820022e791936865959a581b311b36867a067d0355c0d780ade59c8056e85cf214801cee0eb603c283e180f9007cc07cf01f451dccaf3e0263016b8147e05da5a1ea13d07a34d0d815bc8aae116923e3960408b1f25130b9e46aba35690d5c867a067d033f80cf20d86069b8aa6809c08f5b42fa826bc1e8c8c3e47b7a18480f308a5a080aa1b501b4e3020204b0400449722e791ffe05d0060f02abc67de0ade46aba1ab11ab686ae433d033dc19f60cfe033c834b80d680d76036601a081a1e06b1035b01ae40d180d3709e321268553404e0574801385251e04d944cf82f5808500896048f82bdd08e4059102ca8b6f82002b3e915bc854406aba35690cf40cfa033c835fc0d0a0d86045da22e9187c888e11af081685cf2cd451aae9c501ab50d2706a71bac858f811659ddc2d5d69a436ed1b7c86d1036a01b941b8cc9ca16b60b97438aa38b91c5e86d1036a01b580da00dc606df9711858f84b8d3ab2180f0232a1160df042c7ce3042d6d939449a06ddc24bd0da086d246d3a1b441b4c06d406dd8385c1b9c07080232215c011361c0b5d2d092f432722d9816ce0f4f42e622c7c08b27d521c5cbcce0b822cfe125e864e45238149054f41bd05d428a5e044d89d6848fa12410800892e446f011c08da416e40c602cda0c7c05c2167d055802ed2158840b42e7d0c9c8625031303f690b820b5608539bec8497a1939148e052403e922a790b820b56058f9787834a81a600d8209bf4310218484d341001125c88cf0234011a408d4040419b10e9e864da193918360610032ca333c2f50ae9b432f215180b940630199d335a076d216b85a582cfd18f2a84580c20be5a0ce831ff18f822ed96ac8dfa93b2218390634cd012c8c0aaf6693040045cf22b790adc8aaf02ac332e9063218419a342e7963e02f3e0bb50c9b433e2a239413a8cfa030b219c85cf22b7915b496465447217d104ec2e7919368d5746ad280150cf40cfa06bb01b301b0c0620460f330d82b0b32c9565ab1f82b0104a8200224b91ffe040604070203c10fe0440022081108110c04a0072f039981cec0e7b074381d190e900e9704030201c0932049c04f3330682e1014e00c7c19c6173c8c9b590f05da85cf2326d0ba00bcf030c219a0647cc98910cc327002630cbe1168c3271074da19d0146c25f15967032f83e7239ba65ca8672033a03a6d163e150c081d21b501b4e0dc61934824bd1cfe843c1971a1cc11b769c8a1565aad5997022a6d937c10f00e609e1925c70b1f1965039fd087807304a8607f142074aacb03a0a1b50563e8da706e307228155c1de11915268592f8acac40e6a89e71cdd0b9e428a02a5c656405da46bb219e80d0006a903580c9a41d36a2ed595c022dc10f4b2b642d2855c85a387ff83a0c39b938b405ce42da857999573268852b0ad210c225cf20c9c8488051f828e80a3c0e9b439ca1ce1135e063a19462715c6530867a0344835181afc06cc193ba32f80cbc8b87413f0c9b47ff81ac00d7006c10364018814b728c8f56b9015a8197ec9fe19368fff193f219e80d5206b0035c01b040d9006204647ab5c8197e65fe16de15e60d120d4606bf01b3064ee862a12fb8c8f864da196514ce06165d1b0a9a49a72e3e092d05ae64d10c1e64dd2e3f200d326749e321b310cf406b064c70a3f0d1d8730831021b0919ee06b108508e7f9928214500a2c0a36028d01ce51d368730433c013140b5c0b1f0a863253836a0369d8104604c090a30203f130b9e590fa19c80ce813c6474da1b311b36867a067d01a540d300d57035801b040d7804e04270a1358098c322102ed217d417de09af0737230f90e7284f4029a828ec163e0459073fa2b6d0adc8b4619148184839ac1390134c84f905570c6990e828c7e0bdbac1885cf217a590ecc86073fc1858931c2f5c2bd436fd228086d605bb913c85cf2c7d50ba0320342f4017a409c28698434d234dd0cf40cfa067f01aa81aec06cc06c301ab8187e8adb4f7f8ac7831021b0919ee06b121430b9e58fc8188124648d8645eb924685cf217a00bd211de15bd310b039aac769168c30c645cf2c7b10be805f5218f0b9e461fa80141b0c856e467d02fbc8a0c2e790c4092814360a36190cf40cfa06bb01a680bb48bef09c10b9e464dac4e462eab183061fa80140d8286c246c32361d0cf40cf7067d033ec1a7c06a603660343c0d2c06a2035881a680d5004e04270a39b909ac0bef04d7826992c7a0adb42b726e940e7284f90263014d4163e045918c78c66c634c8ccf032ca47ac0a6810a442a2a2c9c0918239a2f50ae26436a0369c0df206fe1810027bc0e60b18b02d20741864da18400cb28ccf055705ea10e8286d4094481be40dfc09ef63170a3b051d03a6d0b4c1cc20802aee9171321441301e042c023221130413c2e79193685f5030b013810d30869a433d033e80d980d863d9b05c1051f8c081162c24bd173c85da46bb21af10cf40cfa034c0355c0d820d9b027021881187e963d026b01854098c31514547039b9163e0459027821bd50dec86d106d3036ec0e2a06e6023222e6d113641ca0b9cad1c17370c9b58a5815b90c20065946179086989ea16900e828571073722c7c08b205c10df621c550da20e0f070b015c02c541cc1163e2e3b4c09b020854d02a6c0a9c1006433c01ca11d3686d406d38c4680c408c3f589408bb50b4c0730581024a385cf2326d0bea061605f3813810d308d36433d033ec0d980d96032ca32fc647c2e790d828d86433d033e81aec069a06ad0176909c08bef02b7216980e60b0205c7f04e4186a0c3b10a900a9b08032393d0e528da6036b01bd80de409c6187b2361919f4069a0270239b909ac045913b70b9e461fabe500c2a05da4737235d909dc867a026b121385cf2326d6188b0e30310230fd5f280611066b16e985cf23ffc0d828d86433d033e81acc06ba06bb01a680bb484e045f7817d40b021702173c8b461863a1b051b0c867a067d035d80d340d5a02ed2138117de15ba5f2822ed05ab0e9b97b90c2d4617c8e7603a403a5d8594c17461702fef431083e7c0ff8c1a20eb40ecf076b3061874383b180fe8bfbe0800892e45cf2326d1ffe3068420301100110c04a0074b0201c0932049c183e01881187eaf940308817691aec8d77435e235e90cf40cf7067d033ec0d080d27034c035381aae0d2f06a3835581b3606a011e68138109c28659426ca133809ca0c2f03340335c09ec05454286225f9122e0ac70add0b9e47ff81b050d848d86433d033dc19f40d76035c81a681ab405da427022fbc15b6a6dd45570bc1514ac2dbe1ffe305d18308c18c0ff2bfbe5fde874c605f0fff072f81d95098cbf8e0802892f45cf2326d119c08d6046b811b01d6c0ed717f701881187eaf940308858700bb4875546bb21af10cf40cfa034c035381a3c0d9b0270213855fe60659426b0133809ca0758466b83ab90a38053502a2a144112ee117f06fd23a7d0da206e109290b9e464da13185fc62fef43110311c195c2ff717ff8138109c2899e603f18131171a5d9c200c1001125c8612031021b050d848d86433d033dc19f40679068d81a701a1e069e068b835681ade06ca040b2a65009c404280215015b95c54917f048d2169008e884a8029509cf834d233e897ec15b915bc8490448fa20d80852205a099c0a4f0270aab3c27f4100109c084e144d714968983a2e790d82af66229f05a602d201f451f1cab8e436a2c18851d828f87ad41001125c8c9b4234011a4127c076a020201260126e2fc546bb235dd0d78867a067b833e80d3006c106978351c1b3604e04310230fd5f280611026ca417d0cd0b69a173c8c9b42ed2be510d8286c246c32361d0cf40cf7067d033ec0d3806a6036601a780d8c0d9e034d035680d2806a802710138109c289af05f7813381d5e856e456da1d590a382f96464f0184414ac2b48429a015151ffe2acc055702bb812fc8cc642d3062e882fa333d70c42e7919368620461fa18440bea061628f10b9f42d3016900ffc87ec55c72bc410c82283e45fb8319cbd2424b9173c8c9b42ed218580bea04e0434c21a690cf40cfa03660353c0cb2852102910545849722e7919368b5f02d903a180ec40fe606538bd700bb49307420021b051b0c867a067d019e40d3404e04270a1360a4b41001173c8d7646bba35ed0cf40cf7067f01a600d6006c106b381b000cfc04e04270a30fd0bea2f4817a288168200221380854660208008837020c0579858f0ad89791c307c133e43be08008d7646bda19e819fc069806ab819f809c0856e51e894b58497a2c7c17368b8702e20bae04a74170417368715471721b440da80e4e0392819315e34326a20a6ac18438aa1b500da207250727019315e2c326a173e864e431f031fd59bc2e7d0c9c863203180179918f6197a173e871a03928193119348c7f20c5063e0318065e820022ab8209c15e60800892e44078110008840e8f074b01cd50c2409cf469da1a790cf40cf706bb01b08291018820d828d86433d033e81aec069a553505ba09610620461fa1841304c4580a514bb8c153c892f4327214c012be49d60c9c8701438221b441b5e0e4e038c019790b78173a5dae0782429a8efe820022e79131e04c802650279973b4279808780c3f504eaec98543045fd28ea30fe08e0205a1b0caea95c97064e42dd017390e2a87164368836981c9c0e57032f214c00c602870216105c102b20b3e8bb2864e834c21a691a6c867a067d033ec1a7c0d4606a781a305b4c8545448d213e827b44a397484346d1a3c867a067d01a600cf806bc5d29092f46e7037b8129c8a6f045789df96b0229bcbd441be41bee04f80a0917a84537894e85cf2ace809c09ef9420021381251ead1e08008a1b42fc210a447fc24bd0c9cae7e04a7296a50da807281576a19790ccc0b764be1064e4372a1ba10da20daf072381ca854f4325a0a2c1869464da1a610d34867a067d035181b0c1785142f0678080323db91c9c8728439521b440da80daf03708369c0dd02e40092d0d1b5710219e80d824166085c7ba20b880458094aa41a4090204964200a2c7c1736924d0717a209d0dac083e06df88c785cf21b051b0c867a067d019e41aec069a0b2301769135e138249a424be163e6f2a125e9ee20477094e82e08928c200c0b1f458b04f45c5b0535156902a79092a90fe1c0d2c18436a037180e4ab096163e6f46131e04c8137d0fff056da15b9155c2d3e0c9c8b1f0df886f2838c090d40b9d0b9e468da34790cf40cfa036081af0f80c40a454f41001125c8b9e464da1939081004090467811a008d2046a03a883ae808082df04637819a80cd00669061faab501b0c8eda51cc833e81d5ea3b8434d02f9817dc23c61175a1b501c5c0728032f2b7845a64adbe11f38e9e85cf2b778187e861602ed235d91aee867a067b81a601a5e0d4716d3013645bc0886609c105c10a87a09f85cf21b050d848d86433d033dc19f40d4606bb01b181a2e069a06ad01b280bb48be6030b0b6981d5eada9074f2b6ec5a64864e56d983b690c8222eb436a038b80e50065e4fc501d810b483afa10cc091e448d229e853fa8b7e16d903b690b4c3afa0c8222eb436a037685ac0abf5429b02438117e25da09102da5167b2d328533850c8757ab5a80eacad884433012145b220eda56b901d815b2486d4037c81bf813de04e0426b01d510a6a144244f8193a0c8222eb436a01385099c07544753a14d413ce5ea2173e864e42428928c50040495432f217990dc286e246e321b441b4c06d403728387c1cae0e2e16b881d815ae42d611db5062c191f092f42dc81731170c094e44770ab0d4d2413e45a8c0eda56ac040950da80dce169e812550c828f1a125e864e46e7038b80e50094e495585cc83688e478200a24bd090a064111e308efc45d68494436a011d811de0dce06ed02539104e853605c30215c4bb4323d18bc8b471d7d06c146c3219e819f419f703650c8f8497a1208120e094e5565a296c151e51fe173cad3313f709e65a650bd613fd2d2f075f25271695c934c5a582cfd59f30bce5a350e9e5693ab4950a84ae9612368541123d068a468ba1a310cf40cfa067d835d81b0c0d5b4d4b092f55ab864e95b80b3f4163e2cf1428d014600a2c0a36074f21d591d5e8eda567f0b40c0ec08ebe42ac8ad950d6c8cf7036110598368837e8513c2e7d08f222d1424b21901447c219967dc1508163eb3c61d7c8aaf24692bcd1d7d094e4240882785cf2219809c08bef02b70ebe85cf2b0180ec0ac5902630b0610da80da706e301c9459b6867409e32ae951db48d9b451f833e8584a86bc04330b1c42ed42e79594aacc302ed235d90d78867a067d01a280d900d9b1662a28fc0a3c0a3a076d21d591d5e86484324a18a80c72417e1d3cac5a123d2cba076d228f8147e0756426883af92938120545bd2cb6428f01d5909a2666e173c8e9e4dc622f5809a2064943ab21b211b2e851c033d033f81d5e8d46068d08af045dc247a173cac8d076d2b2501d3cac5a048f21a290d188d1a433d033ec19fc0d76069b0365c23f2176a1d7cac9144332b04858d88bb52438203e24650b9e464dab1a51d7cac25443302c6c58e205da46bb235dd0d78867a067b833e80d3006c106978351c1b3604e04310230fd0c20105f43340335c0a181366179c10b046278319c0eac84d104ffaab3c270c2e791d3cac5a048f21a290d18867a067d835d81a6c05da4270a2f3809a2108a2161149c1d7d0be61624a25dc098a054c08372ae9438528dce434526e800da8067a076d28bad1a8caf7e581c2c18436a0369c1b8c0725161ba3af945b40eda4dd00b0ec1d5e8a3a45b909af031d08b2d228e19225840ac2b076d23af9173cab04443302c6c2eae04e042fa82fbd597c3af957c8867a034c01b045846049644771ef885cf221981636af961d3c8ebe4a4e024790d149ba0033d0af9076d424bd0c9c8dce071701ca021668b9b42dc816e95aac17144a7419d0278caba5476d23669147e0cf706a3abf585cf2ae34098c2bad55f9a19d0278c8eda46cd2366d147e0cf7067d0351c0d7805da45f3024bd57c2193a173cabce44330aee857aa8be6075f22c6c57b80eda55f2219e80d3006c10b0e84e08497a19391a8c2bdf15d5a2eb863781904559c3abe173c8c9b52f8a5d5c193c04e04b73961d85cf217691aec867a06ab83af9163682ba57988b8e2a1e8b8a173c8a97051f8147845f68eda43ab218b00c9286c84364a19e819ee0d76035101ad80bb4a62813fd0b9e451f8147814740eda43ab23abd0c5818ef0324a13810d9089af229f0e9e4d692ba3836a037381c5c07280859a68e05cdc1510570c4f1a173c891e4345234591a2e868c433d033dc19f40cfb06bb01b300d6c0d86069b01769278c04e042fa81879373430fe0c828bae179c04c6055b8ae110a8813c655aa01b3123f870a656de0eda55bea21981d7c949c451fa2e385cf2adb4123c0e9e451f8ad350d6c8cf7034c81b0809c285e9031022c6c75f4315856921926173c8d164346233dc19f606b6069b047e02cac4a401db48a3b569b092f432721c650e3486d1036a01c541b9c07280859a2e6d16ee0b76085a094e833a04f191db486cc451f819e80d6a059442caa16d4189e430a22924a420c22273e135c205a19368caf032c03a3c1d9c12944a3a917f85bb945b826801344102c84d80bb50400421a810e440b4179918be197a125c87c5075f01f881cfe128a0c0a3efe400a15ba125e90e0436a03718092aab254483024bd4c02253a153c96b52f35092f44b702539399c1b96125eab0b1588825390dca8dce436881b501b7606e106d381259092a8b1f2e1f090605c301255252a86e14368aae98497aac1c3e3a253a2284361a3dc486d4058f90e0882b8401820022e791936855002a881f080fac0fb607d322b69400a8d5746ad2356d0cf40cfa067d81b301b0c0d962e99069403541bac92faa14b92dbc2c7d171c2f382f3424bd0dca0dd704a722e7d120c0b86024aa95c10dc286d1070d01c440e440592059fa17f8160e097648412acd8b5a90ea861fa4899340424bd0904053523e3171b0d3309af459705360c89088f4dc1092f44a30253c54f0867402a102a1c557eaaba125e895a04af812b955b42c7d53cc27f90d4286a2433d033dc0cf20d76034caa9a824b21b891b8c8da6036a01ba81c5c173a09610fff07f781fe40e8c076503c701f280fb207ee07fb24f190d988d9b433d033e80d30067c035e0aa3855303d9a0800aa94173d040045cf23ffc1f8e9bf70b230176909c084e1426c1bf5823b0296c092c86e14371237190dc886d106d301b501b5e06f8070d01c440e320e4e06fb038180e4c2703153d06310cbd25ce4fb5092f43272a9690a8c095a029809820092c86e146e321b440da80dde037a839381c5c065e4b9d03ffc0b8c07a8461b0609113be84ee43210321808b426ea0be405ee1935287f54aa010051ffe280212518a87509081747054f2a92c1fecaa3e0413a8d7d4b0ca90d08ea049646e321b501c5c064e54ff2a3483272a61053a4865e42de29d587ff811d4092c8dc6436a036f80f508897022c88c686e304969517214e053088475024b29a994d1419391ffe065e54e9211d4092c86e246e3236980da806ea07170a0e81fec8fc754ef82d1c3f541939092a86e14371237190da20da6036a01b401b6c0dff070d01c440e4406ea070f8395c1b7c0e06071702a7953f8a9ff1438a19390cb4067011ed216810b74164a0c9c8cde50e3260c1937040145cfa19391ffe0ff647e3a2d1c0fd488ee14f3a33780cbc8b7b02582a6900bcc8c8702ff014e9112e29da104f064e54efa19c0530885a2444b82319160e119a0c9c865e54e922dec112e12c2173e8535022d0191117fc10ca08028484059da83d8200a1939534204954370a1b891b8c8dc74368836980da806d60368036d80df00dfa06ff838dc1c9c06ea03830387c1cae0e2e071d8209d0cbca83a07ff83fd9173e8fff141d03f1d168e07ea447702dec534804b042f322b38089c055e059b218d4f87445600c682cda1ffe1ea20802892f47ff81210104e86d051af81b440dc20715024b2256c28c4a58a173c8c9b431103118647c1fd90fd08b470fc507fe43f622d1c3f341f451f1c8b470f8b0ffa43f222d1c7eb4193919bca5fe0802870148208e068200a193952e204954370a37190da206d4036801c441c0c0827454f219c0915c1005125e8fff02420209d0da0a35f03688a57d0dc20715059d0125912b605cc07fb21fa9168e3f1e0802864e548aa1b440dc20701024aa2a7909080670149a08278200a2e7d0c9c8fff143e83fbc0ff2074603b281e380f9407d903f702798516a28ea140109d48525a865a031f01931192c8bdb02f32959817ec0a9e43380a4d0104e8484459306d2436aa8d7c1b4c06d6038901c38a31c2e7d4e94a8ee03262325917b605e64497a2e7d0c9ca83e43262a11c198e063105fb82fd80bf229154368836ec0dc20496548715f48200a1b401c3407110413a1648090816860802892f424b212550958048402428209d0da086d246d3a1b550da20da6036a01b581bb60de6038081bd80e000712037881c3809aa0a9e42c90275c0a748b3e44e3016104ef42e7d18fe05e6462fa7f38200a24bd12b6095e024b21b850dc48dc6437221b441b4c06d406d781b400df00e1a038881c641c9c0de706fb038180e4c0827454f22118173e864e47ff812105178065e433201994501426f6064d217991ecc8bde028c03f1d13ae0b1b03cf21849445c2e7d0c9c8cde033808f190c988bf60b450b9f4327211d4092c86e14371237190dc886d106d301b501b5e0e1a038881c641c9c06d80375038180e4c0a9e444b812c151288664032f233780ce023c6432622fd8167c8b2e0b250b9f464d2a0f80bcc8bde27fb22e50dc3160d173d04a24533050c820021881418c0d864b230205919f4099e248b04004b1a8205909a013864de8a7d65435211d4092c8dc6436a038184d4c2a7a125c8c9b45af816c84dba3cea5074197a18be1089199d0b9f43200193117ee289a125e864e53ed29fe45092865a13f4a31ec4acc25cb454f211d814dc0538024b21b850dc48dc64368836980da806f0037c01bb81bce0df6071f08f69138e04f804af02ddc4d5855e65008a846504306304e95064e541fa40e10da80728032f216f0a3e4a0c941cc42b05cfc209d0b98908e0da105bc28c50401463f812104b96882742de051d03684193908ec04964370a1b890da20da6037c039381bec04f8032f218c4282c1001173c84d10268104a8200a1939092a86e146e321b440da806d006db037fc1c9c0e0607170209d0cbc8a9e42de017310acc0584021924b4c136c14ea18fe2806464b218c02c9431fc159c1686173e85e6438ca1c691c6c86d1036a036bc0dc20dce06d723a885cfa2ed84fd2274a462f816f04ea410890667251a81cac8e574368836980dca06e24751092f4327219684b148cde033702a791c0c8704436a036bc1b8c0718024b2256c2e6497542cfe0a9e52f325dc87ff83fbc0e8c076503c701f280fb209e613e282a790e028e06436881b500da006e506e323a88497a3ffc4e8288db023a811d812b604ac07b329ec90e32871a471b21b440da80daf0370837381b5c8e9e173e864e53a5a19684ebe8bb6063f89ea00c988bf64f3904014723a1c950e4c86d1036a036bc0da00dbe03720209d2250231a173e864e47ff82fdc0bf20fc7428c09e010da20ddb06f30391c09aa0c9646278331c13ae079e4527813380a0086a14351219e819ee0679034c85918270c10050c9c86d006db01bc00dea06f806ff8209d13de27680219223194bd486de46df227191b4c06d403770379c216084d5066389d78200a1158085c24110a750c9b433e2827519f40c2f43390b9f42f32317c4ea410890667251a81cac8e574368836980dca06e2474f04014723a1c990da20daf036801b9081ec9ad00802864e432f239390e5086d1036a01b841b4e40f61ffe04964370a1b891b8c86e44368836980da80daf036801be01bfe0e1a038881c641c9c06d80375037d81b7c07261394a2c6c7e3c19391ffe270307b329ad00cbc8fff1390214d43d441005125e8b9f4327214e94e1e895e033203259193485fa02f3217b817bc04220413a1168463412c1088c0fff044d81e79149e04ce030905e1109d084e248fb0d3b85cfa19394dec863106330319c0cbc85e642c9019c019bc064c45fb0b3e8282a4f0027c49950092c86e14371237190da20da6036a01be01c9c06ea06f3837d81cae0dbe070302a794db48a3603cb269283090188124cc273e0c24062053418af6820022e794da0898f026403c1c1e2e0f1f079305d8c3cb43ffc4d24a6a607f781fe40f9407d903f7027984d8a8b174cb30b9e432723ffc4cf40f66535a01979197c25f142e8048704348a6b7535907a8825825ed5088c9a921ffe05380f51064e429c014d40cbc84f80332050585cfa19390c3809d64274a1994b3542c7d2f34843c310419e81abc0400449723ffc183c06205342a1b09110c0adf467b87c940d6206b90324a2bdd18ac2dbe1ffe0eda03e881ff81fec8fbf12f322c5c47d8864e427901eb14d041e860c40857a491606c2829c0226ca0b42e7919368d7603660367c236e176a0c9c8fff07f781fe40eca07ca03ec81fb84cce84f203d421e790a70089b046321979096084ec033289d6932e21b2919f40d860310230780c9c8fff12f8a32f821861ea20c928648462ba581823321195115c4b86113e0b7a0961092e45cf23ffc11b604760477098341fde07f903a301d940f1c07ca03ec81fb81fec8f6643f5214640c580649436421b250d94867a067b833e81a360d3e06a301ad01aec06cc06cf81a880d6c0d4f06c3012894c26a61602ed227984c48852908d6a15d40ae8165a125c8b9e464da27f9374409ee4533018e80a8a8a1b44b3017d40c3c866c24c70fff07e3a15653074984513cc416613cc17064be305760c4105910b2b0b1f3ab30c3f52c20491c360c7d1c64dc24bd12b40a5e024b227190dc286d10de1064e4372a1ba10da20daf038a81ca8173685ce45c390d4836521840b17419391c5c0728085a05cc8fdca2ed8327296444b6ea5a443320c968607064c8200a241c10be09de0a7525e30c9d04964a1d85058370a371920d286d1036a019c01c9c5d92125e849644ad817390e2a86d10372a3a88497a38190e0886d406d7837180e307b2e125e895a04af96688497a96f90da823da44ad816e8092c86e24372236981b5e072003931c5886e301c840e4a049652a88c968de987c3c7ad424bd4b5c86d406e30125512dc096f054f25ab02e6424bd1c0c0e2e054f212e82e64369c1b8c04954b7d812087ad424bd217e2594436a037183dc4049544b702a790e04870446d3036bc0e28071802df05cc8327238180e505e76125e8725439321b501b5e0e0603721ecc8497a8bad478c06d4024b2256d1ed430fd0cd893c40d830b9f432723ffc18de234d11d0894350bc20bc6060b03068197407f003fc295401efca3e84a9b092f424aa1b850da206e5070d01c44129c859205c305a08200a24bd0e028702470321b441b4c06d4036801b940e400dc6039281259092a8c9651e40209d0902094e423b023b863742d5c4a6e8645058f9e5d824aa1b850da206f806fd124e8497a409514b606d406e702539090404954370a1b910da20daf06fd01c980a248501192d0ffb529a089c43f2c2e7919368548054b0889117ce0bee031c030fd0cb28d864242833e8092a869a036501b850dc486d106d301be01bf40de706fb0144913dea50f079fa1844146c1c620324a3f5d189e047902832266c4df413a913365c0e1ffe248042a402a58491a24f445af03c680fdc9019433c039390e50872a43fb21b440da80daf11f401b840dd007bc45ab8125949a01256125e864e47ff88eb449c88b6702da03f7948a0067807f728fa01ef48485024aa8b1c2d041005173e8fff126aa265c13340f1e433c040191e5c8e4f51f4036981e0c8dfb0a2324991267a928c80345bec08ec253a493424be1ffe24a707fb28fa01ef6a2244200a2e7d1936864e45f3018e00cb28485065f012550dc286e24368836980da006f806fd038680e2207190727037d80a248a2742f32197913de8cda02d0216890b248431031b011e4a2f4193919dc0675032f239390e50872a436881b501b5e06e106d381ba11d448e9881c43ffc492c0b5748b50b9e511222f9c0bec200505ab83ffc0e8c20891f8f0b9f432723ffc189c07fa433c03ff947d007c045ab81214092a929d0a250b9f432723ffc48c285e40313032dc1fce07fa5231891ac3dce0ffe51f401f01090a04954370a1b440e2205c10b410e47439321b441b5e06d0037281b911d442968282416b844e23f3a489ca45d47ff82d5c3f743ffc16ae245902d60ff685cf23ffc44488be702fb080140b540fc7503c07ea87ff82d5c7ef424bd0c9c8fff120f22d7816cc0b67074383c6c1fbc8cb611d6817310e2a8716471721b441b4c06d4036801c801b8c0725024b21255486604851ef504004200a2e79173ea3e807f728bad192c8be605db03f190bb4a3c806bb2209d0a2c067a042301a601aae23d1102d040145cfa903d132e099a073303c68475a2412078328fa047be1e26090a0495494e8a268497a326d0c9c8fff11f308af80fdc0ff651f403ded090a04954370a37190da206d403728375c0df00dfa07270381844488638032ca32f80cbc8a6e028922a7913de8a5b04a722e3c08b0420a0fec22711f9f04820483a3a28517a38b82428495832288f504796a39545f308efc478c8e9e173ca39545f3817d8400a82260c9c8e06071701ca0153c90c00b990dce436a08f25175c100110ec0ade441b84e1873fa21dc85041259478c8be6472b047804778c6e85cfa1b850dc886d106d781c640e4c8ba2173e86d046d721b441b5e0e47071b22e885cf2326d0bb48d7646bba19e819ee06c106c7830fd0cd018f2173c867e504ea33f817ce527e092ca3a5092b0482472d04014497a12111cc48e58413c2e790d988d9b433d033e80d8206bc0b7a8c3f863b23958413a241808ea253a173c8c9b42ed28e3d1aec86682f010b9e42ed231dd248035de125c8b9e464da18e40c7405da5176a35d91aee8d7b45af816c00b6205b20743024d812760650033d033dc19fc0681068701a600d5206b0035a81b040d8a06c80683835581ace06c0033f030fd0c92a35d11b00317908e40594455707e28316231a91ad892f822906188200210091a941b411b4e86d1036a01b841b9c0496424aa23b8b8541001464084d0041b810688fbc1001125c8b9e464da1450147e0a3a028f08c440bb48d7646bba35ed0cf40cf7067f01a040d3006a9035801b040d900d0706ab0359c0d800d8f033f030fd0cd00c775176a192516be05b002d903a18126c093b03d8a1ef10c58231a420101340204e96350b23022980c308ac60b010400440b226b8137c84e04267058d42c8c089632fd0b9e45f382fb8187e86c146c3219e819f40679036601a680d942301074d813812c8c3f3e1936863a031c019250f7811ee1eb50400449723ffc119e0468049f81d441d8c0765476783b58080822e21d7d09bb457b22a0193710b717370b9f438d01c940bcc864c45ed8c9682f321b4438cc1705162c8ae81db4867845a50c2f24c70514051f83a792938247a147e0a3b074f23abd293809af0270252cc48f42d5915f4319c08f20c96424b21c991b5e1b920a1c8a77143505a2424aa1c450da21b8631e6092f42e084a55090809060b99094e82e0a09f85170a16853b829e8e14c8a79447a0b9e464da17691aec86bc433d033e81aae06c1036281b201b360c3f5109a1464454c0c8e43341263864da32fc0cb28c5e46178421903c48691193c898a173c86204360a36190cf40cfa06bb0345c0d9405da5146a14500c9086494fdca18e80c546b8e44fa9006439421b50450c0e9e451b918f851b019210c929fb9431d018a81d5e875645ab9025851b2279871701ca03f14197a173c8c9b42e807ee5193c06100e3107ff83b042e7944ac8e7607cd01f490ce80a36113421741130c326d43488c9e1131230783f78880e3f642e7a146c1fb9430802e790c408d86467d01b280c9085f60fde12818200224b9173ca21d422001104110c0e8f040383a6d0ce8223b42e8088f40c4086c246c3233dc19f406b10365028d819369fb948510649851b01840fdcc2e79444a06204360a36190cf40cfa0355035981aec0d5a036501769146c0c9b490e086910c908ada4334019a40b042b1e183c0b9e42ed235d90cf406c1061fa28d9109c85e10fb80fba07df01f810ce821c710fc0881d4424591a2f30702208008b9e467b219f92dbe8cf7067f010981aac0d7b0fab05da9101a8458407c210e40710b9e4a4281881246486c1433d0346c1aec217402ed21565033c2e790ba021e910f585214418c06204919281c00d82a067433d0346d0ba48458421c84aa43b8964645cf2326d0cf2867c504ea19e819f40be7030b01b201b367d62418c062048b781b050d848d8643baa19e819ee0cfa058f835781aec06b1035f0356841be07d54fde271bc0a323d7e08008c9b4f92886a1185c0560100288274187e856e456d21b050d84a15210b8220b80cf40cf7040b235981afc06cc06cf010943fde05f84fde215c80cb28646029f0cc690cda8529185e21a32c8d1f953f3f0c9b433ca19f1418c867a067d083c81b361966430a8c2f10cb286494310831a173c928142b7280f8fb9410010ac20aff040b28620290a123242ad0106408b8819e3ee0a11605179f9f820022e79400a209d061fa2b790adc86c142b0819e8102c8d76055b05da90b1a18200f220ff742db0400495085bd1083222ee08008ada44171f45858f86fc40f529c1f422c811951b7686d10372870408f6481b0419c86741078284e142b48d9b467d019f0b234852d173c8c9b50a522f9c0c2c0659465fa13c820021580185c2005056d220b815cc7d164292209d2c8d0b9e464da85010a2c6fc42e742e790bb48d76433d01b21079c1838179e06594334032390d90867a033c964685cf280f8422c210e1095017691aec867a036081b140d900c3f5014228d8bcc42e791936a1211002830fd0adc86c246c3217d900642e79193685f405f3818580adc865946ada32fc19f60d96191d06cc46cda19e819f40d57036081af03e6a30fe173c8c9b5081015b91aae8d5b5002a19e819f60d7606cb083782ed41001173ca0fa42b1017d0400a209d0a448ade85cf217691aec867a036081b20187ea0f150158c9b851b1c0885cf283180c4086c146c3219e819f40d1b06bb035682c8c0ade50708819d40e0452a25421f302de920da40f1061605f3819650c52323a08008b9e456781098102c8415020b0833c0bb48560056f857a862b05ec879703f6d41728559106002b79183c1646433ca19f10cf40cfa0360858803104355d1ab4867a067d01b301b0c13c620b30b9e504ba82b40bb48d7646bda19e819fc0d57033f05918155c2b7a08008b9e504da17d00ac4200502e088274102c855a056f245bc1df48b57058f86fc45cdc19e5404419f20c200aae056d27de1002c2e79411093c643662366d0cf40cfa06ab81b040cf806bc061f217690be816460add0b9e431021b050d848d86433d033dc19f4067906af035d80d620d5a02ed281c140ee0aae15b504004567815880ac00816456f810542bd410012502923242b114898593022dc3ff82042100322e790ce806204940a48c90d8286c246c3219e819ee0cfa033c834180d120d1b034901ae81aec0691036301b2840a00aaf0bb5040045cf215880bec0816432426f4c0832083602a0829dc0a7c0a3705179f87900f080190ce8203845cf218380bd00bcf056f27d85002c2e79193685da46bb21af10cf40cfa036081b140d900d9b061fa80a1193c179845179f70864da196538108668028c83178647419e819f406c106cd9fff85cf2326d0ba02016430b017d00adc92651aaf0b9e464da80140adc85f61003219d0187e86c246c3233dc19f406c603650323937a67d5e1e5c7ffa1aae8d5a433d033e80d980d8609e30c3f858f86fc4df647e303f780f2e07fd83ff83fe493c646cda33e80cf87f263f9a1fe50fe6062082002326d0ac00ada441702059108e04250583219a42fc47f593fbc0c3f4360a19e80cf2116f3e930b9e464da17d00c2c07ac432ca7cf538d67f3a173c8c1e0309017691af68cfe033f045bcfdf42d6c77d432f8fdec1b050cf4067908b783be916b60b1f0819a4b8d0da808ee06d383718301e7866163e7b123e721eb20ce81fb848ea164688d19c6385cf2326d3f2a1f9f464f07ebc0bb49c080bc00d76820022e7924381fa045e7819250d908d964f92819e819f606aa06ad82b69084c2b1e2334591a173c8c9b432ca5e610cf40d760cfb817690c92914d20b70b9e43662366d0cf40cfa036081b200d78118c0c41051a051b1f5382dc94628819a43f824ac24b9173c8c9b47ff817400ac005f6024003239114e0c5e43300327812ae0b7f3e750b9e464da17d00c2c0ada4a3f065982ed245386abc2e7919369f6502ed235dd0d788cf7067d0363c1b360c7a3eb10b9e430702f3c2488323a19368d5746ada19e819f606cc06cb019650cd0323a22e0323a197e317a173c85d0158f139408cb0f2e07fd83ff81df48b5b058f86f4438de07c1428a8f6e830902c7cf35430b8185e7ce208008c3f4360a19e80cf20d66040b2211c2c0c2c7c383e9bf12f1104b509450b1f383f1f160cb3051a051b0efa85cf22b79291615ba0bb486160cb3040045cf22b790adc9051020c81769117685f40343248dc61fc1b210d94867a067d035d80d980d860f7f8c3f8200a1b951b9c86d1036a01b841b4e415e173c86cc46cda19e819f406c1035e10f0851786488200a2e7d0c38082742f3227bc181e1f04029d226dc513426d8086489da17ff05da430b0c3f85cf2326d185e0c2e032ca416c2ed426bc2ed424bd3dc4094e4372a1ba10da20daf038a81ca80b9c9eec173713c30e2b1e2b0c9d10b342dc865e8996170a8218058985cfa7b70327424bd1c8e9eda21d5040146d383718092a84964240905483120189464b424bd0e4a8726436a036bc1c5c06e405cda25bc24ac193918f60cdb04dd04f08b8306598b538495882104968497a12b012bc049642e7242dc6e3479a915340a8e02a487af51ff68a3f1ded064e4f4783cb81df487a143f003ff80a3c1e980f552226c08cc8dbb46dfa1b440dac0e4e071782d5cf3fc7a950924129b0e6da47b48f0424bd206686d406d381b801b8c1e700200a11952cd20827423e010b8493c2d6c206686d406d387a48301e736e113608ee02dd11f5851f81df01dbe8775076f079dd1136046646dda36fd0da206d60727038bc0c9c8b5609ee05ce85cfa19390cbc8b870c1221864186c426216ac79d60ae01622125e9033436a0369c39b68dbb46dfa1b440dac06e50717979185cfa19393cba1e464312018940ef88ffe433c016b820668c96436a07258497a2e7d0bc40bc607fda3bd90cf005ae0819a1b501b4e0dc6024aa12592e1e9d5906dda36fd0da206d60372838bc2d28253a125e864e4ee6877803c4e877543f021f550cf01df2081d2715c25c686d40477037180e4a180f024aa1195096c094e4372a1b440e2a05ce45cda16e4165e065e43370c968f0c219e0200c8efa47eda39390e508b5b036881b5025c68dbb03708369c2e1e12563c180efa43d0a3f6d16b6103a4971a1b503ab20da706e307228e6c477c820749c57036a0369c1b8c1dff076fa1e7125c6849544770603cb87c77ed14b41c8a0e2487708ef82226c3ab20466497181b791ddc8da602dd174885ad016b8777424bd3bc20eee45ad0603c26c218110232a2a790970094e4372a59910da21bda24e105ae39b1092f45cfa2eec0bc00f2e478b23b790cf00b5b081d24b8d0da808ee06e30603c265804954232a12d84a741005164c1ccc0edea10341e5c8ede433c016b8207492e3436a075640dc0047c4b5a95af8eb583be91dbe8775033c076991136046646dda1b791b7e86d106d301b580de00e4e06f3838f81c0e0e2f054f274790b7852e20802892f4ecc02a790e028e07436881b580da006e506df8253908ca96692035064e4ec8073e808ca84664e83022783a18197a0802892f4327218700cb41d714bbc025b8097004ba0232a36ed1b7e86d1036b01b401b6c06f00707838581c7e0e2f04e382e6916ec066502b805b30104e858a48ae0c378497a5964129c86e54368836ece6dc24bd173e9d5745dd02efc0fc0867802d7040e926c212e3436a02a791b8c049544b7075642658253a125e84ac37c5092f4ea101e850cf005ae081d24d8425c686d4054f2369c1b8c04954b87a25b81b768dbf436881b580dca0e2f2ced04014497a74c5200c8e4e439421ca90da206d406d7836ec1b4e06e80232a11992cd2089b20371d1a444d811991b7686de46dfa1b441b4c06d60378039381bce0e3e0703838bc153c9d1e42de02d5c2e74193939fa065e44e396758200a24bd0c9c9cf00e7d0119508cc9669044f074180cbc9d0c054f271c8380c24bd0c9c84b803380253937b01b96125e8e4e439521b441b5e0701037402a790970253a0c9c9c2808619c608497a19391b768dbf436881b580dca0e4e070385e744a7424bd173e864e430e019680ae2129b0e6da36ed0da206e50707838581c7e094e42b805de00b88045802c525df42c44100508ca966923ff092f481d24b8d2d6a06d404a7259641b8c06e5424aa1b441b765c3e152c05460e5a03cb81df487a143f00297c14bc092f4327272d408cc8dbb436881b941c9c094e432f21714383e04580b6016c8844f1c8085ab040e938ae1813036a01b801b8c0e1b07130727c394e077502c91c988200a24bd25c69c8a44ad010381e6c8a5a08f90401420681df91dbc8a5e052d011f0971c10050c9c9c8a076fa297c14bc065e4869818f80b8404654b3481681085c209e125e92e3424aa25682e1e864e46dfa434d0dac06662279092f432726f2837e2065e45c382e690b7c8e27438a21b441b4c06e5036f101d836881b400dca406e08f20b5b25c7055002a88ada83662366d0cf40cfa06ab819f022de15ba229e1b06381030fe0ce816e70c411778054f252551c0e8456036b1bed838aa40a0e0d431b864b439390e5486d106d7836ec0e2a06e82061067a067d035d81b0c0620461fa3078b10c24bd0c9c903a49b0870d00da8065e46d3814e038340a9e42e722e6d12be05c50869825392ef806e54298a1b446ff440e90da80da70e0d01739382085b90372a1e710da20dbb30231aea1d3d0e4e439421ca90da206d406d7836ec1b4e06e82e2f04590232a36ed0da20e4e382707154717a1b440dac06e506df9717838a85ce832721979186c6efa125e864e42de019982ef0253a170e0c360b1505302f710b9e464da6ff40cb286cc46cda19e819f406c8035e05bd432442e791936861603340176937a419222c8c04d109c304d0102d05ce45cda16e4870c38bd37d486d60457036fc232c17040b522e6e0e2a8e2f436881b581b7e0465423321160970c256c2e0a119a125e88ee04a721b950da213be438a9788831c065983688389c0e2a4b9a0e3286d10e3905190c9111481aed04014971a40e90da81038440b820f8966c24bd1c9c8728439521b440da80daf06dd8369c0dd004654b81101c822c8193908ca85c106dda36fd0da206d6070b039381cb40e2f058b240180cbc8b9b459b814e0338c24b919368fff0291012681274097e2c75092e464da29184f7424b9096446d6173c8d1a48c4a33f817ce0d970c91057502ba059485cf2326d0d148d17468d219e819f40cfe06bb036181b2e18550c91040045cf2326d337c9b0542a802a981cf4075c07db010140ba405d50db522a1822fe8d1b43472347d0cf40cf7067f01b040d900d2f036001b380c928648426ca18e40cb28cbf0bcf9798864da6d4c305289e60dab218a836b01b5a4daf8196534b0366a1936866a026ca1921229034ba0a8a9b541a9d09fa0d8312598324a1b210cf469ca13cc1b500d93864984972326d3610184d0d9206c9c0c908509028506cc40cb286cc46cd219e819ee068a0352035380d8206c00247215150952052c43091aa88bc321b7922808da605bb81138ba44326d197e066102a2a35390d50867a067d835fc1b0e6aa21b2c8cfb069b1b0784972326d193c0a67031c819210d9086c94365236590cf40cf7067d033ec1a360d46035b01b181a9e0d360286231790a8a9027423f012240b288956094518ef0813a10f07d346b440c9286c84364a1b291b2c8d97433d033dc19f40cfb067f019e41a360d3e0351036181a6c0d1a0d782279894a46b7835cc1aea04f3068f034e269fa0800892e4467811a0247429fc35c299e80757a14703ab427b822fe84fe34d11ad704f301001204e89ae021e010e4d2e41001125c88cf02340247908783afa0800892e464da2798352088cf0234011a41d9c1a9d03ab214701d5e89af0d518123914f41aa6433d01b040d900648431c86ac40cb28cbf0c2925e610c3c8d77467b81b00bcf42e791b348d9b467b833e80d8006bc02ed22f3c0c3c979e0c410d460cfba18e428641a291a34867a067f067dd1b2e5eda1936862a0ce3027ed14fe048e4345234690cf40cfe06bb01b301b2e644a08009a560d44a4a5133e68d864212924682002699834d01a710d3f245fd1a3c9629467d010940872505e08009a7a4212810a092c4100134e4867a034c0409d087208164b0f84d9869704d9820022e7917dc11d4026c01921102c8d96421c9204839ca147039c410010c540c570cd90409d084a0439021e0696d23a80e7f102d0b9e42ed235dd19ee0d2f09b309ae04d7867cc34a0862a062b99e68d1ba29e812f604bc0d23219e80d301027421c868f4840434f81a8c19f7427b018e40c90850c46cb2245890241a60204e843c1cff0b9b42e722e18aa241001125c8b9e464da683d08800442040301264344206484285018e40a1219f7433d01a281a9c048e42a2a48a80cc25ba6173c8c9b436421b250d94867a067b833e81aec19f7434f01a941a9e05da464f0299c0a8a8bcf23ab04004d03019210d908d96433d033ec0cf20d3633d50400464da14280c7205090cfba19e80d140d4e048fa151508720661040b251e432cc2e7919368d7603661800820023a3c252886c146c3219e819f40679034d020590872409e080099ce125d0b9e464da65f40cb28a67031c819210d9086ca433d033e81a8c06ba06bb0367c1a9e0d8602ed217d40cd88c3f4ce58151509786732119e046913f70fff338f0fff04fb0143108fc058c0b810c9b4350a1a890cf40cf706bb01b300d92644a0800892e4ccaa102408d0046907670667d13cc19aa0ccd261a519368698469b219e819f60d76036603658c8945c8830d089be434c21a690cf40cfa06a3035d81b0c18521435064946cb233ec1a6c61a618ae5c7a30d089be4be601a612348417e08008c9b4cb2a203c1d1e197444f3026f90d30869a469b219e819f40cfb06bb01b301b0c0d960324a192130a45cf60b00186216de055c0af30b9e43662366d0cf40cfa036401af00c9297be0c910c9b4c3422798137c8698469b219e819f60d3e06bb01b301b2c09ee0be885c8832cc658513cc09be487692948c73263c432b489e604df25d5d16363e9a1936994c48bfa346d1a3c8d1f4c10819e819f40cfe0b9101b200d7806ce32250400449722e79193699200324a1b210d9286ca46cba19e819ee0cfa067f019e41a360692069f035d80d9806a206a7836181a3409ee0b91013f92e3c8659453f029d80a5004700bf181289102c88fb048fa1098108e04b5466b0485c2076187a1936862a062b8644513dc8d3e469fa1a810cf40cfa067d81b201b360d7a0be88659849722e79193698f9032421b211b2e867a067f0346c1aec06cc06cf834680bb48659430b05ffd14ec052804fd019b1094484b4091d0b9e4c7a218e00bb4986b1aed18f019370b9b484706e58c7798698c360659864da1a611a6c867a067d81b301b2c06494c0a064885cf2326d309a18684c67a175413cc09be434c21a691a6c9757433d033e819f60d7f0366036181b2c06494324218e42f40196631400649436421b251b2e867a067b833f80cf20d1b06a3035d80d9817ac434881af81a34117f0c5d229d814ae5d060800892e45cf2326d3152863a031c817690cb2860e02f625f0d24c4853c025501241105c564208008c9b4b21a286914ce08fe032ca205916dc61b608008c9b4c43819212c8686c84364a365d14ec0a7a0533819e819ee0cfe033c835180d9817ac43488346814348659447f0198030da205a125c8b9e464da18e80c72180808bf861b00cb286610330018a00bb48d7646bba19e819ee068a034801a601a8e162c0251261b42a3a853c137d180b080106cc433d01a6013cc26fa173c8c9b4c1482798137c8698434d234d90cf40cfa067d835d80d980d8606cb019250c909852032ca19a00c70118b0c3d0b9e464da32fc0c5016f50c3d0b9e464da13d91a7c8d3f4350219e819f40cfb06a701b040d900d1e06cd835e80c92864848bf860c80cb286390334018e0305205da45e78279830f42e7919368661065f818a0304e182902ed227988d941ee50a383d7a141e09e60a8b05a90fc3064e472703968bba4326d1a368d1e468fa19e819f40cfe0364034fc0d9c06494324227b90c545cf62ca08b86249b103348f0977c86dfa434d0dac05b92279046e04aba105424842e7919368d1e468fa33e819fc06bc0367045b02ed41001125c8b9e432421b210d928d97433d033dc19fc0679068d835d81afc06a2068d013f913f68c57046f011c00bb484a2440b2185811f605f84213091f8200224b9173c8c9b4335019a40c70054542ed214a018ae04a24b8f211c0102c88fb048fa211c25ac2e790c928648462b818e02ed4299c0c7210462e83067a067b85eb10d440528046f09fb831401838247692624573921c862b818e82ed41001173c84c8078f976382de0cce836a17a4831c8648864da1b040d90064943242313c0cd00cce460d861e84972346c1a8c162c0945064e470301ca02ed82a7a0df206fe04f78511829404a2865f818790b1818620cbc8539153d1797125f10ea0e0316a808c9176b19370701438221b441b5e06e5038c127388390b9b832721c050e0886d106d7839380e30065e42dc85ce8b560b9b8bc1840183340c3f8309177f8232a119908ac49da244c30fe0c40926609cd0bfa186f04014232a59a408ac209e14de08af054f25aa4232c19c432f41b950dd086d106d781c540e5412fe0c9d0a5f0cbd06c1036401881197e1926087c087b104f0728095590b384f301e2116365d62125e86d046d3a1b440da807010859a257c54f426f919368698434d234d90cf40cfa067d81b301b0c0d96061fa18810c92864843341170837504b08380a38190da206d4036803718b9b4326d1a8c06cc050ba18e432cc1a7920981882125e864e44af814c0a3dc1005092a8496423a971f8200a193916ae16500413a11d4092c96684370a41a50b7806d102e11453852d0a9e83c522d1c3c4418a82e12971c0c930484104f064944ffa1b2519ee1a8a0802885f021704f08200a24bd08ca8466422b022bc96ec1255092c84014232a1199085c083e104f0906129d05190315014a427f41840310436fd24f2173a146c26fa08028b1f0232a1199115c0897104f139417370401424aa12590902407e0cbc85b90b990be70bb504004360a36190d88867a067d033f80cf20d1b06ad01a18b69419652128176a193686c146c3219e819f406cc03650453032cc2e790cf2867e433d033f81aae06c106bd82b690c4085e80bb508b612ed04d609e10816483e84a840adc884f117510a81b771669422601b7920f6275a0802846546dda1b440da00dd70413a12044bb42d5c2d5416bc42a496a68b4b85a4c138e168005c30241820d2249e125e90e0436a03718092a896f04b702e6d153c871846d78704854b16a28703a1b586dfc25b854f443810da80dc604830495854d040191c9c8729436881b580dc20de6037901259138e5a021bce8da6038b129e84b78b9b8200a24bd0c9c86f0437921b440dac06e1038a81ca4173685ce44b781714124e865e4210020f80cca275e2ccc1006125e86d046d3a1b440da806e1038a83738092c95690b9d092f45cfa19390c38065a033802e6912bc0b770274a27590be2309e0898119a092c90fe2167083e021004e9832721b950dcc86d106d301c040e2a0700054f22e6d0ce014ea125e86d046d3a1b440da80dbb06e7011991136253a125e864e46d3a49350da805c206e701ca0216692ab129d0400443b15b0827a8efb832421b210cf40d3e06a3013d850bc13d439ac13d476fc13d43cc424b91936852103e8a19d02a2c100110ce086f102d06450a61022dcb0145274a51443b0310417d42ed411f814cc285a0c0c2b6e1a368d1e433d033e80d3006bc0a5104e189138679861705da86cd93c6867b233dc697c17d461fc2e790cf2867c433f219e819f40cfe034c01b041b360d7b0270a4f180bb485e90c410679433e219f90cf40cfa067f01b041b360d7b09e310f083050c3e8497a57cc153c92570380a381d0da206d60372836fc129c94954497a504d0958119a09e215874ad8a1468087204350a88054c42a1e150c0a9da543408008816433ca33d90cf8867e433d033dc19f40cfe069d835380d820d070693034781a740d9b06bd85298ae9413d03d3454782ab884e20a510570914ec0a6705330572109e83d3a125c8c9b432ca12890c22044a139f0c9b427a03d3822fe13c60309015150c40861e4295029580b181080432ca229c08fc0cd6096b15af2b37086e102d04014497a2e7d0c9c899604cd03b790b5c143f04a721b950dd086d106d781be80e2a072a028222e6d0c624d362af0892f43272525d0b5c14ab4a68a1b8520d2958c036894d48200219e42a928424102d06e5436881b842956149a0eed155f0ab981005125e882746d3a1b501b9c072804a722d580c9c924d49e390b3826a0a078200a525d0b5c15720413a13d077fc24bd0da08da7436881b500dc20dce0859a125912b6253a25f22e6e0da08da74926a1b440da80e47039404be4859c1005081a04142ab504f4027a8f2f85ab05518a68c100111fc047e040b242010cf2897b296f0679433e219e819f4068a068f11b88270247f81a7c0d46027b0a168a5305504a6e425390b844aae091414320a3415134301054302a1e153a027a07a28200254402a1a151e0a98852892a608d7b44d7148e827a0f568200252891aee8d7a46bda547519ee0cfb067f0299c1a8e0d8f0350019f818ee04f6040b223f850d413d03d4c10011aee8d7a46bda33dc19f60cfe06a381a800cfc537e2a18150f0a87213d077f413d03aa4542d09e81e9209e839ba09e804f507ab03d380f5207a2420022e791e5e86120a7b226bc135c0816433ca19f90cf40cfe034c035ec294e138608008b9e464da13810d30869a433d033e80cf20d3e06a3036380d980d86040b213d8278c061e447f0285914348cd705f38c77840b213d811fc285a29b414ab292f092f432721b8520d286d1037283938278e253a135c1382125e90b342e721b500e2a8716437c81b441b4c04f8037281ba825b6094e423d04b08497a52a4129c86e5437421b441b5e0715072381ca8a5a42d582e7419e811be4a020854205a16ac52c6276834da0c8045420c9c8b9b42e1019790c620641192d05ae0477849685ab147f836886e984cf85da83c283d1909e85256183e176a173c860228bf0cfe06bd85da88241488867f0d7b821e0e9e821e0ee6821e03b78292a84f40ee1099e102d0a9e4380a381d0da206d60970836fc2334411c40b430fd0be8421a0bd005f40bb5055a102d0b9e4603018042ed41a110d0c867a067f01b300d885172163e51822348355e0cf4346e1c5c518a0cbc85c20b99107e1b3704e0432ca469034c4489868dc1b440e2a518a173e864e463f019000cbc85e6439421b5038d419390da08da7436881b501cac0728249f0592167d05c10b9905c1167d13f328a50c070bb5082744d3850689e306208327242cd0b9c86d4038aa42c10da206310727065e8200a193927b613e40a07850550c8014320859a17390da8071546d3842c10da208274318839382872197a1dbc8476024b2504d20f21b8a0b5c1dda08f40897025821ba91b4c071605c38b9a8497a193916ee095e02de016e812b60b560a1321b500e5014180cbd040145cfa369c0db206fe070701c9421608827432622fdc0a228abb0281042287171271833e0816895584b085cfa503c2f341005173e899604cd0a078200a2e7d18cc13fc436881b4025c20827423d0269c0a0c8df6437e236980dac0724036d032690bdc108a125e8b9f437d01c541c8e05ce464d2256c17bc141a0802892f45cfa2658132e099a0320814451bf486fe436881b500df410b344ad8a07832721c650e3486d1036a01c540e5010b349e38b9b8200a2e7d1ffe055402aa817940f8807da47dd03ef8081c041005dd02efc2698077549cba19e0277884f40f4b05bc21c30c9b46731077833d0d9f8368838582c4449a032f43259143c1416125e90e90c9d13a209d9a1e950a6a13b50954a2d589b0c2d589ac433ec346424bd0c38046546dda36fd0da206d60372838581c7e0e0704a72296c153c85350537030dc2c4c24bd0a6c04580232a36ed0da20dd7070b0393825de896f0b1107e0433a028dc9c9449e46dfc113857dc27980c0a0fa742d301e9509e8053509c42401926c8393a270088af0232a36ed0da20dd7072702438977c24bd26d00a9e492b81c050e048e074368836980dac06e50377036fc129c846642560226c1e6c84d4058d818480a0c8620462791e38497a296c129c86e54368836ec08b211960e028e07438221b440dac0daf0372836fc0e3040c20c9c86e5437421b441b5e0701038a81ca8153c8b9b42970170832f44bed09e20a9b05478152809ea04f4079b23e9d0c0c133e03f0219d0146c4c76125e85ae099604c810c3806e146e32371d0dc89069436881b500dac0daf0727042cd1c7607262643061c0372a1ba10da20daf038a81c701c8e072a05cda1739181c4be6092c8495423b12aa824284c18124c86e1437121b441b4c0dde06fd01bb81bec04dc026a0289d0a0c8c6f06278323d0d948cfa06c302c6c0c24188208ec0b570497a1255252a86e1436881b94939444185cdc18481b0c188225ca048525e9064e464d219310cc8066e0cbd12f0436881b8416ae125625aa24be0c9c846544bb236fd0b8a06d6032f2381c0a5c2a7a0b7c2e6a08ec0b57024b243f881d41005125e86d003728209d112e253a080286d206fb0209d107e083e140f06e5081491e084db81598219424bd1b9c0dda0878894e8200a24bd08cc8dbb436f236fd0da20da6036b01b400dca0dd7072701ba81c0e0e2f0413a4018256e094e429b012088ec424bd0c9c84750957a257c0b780a9e4537065e8327212c11734853021c305bc0cbd0482129d092f4457814d4129c8a5b153d04590f49097e0a8b0b5b0fc3092e425f025e8251417105cdc1b850da237ea125e86d046d3a1b440da80dbb203d1069092b0b9e464da18240c14187a18ac165609a4138619f41a6a0800891f4248247f493bc24bd1b4e924d436a017101b9c10b342dd094e887a0620834504908200a1078104e86d04368836dc43f41b58717c2ddc8a0447ec40b42268413c1739211e197a17368b86129d0b871737092f4327214d814dc094e432f21ba11b5e1caa0da2393a0c22196620981a7a0cf406cc03080659864da19250d9086c9433d033dc0d980d9e06630659890284908902891f837d237d90da20da60372839380e04106e23bf0cce0cbd09ef0a2506d046d3a1b440da807150394106388d20659867d01a68270c326d0cb28c7a46cd233dc6c7c2cd924048e1e4825906e8324a17b10d928cf70d7d0cfe0d890fff058f8fc7858d8307815bc90f30c410b1b056f2410d0d588cf70d6305650b450d0e036404638324c19e8909c19e8360c1b211b2e867a067f0346c1a34487622f8118908bf849085cf217a80bd0064948a686208324217e10d90867a1afd069809c104014859a1b501b4e0827444d011991b768dbf436881b581c9c0e2f2163068c467d834d8270c42cd166c86d40e2108ae104f067a0d3108fe18f5067a0d15047102380c5e8324a2f58270c165062f419e834e41199096086de46d306ea84a722a7921701b960c5419660da236ee0b822e6a1936869606cd0196514ac0529134d11d6129d04a90945114d0c93047e094506d41b4f11db125f1006153d06ae467f034dc270c1b941bae094e42e2011604bb42ddc258427382964326d0cf2867c433d033e80d9011b246cd917385cf2326d0c44076a0324a45bd0d90867a0cf30b9e48dd22f9c0c9086c846cba19e819fc0d1b068d11b888be0462422fe247e0cb286380cd909670a8b0816447d84a285cf21b040d90061e45f3864885cf2326d2346061e45f3818580c9086594364219e83664326d0d828d86433d033e80d9806ca032ca18e03244326d0cf2867c433d033e80d8206c806cd818790c9086680cb3043c123d0c56062b84748324a2f3c2ed411384a74326d0d148d17468d219e819f40cfe0366036181b2e45d2125c897b025e04a2864da346d1a3e867a067f01b040d9006ce030f219210c928638065f86598200210d80874205a0c501966125c8b9e434501b20123e864944bd83158094485da468f233e835e42e7d2118861922970b9f42b3010c917f62c5a173e85f022a9060603028fcf82f90cce861b02c590b3c19c609b4289e0bb4867a1aed10ec0d9506290c9305fe0ce305590bb511450d93067a0d9106c8433d0d46867b86b6832721870846c33e80d3413821b7e90d3436b02dd81c5e173a0802912745bb842cd0b9c86d4038b238bd1b4e0dc606d301b580dd40dbf0258211d4104e887b0463a10b824ac1005125e911d443d810f8104e8da7487e81b501b9c253a125e9110083482e6d092a87154717a1b440dac06e506df82539096c231e125e864e4882025390dca86e84368836bc0e2a072a02e722dd8870c24bd0972096f0463a12551b7c86d41b8d064e43682369d0da206d4038a81ca0216c42ce085811960adc8d86467d0d5a82e20976882c85da8270a18810d348cfa1b0d07154825894e84a721b950dd086d106d781c540e540b9b45c3865e8497a19391b9c0e06071701ca02166894e45cda12e80b8a0a9e4333065e8497a19391b768dbf436881b580dca0e4e0717825390cbc85c51737056e427021ab919fc34de0a70197a216086d4216706700cbd092f4327217140974065e454f239390da21c060da838ba17368b7602e2865e871701ca0200c173a173e871a039281799192c85fa193504ee46f321b4437ac2cf90e2a86d10e230c9b44ff2198057b42abc2bd41001125c84400220845c883d070a8366219e80d3026fe0bcc89c704eb217c4274c1af119f4366e0a9c100645cba39390da21c56198e1852170e0619162d0c670ead0b9f45ed02f7c64d42e790bb48ac7482c0d778483014e44bb41001200a24ba19f419f208008434209f0da61bcf0da60e2d0da61bed06d0104f0ce70cb3092e47ff81f280fdc128a0b88253a0b822e6e0b880b77129d092f42608261c4a7424b920c2326e0dc28dc6436881b501c9c0e2e08030b9b831905e6832b032b8251424b91936893e049f865986738183831043078310433dc6ab41255092c8484023c082782dc02c782e7410e0156c2b7a0870205a0b28882f112d0cf70d8506d10dcb05da440b235ed19fc19fa0cf406c80c910aaf060f057884ad85ce836881b500da00dc60413a121024ac30782ed41ca0200c40ce08028da706e30209d120e12561b7c0dce07170119908ca892f45cda17390972095e129d0536129d06d10da10a36030284e18200a369c1b8c0495424b2241c11de209e1b9c0465422c094e84a721154413c2d780f9207f007f390068497a19391b9c0dd6070301ca0200c0a9e4537814e0129c865e444d811d80b7812c22002193a102c84a2433e233e868f419d819de197a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17035 21130 == neg 20 ||| pos 23 ||| neg 32 ||| neg 38 ||| pos 43 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| pos 23 ||| neg 32 ||| neg 38 ||| pos 43 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17035 21130 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 15, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 43] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 15 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| pos 23 ||| neg 32 ||| neg 38 ||| pos 43 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 107)) (b20 : f 20 = true) (b23 : f 23 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = false) (b56 : f 56 = true) (b72 : f 72 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b100 : f 100 = false) (b103 : f 103 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 46, 65, 77, 86, 113, 145, 168, 193, 200, 207, 215] := by
    by_contra hno
    have : (neg 20 ||| pos 23 ||| neg 32 ||| neg 38 ||| pos 43 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 46/2=23 by decide, show 46%2=0 by decide] at ek; simp [b23] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b23 : CertH5.Sinz.extAssign p w 23 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (23 : Nat) = CertH5.slot 22 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, true, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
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
  have b100 : CertH5.Sinz.extAssign p w 100 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b20 b23 b32 b38 b43 b56 b72 b84 b96 b100 b103 b107
