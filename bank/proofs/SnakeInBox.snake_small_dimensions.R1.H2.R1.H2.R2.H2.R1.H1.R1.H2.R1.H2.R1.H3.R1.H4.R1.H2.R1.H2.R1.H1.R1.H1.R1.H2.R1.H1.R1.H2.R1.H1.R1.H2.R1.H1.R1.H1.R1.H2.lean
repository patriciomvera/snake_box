import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))))) (.fork (.fork (.fork (leaf 2348867587) (leaf 4496351235)) (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003)))) (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (leaf 7147429601283))) (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 20341837570051) (leaf 37934023614467))))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 81923079708803) (leaf 108311358775427)))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (leaf 21441483431939))) (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 83022725570691) (leaf 109411004637315))))) (.fork (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))) (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))))) (.fork (.fork (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666164741) (leaf 40133852209157))) (.fork (.fork (leaf 40134925950981) (leaf 79790579942186610048679940)) (.fork (leaf 79791760533807327459983364) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404))))) (.fork (.fork (.fork (leaf 79791760605869320014209030) (leaf 79791760605869320014209028)) (.fork (leaf 84122371432583) (.fork (leaf 110510650499207) (leaf 110512261111943)))) (.fork (.fork (leaf 84122371432581) (leaf 110510650499205)) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 1138699) (leaf 14844279480323))) (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 1155085) (.fork (leaf 24740152582149) (leaf 42332338626565)))) (.fork (.fork (leaf 24740957921293) (leaf 42333143965709)) (.fork (leaf 42334217707533) (.fork (leaf 42334217674757) (leaf 42334217805837)))))) (.fork (.fork (.fork (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676)) (.fork (leaf 81000834017446539126980612) (leaf 86321394720901))) (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493))))) (.fork (.fork (.fork (leaf 112711552966797) (leaf 119691183188135269071143044)) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 81605370651179753903570950)))) (.fork (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 96217938927759))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120295719893927177397289094) (leaf 1187857)) (.fork (leaf 9346855575561) (leaf 82209907429036952849072140))) (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 114908697059469) (.fork (leaf 114910844559501) (leaf 120899075936032527735685256))))) (.fork (.fork (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 85222151577731) (leaf 85222285795459)))))) (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 83417800140907063963435012) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892))))) (.fork (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (leaf 117110136316053) (leaf 117108525670533)) (.fork (leaf 117110136283269) (.fork (leaf 122108149311589196837830788) (leaf 17044108140551))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650343447) (leaf 30238247673863)) (.fork (leaf 30238650327047) (leaf 84023517438318590189256710))) (.fork (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))))) (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 100615985488007) (leaf 118208171532423)))) (.fork (.fork (leaf 118209782210711) (leaf 118209782145159)) (.fork (leaf 122712686017380005652349062) (.fork (leaf 1253401) (leaf 13745439023113)))))) (.fork (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 101715094462613)) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548))))) (.fork (.fork (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 2080612379) (leaf 1946378259)) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 2080595987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2080595979) (leaf 3959676955)) (.fork (leaf 3959644179) (leaf 6107127827))) (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))) (.fork (.fork (.fork (leaf 10537361555) (leaf 10537361547)) (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 10403078283)))) (.fork (.fork (leaf 12550627475) (leaf 12550627467)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 33537051025429)))))) (.fork (.fork (.fork (.fork (leaf 51129237069845) (leaf 33537051025421)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 86322065875085) (leaf 121506572230805)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))))) (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 87421577519247) (leaf 122606218076303)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53330676293661) (leaf 53330676293657)) (.fork (leaf 53330676293649) (leaf 106113677910169))) (.fork (.fork (leaf 106113677910161) (leaf 106113677893785)) (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 1335331))))) (.fork (.fork (.fork (leaf 21442960056323) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 1351717) (leaf 29140078370853)))))) (.fork (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (.fork (leaf 55528088969221) (leaf 88255274378863047984037892)) (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))))) (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))) (.fork (.fork (leaf 99517413499013) (leaf 125905692565637)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (leaf 30239321546759))) (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))))) (.fork (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))) (.fork (.fork (leaf 127004935774343) (leaf 127005338427527)) (.fork (leaf 127550160291368085293949090) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)))))) (.fork (.fork (.fork (.fork (leaf 127550160291368085226799238) (leaf 1384489)) (.fork (leaf 22542605918217) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 101716168335525) (leaf 128104447402149))))) (.fork (.fork (.fork (leaf 128105521160359) (leaf 128105521160357)) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)))) (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33538124849165) (leaf 59927477723173)) (.fork (leaf 59927477723149) (leaf 90671650296583557193433100))) (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 95119232770189))))) (.fork (.fork (.fork (leaf 130303739125925) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 34637770743823) (.fork (leaf 61026049810447) (leaf 61027123585063)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (leaf 96218744414351))) (.fork (.fork (leaf 131404458746027) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))))) (.fork (.fork (.fork (leaf 1450033) (leaf 62126769446959)) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929)))) (.fork (.fork (leaf 106114751783085) (leaf 106114751783081)) (.fork (leaf 106114751783057) (.fork (leaf 106114751766697) (leaf 106114751766673))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 64325524299827) (.fork (leaf 33538661720085) (leaf 64325524299797))))) (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917195880447467618452) (leaf 1499191)))))) (.fork (.fork (.fork (.fork (leaf 30239992635415) (leaf 34638307581975)) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)) (.fork (leaf 100617327796375) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))))) (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558553)))) (.fork (.fork (leaf 66524816023607) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 106115288719529) (leaf 106115288719513))) (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 106115288604825) (.fork (leaf 1531963) (leaf 67624059232283))))) (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))) (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))))) (.fork (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 68723839311901))) (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 106115557073053) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 106115691307167) (leaf 140200686117039))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200686117023) (leaf 64)) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (.fork (leaf 4362592305) (leaf 4362575929)) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 4362543153))))) (.fork (.fork (.fork (leaf 4362543137) (leaf 4362477601)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575609) (leaf 12953575585)))) (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 12953526449) (leaf 12953526433)))))) (.fork (.fork (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808731320451))))) (.fork (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 55530236715013)))) (.fork (.fork (leaf 97926681079912863791333380) (leaf 97926681115941660810297348)) (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125907840344261))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 125907571875973))) (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 56629748359175) (.fork (leaf 98531217821735768159698950) (leaf 127008023060679))))) (.fork (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 1646665) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)))) (.fork (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 114912455614661) (leaf 128106595147973)))))) (.fork (.fork (.fork (.fork (leaf 119311039013063) (leaf 128107132035271)) (.fork (leaf 119311039013061) (leaf 128107132035269))) (.fork (.fork (leaf 128107668971721) (leaf 137825513366366805143617672)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))))) (.fork (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403999518663131274)) (.fork (leaf 1679437) (.fork (leaf 59929625469003) (leaf 59929625468997)))) (.fork (.fork (leaf 51132458639373) (leaf 59929625468941)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100344827939109294114947084) (leaf 121510062301381)) (.fork (leaf 121510062301325) (leaf 139035177109791426989342916))) (.fork (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)) (.fork (leaf 139035177109791426989293708) (.fork (leaf 1712209) (leaf 62128917192781))))) (.fork (.fork (.fork (leaf 62128917192777) (leaf 62128917192721)) (.fork (leaf 114912724066449) (.fork (leaf 140244250521373594172883144) (leaf 102158438020456222074355730)))) (.fork (.fork (leaf 1744981) (leaf 64327672045637)) (.fork (leaf 51132995510293) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974726246480931749908)) (.fork (leaf 121510330785989) (.fork (leaf 121510330785941) (leaf 117112149942421)))) (.fork (.fork (leaf 134704470319253) (leaf 121510330671253)) (.fork (leaf 134704470204565) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))))) (.fork (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 122609976631495) (.fork (leaf 118211661586583) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 53332287332425)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526963769417) (leaf 53332287234073))) (.fork (.fork (leaf 66526963769369) (leaf 103972048106303450790821912)) (.fork (leaf 119311441764553) (.fork (leaf 119311441764505) (leaf 119311441666201))))) (.fork (.fork (.fork (leaf 119311307448473) (leaf 1794139)) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 138003542139035)))) (.fork (.fork (leaf 138003407855771) (leaf 1810525)) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837)))))) (.fork (.fork (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324))) (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053717661) (.fork (leaf 143871470702081848601313436) (leaf 1826911))))) (.fork (.fork (.fork (leaf 69825498701855) (leaf 105785658223678075989245982)) (.fork (leaf 140202699579551) (.fork (leaf 144476007398866557538517150) (leaf 1843297)))) (.fork (.fork (leaf 53332690051161) (leaf 53332287299617)) (.fork (leaf 106390194929471084095537232) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 98) (leaf 226))) (.fork (.fork (leaf 6913040483) (leaf 6778806339)) (.fork (leaf 6778806307) (.fork (leaf 6913024067) (leaf 6913024035))))) (.fork (.fork (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)) (.fork (leaf 16309330147) (.fork (leaf 15772475619) (leaf 16309346531)))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 64328745918563)))))) (.fork (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))))) (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681061)) (.fork (leaf 134705544192165) (.fork (leaf 1892455) (leaf 61029942616163)))) (.fork (.fork (leaf 65427989127267) (leaf 57731273482279)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (leaf 135805324288227))) (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 135805190037671) (leaf 127008828350631))))) (.fork (.fork (.fork (leaf 1908841) (leaf 66528037642343)) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341)))) (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121)))))) (.fork (.fork (.fork (.fork (leaf 128108608430249) (leaf 128108474212521)) (.fork (leaf 147498100659037338362216616) (leaf 138004616012003))) (.fork (.fork (leaf 138004750229731) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989))))) (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 110016824868412175078228012)))) (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574823)) (.fork (leaf 62129856897071) (leaf 69826572574767))) (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203773452463)) (.fork (leaf 149311710749391465442230478) (.fork (leaf 1974385) (leaf 62129856913457))))) (.fork (.fork (.fork (leaf 62129722695729) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)))) (.fork (.fork (leaf 111225898279994892218925104) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 138005152948451)))))) (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 2007157) (leaf 68727597867109))) (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 112434676557187077582389332))))) (.fork (.fork (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980)) (.fork (leaf 139104664461525) (.fork (leaf 151125025727869210456785076) (leaf 2023543)))) (.fork (.fork (leaf 69827109511271) (leaf 69827109511223)) (.fork (leaf 66528440279095) (.fork (leaf 113038991888536552793096246) (leaf 113039213249465437307715638)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))))) (.fork (.fork (.fork (leaf 8389615707) (leaf 8389615675)) (.fork (leaf 8523833459) (.fork (leaf 8523833435) (leaf 8523833403)))) (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 16980599027) (leaf 16846250203)))))) (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (.fork (leaf 68727732084797) (leaf 68727732019293)) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))))) (.fork (.fork (.fork (leaf 141304224768237) (leaf 139105067245789)) (.fork (leaf 139105067180253) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 141304358985975) (leaf 140204578889951))) (.fork (.fork (leaf 140204578824415) (leaf 154751987681179281534091488)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))) (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (leaf 4227337)) (.fork (leaf 4260105) (.fork (leaf 4276489) (leaf 4309257)))))) (.fork (.fork (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345)))) (.fork (.fork (leaf 4292881) (leaf 4342033)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4276501))))) (.fork (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4276503) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4342043)) (.fork (leaf 4227357) (leaf 4243741))) (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517))))) (.fork (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4276519) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4227373)))))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 4210991)) (.fork (leaf 4260143) (leaf 4210995))) (.fork (.fork (leaf 4276531) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999))))) (.fork (.fork (.fork (leaf 4260151) (leaf 4227389)) (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4260159)))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4276549) (leaf 4211015))) (.fork (.fork (leaf 4260167) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))))) (.fork (.fork (.fork (leaf 4342089) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4211027) (leaf 4276563)) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4227417)))))) (.fork (.fork (.fork (.fork (leaf 4276569) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4292957) (leaf 4325725)))) (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4292959) (.fork (leaf 4325727) (leaf 4227425))))) (.fork (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4227437)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243821) (leaf 4309357)) (.fork (leaf 4211055) (leaf 4260207))) (.fork (.fork (leaf 4309359) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))))) (.fork (.fork (.fork (leaf 4358513) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4276597) (leaf 4211063)))) (.fork (.fork (leaf 4260215) (leaf 4276599)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))))) (.fork (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (leaf 4243835))) (.fork (.fork (leaf 4292987) (leaf 4358523)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071))))) (.fork (.fork (.fork (leaf 4260223) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4424069)) (.fork (leaf 4440453) (leaf 4473221))) (.fork (.fork (leaf 4505989) (leaf 4407687)) (.fork (leaf 4456839) (.fork (leaf 4473223) (leaf 4505991))))) (.fork (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4407695) (.fork (leaf 4424081) (leaf 4456849)))) (.fork (.fork (leaf 4489617) (leaf 4424085)) (.fork (leaf 4440469) (.fork (leaf 4456855) (leaf 4424089)))))) (.fork (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629))))) (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4489643) (leaf 4506027))) (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879))))) (.fork (.fork (.fork (leaf 4489647) (leaf 4407731)) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4489665) (leaf 4424137)))))) (.fork (.fork (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (leaf 4538825))) (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489681))))) (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4522453) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4522455) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4407775) (leaf 4456927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (leaf 4506083))) (.fork (.fork (leaf 4555235) (leaf 4424169)) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 4555241))))) (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4456943) (.fork (leaf 4424181) (leaf 4440565)))) (.fork (.fork (leaf 4522485) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491)))))) (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4489729) (leaf 1204235))) (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))))) (.fork (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067)))) (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (leaf 1531915))) (.fork (.fork (leaf 1138747) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))))) (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 745483) (leaf 1794059)) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 1925131)))))) (.fork (.fork (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1138803) (leaf 1990795))) (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739))))) (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416)))) (.fork (.fork (leaf 11543085075) (leaf 11543928876)) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080799796) (leaf 12214255635)) (.fork (leaf 12215017526) (leaf 483347))) (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))))) (.fork (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867)))) (.fork (.fork (leaf 13691412556) (leaf 13825064979)) (.fork (leaf 13825630286) (.fork (leaf 745491) (leaf 1794067)))))) (.fork (.fork (.fork (.fork (leaf 1925139) (leaf 1925267)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040))))) (.fork (.fork (.fork (leaf 92369177608216) (leaf 94568200896536)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))) (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112160387203096) (leaf 113259898847256)) (.fork (leaf 10201292824) (leaf 14698086424))) (.fork (.fork (leaf 15771828248) (leaf 10201489432)) (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11274616867))))) (.fork (.fork (.fork (leaf 11275624488) (leaf 11543085091)) (.fork (leaf 11544059948) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))))) (.fork (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (leaf 1335363))) (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995))))) (.fork (.fork (.fork (leaf 13825761358) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 1925155) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990819) (leaf 16643981347)) (.fork (leaf 16644333688) (leaf 94569274638376))) (.fork (.fork (leaf 98967321215016) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776))))) (.fork (.fork (.fork (leaf 109962437656616) (leaf 112161460944936)) (.fork (leaf 113260972589096) (.fork (leaf 11275034664) (leaf 14698217512)))) (.fork (.fork (leaf 11275231272) (leaf 16308830248)) (.fork (leaf 136350717116456) (.fork (leaf 95669054717996) (leaf 12550766636)))))) (.fork (.fork (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 113261241024556)))) (.fork (.fork (leaf 11543470124) (leaf 14698250284)) (.fork (leaf 15771992108) (.fork (leaf 16308863020) (leaf 136350985551916))))) (.fork (.fork (.fork (leaf 12550783022) (leaf 109962840309806)) (.fork (leaf 113261375242286) (.fork (leaf 11677687854) (leaf 14698266670)))) (.fork (.fork (leaf 15772008494) (leaf 16308879406)) (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550832180) (leaf 109963242962996)) (.fork (leaf 112162266251316) (leaf 113261777895476))) (.fork (.fork (leaf 12080341044) (leaf 14698315828)) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630))))) (.fork (.fork (.fork (leaf 12550848566) (leaf 109963377180726)) (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 12214558774)))) (.fork (.fork (leaf 14698332214) (leaf 12214755382)) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1531971)))))) (.fork (.fork (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (leaf 13691740236))) (.fork (.fork (leaf 13825065019) (leaf 13825957966)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 1925179))))) (.fork (.fork (.fork (leaf 1925307) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371)))) (.fork (.fork (leaf 16644530296) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13691805772) (leaf 13825065027))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13826023502) (leaf 745539)) (.fork (leaf 1794115) (leaf 1597531))) (.fork (.fork (leaf 1794243) (leaf 1597555)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616))))) (.fork (.fork (.fork (leaf 113263120072776) (leaf 13422518344)) (.fork (leaf 14698479688) (.fork (leaf 15772221512) (leaf 13422714952)))) (.fork (.fork (leaf 16309092424) (leaf 136352864600136)) (.fork (leaf 113263388508236) (.fork (leaf 14698512460) (leaf 15772254284)))))) (.fork (.fork (.fork (.fork (leaf 13691150412) (leaf 16309125196)) (.fork (leaf 136353133035596) (.fork (leaf 13825171534) (leaf 14698528846)))) (.fork (.fork (leaf 15772270670) (leaf 13825368142)) (.fork (leaf 16309141582) (.fork (leaf 136353267253326) (leaf 1925211))))) (.fork (.fork (.fork (leaf 1925339) (leaf 942171)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16643981403)))) (.fork (.fork (leaf 16644792440) (leaf 1925235)) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcbc91d4c7d443f8a16850f428355417b139a9852e82e4a53531ec9048c82c6417513ea9860085aec3d760adb0f6d8336c2e8e0c410406835441a5934a98b648346c16361733045985fcc1c163a290b9487e443cd13b29846c827e2565309a30f518230c158639289694c5ccc3dd60a5b17e44e4a6147a0b1305118388c7c530cbd1714c2e4c1bd6262985598256a745316c9061a87fa4103217289e14c5fcc10160c0b0b9982acc13660d1b06f58356c5f930a3d05898268c3d4608c3056188f26197a0c2305c94b7262dd20cdc9ae4c268c16f2171b05598262a639317330b4582de27d930b211fa04bb26186a17950fcc82ad413960bcb0b9982acc3dd6098b1fa4879e271930d131464cd5242e3530c98b998272a419337d104e54fd26147a168319444dd2611661eaa93a4c7f0417013b498b9485b4417013349950487baa46930b5505b44f52619d609131aa4c2acc3f3525499b3885c1272930a0d05e04a5263e3616b30575485263f363e498559833aa5c931e79061082de24c9317550f424e926104a09f89524c7bc41781324986008de043d913c49859982e0258930cc90b5087eec15b60d3a9424cbf44173530498400828f412720e39065e82e0477130beb15c4c26cc3d6533898400828f417020b330f5985ccc13660db30b4582fac16c20cbd062c82de24d130cf10b788ee025513285105d44ca261b060cbc9144c7bc418813c898f648332415921709047882ea251131f0905d44c2261cca2e5104894fc262e660d1a9784c7eec10f60adb0f6d859ec14762c109184c2a243e3a0cc89684c2ab43ea216b09284c2e8414c20b809484c5b0c5ce238c09084c38f42e4609bd05218209c15b60d269504c5ccc3ed532098b6c82b64781309bd04dc83102681317cb04d185acc3e352809861a828f41832091d055a8272c179617cb0b9982acc2d661eeb0fcd87c6c197a091314f8c2ff43d4531f186208254419093ef18b99822cc3ed60d6b1d78c337410792af18bd083984170122f18f8d82ad42d6617ca9a78c2ea43fa23a509c78c8e04144d28f19338835aa61e30df105e0483c61c7a09bd1e9887b241c7a09bd14d88309c144e17d10f6d8376c3e621f0704bd82d443e0a22509f38c346c13452e7194a882c126ce308b30425499c6116609ea9d38c2c1c1bb60e3a9938c7b242d761ebb056d87b6c2cf60d0705d485d5419092071856e82fa27f630a3d0fa587bac1cca3bb185f1832f257630d4b0fb58326c173608a5061e8344c173a0ce294d8c30041c7a08d9066c8bac6188236b184de89ac63fb6083b04934aac6180217230f6e82be41bf60bfb0bfd82b6c3db60ddb066d859ec1476177b04dd87d1c52620c410be88d4c27a6316bb056d8209a6a631f31055887d442d592931860087b242e461edd04a88b0443e6216b106e087f442d5a0ba9061685d5416d124318baa8261270631ec90f9887d1416a217d505d44bf46197a37d18b9987baa4fa30d1306528af462f3608b305a548f461666173306d94b7461c0a09050b618314273a324511a684a74617fa092298e8c30043d92082705138249c15b60ddb041d85aec3f76097b0fed8cd4269a30c010f64837ec2ff61ffb056d8376c2fb60cdb0b3d826ec14f63351862083324159216c113284d5461bf61ef892a8c24141346295184258c54611660b1a90a8c268c7ca31fbd06894b9463e96173305cd4994611e220109d28c7b242cf617071128c2ea42faa0d449628c209c15b61fba9228c37ec6e822851856d859ea60a31ec9065c85f443df21f31138882d44104e0a27056d8376c3f76097b12c8c332473230b0905d44a646180216bb04dd8f60415b60ddb066d8209c18f617fb13888332415921ef904e082284188128918fde8328a61230dfb057c482463d860ca29f88c2b6c104e27109b88c26e413792711871e8310c108609bc9988c30d4147a0cbd05fe8244c182617e506714a44642221ea29888c346c3d452111851e82e341b1a16f50bfe832f274230cb90f7c4a84615b60cda9908c28f419061e83065e4b0463d92095105e087cc411e230118fe882ea240230ba904f487cc25fc316c9058982a742d3a1fdc95f0c332415921f09057882ea25bc30801061a828f42fc21fe11c4085b145942266105c082ccc3e660cb30f5985ccc11660ab304d982c2c2d160d2b068d824ac10160beb19508da84115a1f830f518268c72c2093d043e85c347e813961861a828f4197a1ffd04bc835e41bca17589330c2004147a17e10ff08e20459420b810599832cc3d6617330559826cc10560d2b068d8202c17d632a1045687e0c3d4609a31c608230c6d420cbd0bfe8fd041b1a1fed05fa4da862d920b1304c98364c2e5132a18b64832fc18be17289650c2004147a1e7504ba85e7c1bbe34011fa085ccc1a55372186008a48415920c7b053d8376c2fb609bb052385ac43d821f4c9490c30042d820dc11f10c5ac447821f4c9b10c7b242d620ab10ba88c88617a20ba89110c30046f820cc9063d829ec1bb617db04dd8291c15621f210ba64df0618021721065082ac42e9a23c184dd8f7061bb60c4696e0c30042d761fbb055885c84199131c1866d8276c15b60ddb0b5d87eec12f60cc9056487b242d620ab104b4827a4175138c18f9685b0c134530c1855687fd43e993f41845687e0c13193741860087b242ff61ffb06ed85f6c13760a7b066482b242e420b090f98825a417513e41844485ae419920af9053d85f6c3ff5324186a885bc478830ac9071e87eec10f60adb0f6d8209c147609bd068682f026f030d510ba88ee0618820ba904ed88e061bb6097a9ec0c38f42d7609bb056d8376c104e17fb04fc82be41a060c4304de49a061c7a171307218350c150a0b6e9e40c30043d9217110f8887cc2710308010b64834bc2e5e16af05c085ca419663b0185598202a56030e3d0bd28269416fa092504de82a1c2fb60e269480c38f419b60bdb0fed82b6c2fb6083b0b4382a1c124e092504de82df41b493401840085b24166617f305c0830fc2e51) (ReplayFast.packedGroup 6 0x1ed906204e956186a1783040a8268c51920a12962ac336c13b60adb06ed87eec12f623091fcacac643d912f958f48834c26f2b0859052c82552772b16e50bca82ad2672b0a1d05c18268c51920c129acac2994186d2595871c830e413a92995924a820b2632b3a1118bc4865611aa0ab49f4ac27642de20ac9134ac31ec5e122a9586ed826ea652b0b57060885b5a792b0e47041d8201a692b1ead0636492566e920b1a9c4ac2c4c1a360b1b0b99822cc14b6175b0fa982e4a762b37d119084ac5610020a3d0f3a835d417992d158b64830d416261f15044a82ad2622b080105e687d0410592e1586d38214a6c2b0939051c82752742b0c35042a82292642b092505d2488561b8a3d649e0ac238c3ea52c1598e889c42682b080105bc879e41842301584b082e02402b080105bc835e41a72093905c0829642fdd33e59fcc82de44db20e5904aa4d79618021ec9071e82dd42eea1717065b8217c17be093f0b9f82d34123a1f87052385fdc15b617db0b8c859ec14f62be09072c38f43f760a7b056d85f6c104e1ffb04de82ae43df13d65845c87be25acb179106824d5963d92082706138289c15b61edb06ed85aec19f6097b151282ea43d120be89132cac941c793c658600838f42fa21fd114d889a942df20e4513d282834181a2eb093d2cb69415b609070fc38321416621f4c96d2c30043d920cdb0b3d831041752095106f88321474e20bc09352c30043d920e3d06fd82fec15b61edb066d859ec104e0a3b062082ea4137a095107068c3c24e4b081106a74ec9611fa09849592c37ec100e0adb041d8209c1c8e09bd060682d32524b17d51f124c49613f237e906424f896544a0ba89712c26ec4c8a0ddb055c8f7a2544b29a905a887cc2444b0c010f6482d441752167b0f3d825ec15b61edb06ed837ec3e0e09db0620832e452f216f891e2cc8447e920bae96e2cd5647f323be892e2c30041c7a30c10fa685d34137a080d0646831024d8b09830541832f2558b1edb0ba34cb161aa61ec29162c26ec4c8a2ef906ed826e47bd138c5871e859ec12f63085056d8376c1bf60a2704fc87be419b2371091a2c38f417861f7d0b424d5163ea223b892a2c59ec610a0adb065c8d542428b0adb06ed85aec12f62c849322c38f42d7609bb056d8376c104e17fb17c2826f2488b0adb06ed859ec13762c849022c25742da53f8590a4820f25f0b0cd904fc4de1618d61f6b1ac24ee1616361f1b045985acc14d60aeb1ac2c39743fb925858ff18284a730b3e510f614a6161a3634050b998fce27d0b0df105b44ba1616d2087b1342c7b6c2ef53a858f6487d4416a217bf072f82ea2590b1e7f06af82efc117e288594d48b422610b0c010b3d825ec15b60ddb06fd8276c4f712b05851e85d0c79f209a29e82c2c4c1a3634050b998217414b60b929882ce8a4107921058fa18f7e27c0b0c35058983314196a083d0be98c81612460b93070d822cc1cb53405868d87c6c2e6616b30bf982bac74520c3c97fcc260c3e860ca293fcc31746b313bf9842e8330c187a294906514f7e6130609a296fcc30d4196a3a2918fc87a8a53f317330b794c7e67e1217f290fcca82410793ef985a882ea25df30c010b5d826ec15b60ddb066d85fec4f713cf985de87d4a59f30b130bc58312c14b60df905c98388c10893f79846685ccc19553779860085be411b20c41066d85b6c15b61edb0b5d87c1c3e6229798f828351262f309f90f7c82ae453612e798600837ec2ff60adb06ed8336c2cf609bb1fdc4b1e63db61ec69a3cc204417bd24798408836fa70f33211048e8c1e63dd62a09061e4fee6188229a904a887cc24f733b2906204eee618821ed904de4cee6102216b691dcca6a43e613db9840885f843fed35b9858a828543ded39b98b6482c4c10ba0c5d1c2c4fae619720c40975cc7b6c1a0d36b9861a834d4146a0d64955cc27f4186532b986708280411c13cb986d082e0259730cc305c94d2e61cc60d1c925cc79cc1c6138b98b64830f410d20948905cc5d1413dd3f398b6482c4c2fe60a5b1cd485ca256731ec906208336c13b60adb06ed87eec12f62939944483322627317f50fa6484e62fea0d4c9f1cc30043d921f87052382b6c2fb60cdb0b3d829ec4b220c409a1cc2ccc19661eb30b9982acc13660d1b04ad82fac5f9127d9840082ccc14b60b8117e487f0447312dd98fa682b244bb30a471cecc5f6c14f529d99314832ca63b30c1d1db4830f42f3a36d99acc820f24db30c35051e82c4c3fca3c690b9985a2c13960d1b05bc835e413461ea3063e87ff415860c05065e82ad41bd61fd3148c4f5663f0e2a1106204d566183a3a9892acc2234188139598fb582bac2e6616b30f758296c3e363918932cc30043f0e0c47056d8376c19b6167b04dd8d884188138598b9482e4c181609b306ad4fe664a12080097ccc5ca46f333b0106f549e6614460e23065e85d0c1725239987188f666113609b306b94d6662d920b130bf98296c46d2172890ccc20041342086105c04da6673220c40934cca14453513a998b6482c4c16660cb30b9982acc3ed6080b04ad8eda4187a083d1f8cccda42e512f198f64822741a9a2319158cc38641a320ba8918cc300419920ac9065088a224a331fd3055a4e46664222fc8948cc2acc12b60b92908cc5e747c3317d305c94b8662e521e7104a4498661626081d19088268c3d463c1986898244c68330a5304e982e4a70330801060e825241c920d710ff882e026fd30d070f6d82fea77d31f6b0b9987bac7e9222e89ef4c5fec3df12de98fb582bac4bd317330b5987bac14b61f1b17e44fba61c920ce9041e4dba6180209f90f7c82b642d720c409174c28f419d60aeb055985acc13161f1b06bc82de413461ea30ffe89da618fa0cbc9db4c30743f3a0c3c99b4c5e7446d308dd05c94f5a61ae63a6896b4c20042d921eeb06f582fac2e660ab304d9879cc10161eb31d34c24c41a62169104c88ed2278d30801051e82ccc3dd60a5b17e485c6c1566098b05bc835e410b20c5905c08cea61a72)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbd3041987b542daa0cd50fee820f462862ac30b4b8c70e147a0bf91861832f414060d3911c18d30a558708010b64826c41b62084905ab4d30e2d9217291541821a4786930c3840085b24147a093d0f3e859f43e720a130f8082c84124217291fa087e7410d20849068e4c50e100216c9051e85e2470860cbd0f9c879f42cfa17010f8082c847e820a131afe4e10e147a093d0501834e42d2e3b8297c1c33247912088906204ee0e17f2238306db8aa0a470708010b6487fb4143a098d0fb182b0417020bf504d882ec4139a2909055285d62550708010b6482e042e520a590fce8338c6c393883840085b24186a0a3d05898a5f4112a0a351a7e8bbf41a36171b0f8d8dd742e660ab30b5982cf4166617f30b6587a6c1316172b043587e6c15d60b7906bc8bf8418fa09590f3e859f417020c39071c82c847e8239fd05e9820cc3daa0a130fee820f46bfb17290fce8347273fb36cd1c4a827542f3a342d1f064bbf62d920b1304d187a8c3fa63775127a8d4345fc23d7c9a7ec20042d920a3d0589879d412ea0c3f11368268c3d461fd31bba893d46a1a3d7d84598396c17260d531cbecb7243fb9297d8400830d4147a0b1316d685a4c3d261f1315ce896f4718216c3068d82c6c2e361f1b0b99822cc156616b30f558262c2f960b79055a83264100a3c690f3a835d43f9925bd8400828f4767a16750f3a825d4162e1f9f051f821bc44da0b130f5185f4c475a16c9061a8202c17960ceb055a87f74172a0d9d062e8bf72767b16c9061a828f41626395d1bae87a8c2fa63bdd05bc85a2c13161733055985fcc3dd60bcb0675832f4156a1fdd047387e3c149e0acf064782e542cd20d9d17eec5ca42ed217191c3a4ef76100216c9061a828f419323be9065e87f743dd609eb06f582fac18ba1733045982acc1366168b06658272c1a16080b0f59835e4156a17291bca82e041c4209210f744dd7610020a3d068d85c6c2e660ab30f758262c197a0c9905bc4e5762d920c35051e87d0c13460d1b058d85c6c3e361733045982acc2d660cab056587aac131617cb046682de4156a1e7d072c87f3418d2095495cec20042d920c35051e82c4c5cda2ded059e8efa44c3a0d1b058d85c6c3e361733045982acc2d660b3304d58f1a415960bab04c585cac10d61f9b0be582de41af20ab504ac879f41cb2167d05c082554164216690fd48fd04187a1fdd1a4a8374c6c3b0a13068e498762d920c35051e82c4c13461ea3063e85f4c16f21fdd0f458262c11660ab3053582f2c156a166904d68397267db0afb048382f6413092ded840085b24186a0a3d05898a3344c1a0c99054c87a641102173305bc829cc11e617f3048587d2c3d16098b045982acc1036097305e585c6c156a09a30f5187b0c13a617d307118281418aa0e65069885ca413a23e6d848487ba25cdb0801051e879d412ea0d3d1e36889b6475a171a9e36c268c60da0b7905c5826cc11562a4c9836c30d4675a0ab5060287b0c103608b305958a932675b0bcb11d6c2acc2e562a4c96d6c2004147a0b1311a68bf3411260c93121682acc19661f7304c585cac1b5617ab0435837ac1b361f9b05bc835e41132372d0f3a825d45499372d8400830d4147a0b13065e85d0c12b21e7d072c859f413460b810f8d838e4164216b31fa085f2c156a1753072a8d01416e234951a16c96141a39242d861a82c4c1796171b055a82d4c13452fcd851e82c4c419a3dcd0bc78333c167a3b4c9ee6c28f477d22fe114668db342e66168b068d82de418fa09a29b66c28f416261eeb052d82e4c5a2a3ad505e5831f41566098b05bc4a336147a2fd1130648336147a0b130bcf830fc1a7a3b4d85c989834669b1733052d48d3610020a3d0589891347b1a1e7504ba85e7c187e224d05c98296c2e660d2b1526cfd043fc20dde9126c330c10ba09a3124a8ac52489b0801051e82c4c1932178f066782de42d16098b0b9982acc14b6171b16864f636147a0b131df48bf847e1a0cbd0fa18268c75aa0d1b058d85c6c2e6608b30559832ac14b61eab04c58233417260b79042e879f417993f0d858987bac1bd6173305598272c1a36095b168a8b436597209a29a86c386c3d160b1b12ba4a4361002177305a58c5d27c1b16c91bba8d8362dd2083c9306c30d42d1609cb0ff58346c16f20ab504d1830143d85380d860087b2415920cc90f7882bc43e1227f586448ee0277eb0c010f648209c144e0927056d8376c10761fbb04bd87f6c15920cc90f848322445ea0ba89d7ac5fd45e312af5860089a243d9122f584788310279eb17f31f7887fca69eb0e2105c0493d612d6176b0b9985acc2d160d1b048d895d26eeb1f6b067582bac2e660ab30b598286c13161f1b12bac35e43d461f8504914c5d6194a0aa5046085dc25ceb08010b648be5412620ae90b6887f7417021f6b0b9982cca48eb0ae90fee4e1d615c20c010f648278418820cdb04ed82b6c1bb60b7b04bd82ea415e220b496dac7e84602935b5991a82e324b6b0801056085d62536b173318dac25ac19b921b58459835ac19b92eb58400835041ab126b5865282a9411820d58995ac7b2415921fbb043d82b6c3db6167b0bbd82ea4416b0b5105b44fcd610020d7906a0879e24e6b080105c085d64486933358732825941c720e08969ac372c2f962535845985acc10361f1b0f618268a7c6b1669055a4b8d6123a3f850709498d61a561f6b0b468c8d63d9a0c3c911ac248417013c35868482122586b16a106204d0d61c120964921acb924100138358b9985fca506b0af505c04c0d619120c40901ac9b1414793fd584f082b84188137d59f24827ca4fab167104524ef5618020de10b708310247ab0c350f72820042d920c35051e82a643d32178f066785ca411aa080905324eb565a2a3f491a044cb561bb60886916ac30041c7a0dc504fc87be415720cb91ddc4c356141a0c40906ac59ec17513f5586438361c1c4a1f6493aac300417c21ee106204cd5618021fbb053d8839415b617db06068336c3ff60a4705a6827e4111a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc230ff5889ee669a0b929e3dc30d4147a1fe9040c8caec687633bb04d187a8c3d861ffd040d835e411661e8a99ddc2004147a0d1b0b8d85ccc15660b330bf98262c2e5632a1175dcd0541af20a03069c8f62c7e8132bb851e824f41b7a2b3b068d85c6c2e660ab3059985fcc1316172b195089cee682a3fdb06bc4acee2d920a3d071e82c4c2e2609a30f5182d0c18fa23a905bc8350c2ff2168b06c285ccc2fe60a1b0b9487a4c12452c3b8baa82ea268770a3d065e8dd743dd609a30b998d8ca7fb70801051e825643cfa3ec905c04af6e3d921fd10fea82ea42eaa0a749aedc5b241c7a0b1316ad82a742d3a16cf061f87dfc11260bdd1df48edcc69361ea1065f836f43f8a171905568b4242fea16bb04dd82b6c1bb608270623826f43e9a090306a64b56e10020c35051e8ee2c523608b7072785e7c16020c81069e8377c653617e90ff482064143234010b9987f143ea21fe105568b4241b66168b068d85aec3d7609bb05b08268c15b61edb06ed82de416860cdb0b3d8341c18f60c470bcc8ebd4136a0984994dcdc6c7136349b1ff982cfa693708eb129a82baa71370c3d1a02823ac13463f1b84598206c3d85371b858987c4c4c360c3d1a02833ac13460ab3052987e6c1a260b3e948dc2c4c45d61f1306498b7ac4036261b8b64830d416260d530ba98268c3e3629850b5985f2c15d6360d055a4806e16260c3d1a02833ac13460ab3052987e6c1a26177e9ef5cb7242d912deb861a82c4c3fd23a2914c285fcc3fe609a30b99822cc1aa61f6b06b58cbae19ba0bdc9175c30d4162632cb1eb5820645bf23a290bf98302c2e6609b3063587dac1ab60e5d05c985f4c17b93d6b8b64830d4147a0b131cd585ccc2d1609cb063587dac3fd60d1b061e820f413461ea3072e87b0c2fa61669049e831f417260ab50f3c8396c3f0a08b3070d8248a57571fc50b8c87d44155a2d0905968ab143d7539ab8b64830d416260a73047985fcc1216088b072587d2c3dd60a5b05c98f4ac5416083d047582bac2dd608b30b59826cc14d61f1b0fe5839743d461669128c4f4ae100216c9061a828f416260c3d1a02823ac19d616eb1df48e4cc13461ea3045982acc136617d304e987f4c1c460c2305a582b2c2f66098b0fe5832f4156a0c7d0fde890d43cf20b6104e887ce412822ecb04e487e54184a33349765c5b242e5209550f74821942d4932cb8b64830d416261f15044a834dc109e1f5f0be48317c2fea354b055a8372c3f9608b304d9829ac2dd60e5d061e4d52e1c7a17e90fe287d443fc20aad168485aec3d7609bb056d87b6c1bb60cdb0b3d8341c18f60c47178c87d341a9a09b50481884246f170bc30fbe82612771721f31db98a22c12be25729ec5c2b0417012d8b96da820026b170a3d04c5828ac2e5634731a0a4862e147a0c6b0535879ac2e6608b30b5982ccc3d160b1b060d8d05413460c7d0f614a22e2d920b13061e820f47a1617c906498b4541cba0dcb0459829aa7a1716c9061a82c4c60161733052d8a82c3e260d530ba98fce4134616e911784a82e2d920c35058982e4c6b3217d30419859a445e21ea29805c28f453660b129ff9c2c4c67e61733068d8cdcc1aa609a299f9c296c47e716c90589830f4107a38b305c98f2cc7e7131f39aa4890b243e70801051e82c4c3cea09750bcf834f42d1a0d2b059585cac2e6608b3055985fcc10360ceb0b8d8e8a4134632c5061e4edce77d2096113994cdce147a1feb068d82e6c730a09a292b9c28f474522df90bf98202c2e660ab30b45820ac1a560d1b0659837ac682a09a31a39c31f4197a1ffd0bfe8fcd417ea168c9fd9c2c4c18be0dbf19508b7e42fe60c0b0b99826cc1a360b9b06ad8f064134529b38b4587fac1a3609a30f518354c3d8617d3063e82e4c53b234149e59c5ba41ca6242d1aa48344a71670b130be98374c3d4628c904894bcce3f06178306df49cce10021f6b1df485ccc4a6523339619859ea7a67380d12ec835326a670dd91524494ce3f423c489c99c7dac44663be89899c33bc138a0a6e9f19c39742e660c6a9b19c7fac3d85263384f08a4c274670ceb061e4a8ce2e66168b06bc488ce2e660b3310cc4b0ce15b609069a19c28f418fa174305bc8db34406717330b454ff4e100216c9051e8326416f2168b04c585ccc1566096b06758e5f24ba70801051e82c4c1aa62ad3064c82f3c16f20b9319a685a2a55a70b131c69835e42d161733052d835fc172538d3851e87ff43f0a375305bc8b54c2d153753851e831f41afe2b53851e8f8a41625235387248df5410792d538b998286c124525538400828f416260d1b058d85c6c3e361733045982acc2d660b33047985fcc1116178b072585b2c3dd61e9b052d85dcc1c16170b05a5830ac3d560a9b04f98262c2e56086b0fcd82bac16f20d7917f0832647f862ea312898ab0c66c6349305d185e8c142617fe9a49c20042d920a3d058982e4c7e720a5d0bce85ba411d2083d12f18212411823d138fb882e041cb233a89289c5b24147a0b130bc48858c1afe35e30f588259c11ae1f37043b859dc3f920b931b0a8dd7418b20c7d0b3e8275c712a0d9d042e87adc2e321f510fe28d18c156e0a1d06bb4d78e66c625e38400830d4147a0b1305c98f1a47e720a5d072985e741aa60ad5046a82894521a3f63049e879f43e720b2104c68e7f27ec70a3d065e896d414060c0304c68d87266c708010b6487f742dd2172912ca82e04118217410f344858e2d92083d061e85ba46c2a0d7f051e8fce46eba167d0689835da68c70e3d0b9182ab42fea1fe1044e85ac42d761ebb04dd82b6c3db60ddb066d8209c2e8e0c47059382cb44b8a0d4d05e18240c14852ea3840085b24147a0b1305408384416220c57070085c041792082905c98d854197a0c59063e879f41cb2167d0f7387f34712a17e70fe28325c2f3a1f510fb88c08c1ace171904f88345454460d1304ab4a88e2fda2c230f8b8287412ad2c23855687f84159216b1154a831ea604708490632834227f870c35058982a4c3e26) (ReplayFast.packedGroup 6 0xa3d05898268c3d462105066188c7c184617fd05c98cd344c69231f851e82c4c197a2b530f7585f4c43f1291f840085b241a36089b0b99826cc166617f306b98d3ba643f0c7918774887e2fa61fdc9e0fc7d0c198623c89a0fc90d41701241f94ca8268a703f16c9061a828f416263cef0fa18330c197a0b93061187a8c1636171b0f8d822cc156616b30f55821ac15d617cd062e8a82c2e52083d0f6a830cc13c60d1c9e77c268c492a1fcc9a77c34c412622f9506c88ed2261df0acd0b8e8b5bc2f06177e9bb7c5ca42ea616e9055a4adbe147a0ddf19508f5be6f320cbc96b7cd76c2cfe3fb70bfa8eddc555e08b707278e43a5cdf17550578886ba4cdf0b1305c987b0c14b617330ff54f1be186a0b1304d18346c3e3617330b598296c2f9623af0f8983354156a29f70fca8d662475f0c35058982e4c10aa0d63055a8e25411aa3f3890d7c357416d13eaf861a821541ac60a1315e887a92555f0c01071e8f8bc2fd23a290bf985ccc2d161f6b068d8268c16862a4f0f508f4bc721e099905cc87f145c9d3d2f860087b242f621fb106388f73c3f8a1f5116114f8be18021ec9106785ec43f620c710ff08f73c1192087b053d87b6c2fb60cc7052385c9c19da0aad1be7c38f42e460d4d0fa68240c16fa0a429ee7c38f42f6a1fb504da834542e92087b053d87b6c2fb60d07066387a9c148e1f6d0676825742dc60b7d057e82f0c3e9a0a2d04c24833e689e17330b4587dac1a3609a305a18a93c3d42254f1c874b53e466609849aa7ca1447f29254f8600838f413320b990fe285c645c9f1f511b27cb4242d0a2eb90f5d4a93e147a2fc705bc8971c18fa343a9a27c30041c7a17f3052d8e43c13320d9905cc8373c2d921ec9061a82c4c3f8a17190fa887f845a1223f70b5d87aec137632710f6982b6c3db60ddb0bb4820d4172617070683831ec2e520e550b4283214168609b504d1833243e36170904f485acc171e0d450be585a3c3eaa0ab49c87c7f84621d290f92168abda621f0e3d0b9187f142e321f5105568b4242d761ebb04dd82b6c3db60ddb066d859ec1a0e0c7b062382c9c5e320d4d0fa6826d41206378b052148fde2e261fc516848a3dc2d7617c313bb4a7de2d920c350f8d8ee142d6617cb057589cdc15692af78b64830d41796166b067582ad43fba1669072e4a3de2e261fc516848aeac2d76095d13bbc2b6c5c293b778b64828f416261f15064a834dc109e179f0faf85f241926354b168a8272c1b962d350b99822cc3dd63ad50fde87f142e321f51148687fbc13e20d1516114fede6ace3c570fef88cdc13461ea3045f8287412c2273316c582ccc3e660cb30b99822cc156609cb06b58202c12b61edf195bc2c4c74523e9705898e2dc172524b7840585ca2716f16c9061a82c4c3fa617d3055a8de144e6f16690fee4ecde2e661eeb052d88f22466f080106008346c1636171b0b99822cc15660b33072587bac14b60b4b0bf58262c10d61f9b16c58317c1a9e16b70fe285c643ea23a571b6b85e641a820b810be08fb5c18821ef1048682f0418760a3b056d87b6c2cf61ebb16424fb5e19b6214504ed4db5e10020a3d0f3c890d41702094105a089d5c64ae0cbd049c82894193e3a15070a8bd5e183e09f1056449d5e147a0b1305c98955c7cae0cbd1c06824e442ad2557868e8284c701a0de310abc3854193d3e57868e85d8c701a0d15060f4e95e3f762445063d4c95e2e8634b904be4f15e10020a3d058989a5c3cea09750bcf834f41bbe3f41069582cac2e561733045982acc2fe6096b040d833ac2e363a2904d187b0c7d2f1f1306a98f81c48592697851e82c4c77d22c1704d187a8c462e093d17e387ff42e660d790bf9825ac3d1608b3040d87b0c19263a291dd348c5e186a0a3d12e38d0ec18fa0b790b4587a2c2e6608b30bf9829ac494e1fe9040c8e8a465420a1d0f6f4b05e186a0d1b0b8d87c6c2e660ab30b5982ccc2fe6098b0b9585f2c16f20d7914f387fa4103232a119dd8ea9c6eb929e7968a8fb9c5b4e08be9f73c2004147a16fd0501834e412720a3905c08296415823f4118998353c193e0c1f0b8c87d441c2a09f1056487eec10f60adb0f6d8209c1a0e2e069ab3c2004147a1ea11b338949c109e0e4f11338353a6ccf0801051e834dc116e16b71133cefa45b4e093d19e38bf1c2e660b3304b58ee9c2e360ab304c585cac5d753ba7851e82c4c13461ea316138f9ea5b4f0a3d12e38d0ec43163aa704d18929c18fa3a2905bc880cc2fe53aa7868d85c6c2e660ab305998262c2e56273a9253c5b24186a0a3d05898268c3d460c7d1a1982de42fa61fd304c587f7415660e5d05e58f8d24a4f0801051e8f09c3cea09750bcf85cf41bbe3f41069585ccc2fe63a291c414f09e77d221c69613c354c18461ffd0fee835e413160ab31ef5890b25f8f0a3d0b458346c778f0d790ffe87a8a678f0a3d1d148b7e42fe61ffd15194971e186a0b130f898324c568d21c78600830d416261fc50fa882b8413c20c41066d8276c3fb60adb06ed820ec15f6090705038249c5bf61f1306498e21c568f278704d18346c1636171b0b99822cc15660b330bf98222c1c9616cb04d587bac3d360a5b0bb98382c2e160bab04c585cac10d61f9b1d1482de41af2372d051a8d78a4f0f0c35051e82c4c2e860b5306a9832f43dd609eb06f582fac2e6608b30559826cc1416168b04e587b2c10161eb305bc835e47452248799b182ad2710f0c35051e82c4c2dfa2e0704d187a8c16a60d530ffe835e42d16098b0b9982acc2fe6096b05e58e8a4156a3e079ef587f725c0f0801051e838f41a36171b0b9982acc1666098b0b9582de41af217990501834e417020a5905608fd04183e16bf06aa826f41786098496fdc2004147a3c7b11bd8346c1636171b0b99822cc15660b33054d8262c2e561f9b05bc835e456f6343b05018300c1a720b81052c82b0419c63f410509836fa56f70a3d049e8e20a46f70a3d05898268c3d463e7b049e8d0cc3d261fd315ce4f9ee16262d351a1d87b0c5a2a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd1b064d82d6c560a08e2b708c7d4c712a0b5b0b5185ccc8c23096b37305e846155a17f50fa887d347c4226990fc3588464db20ac311e28360c3dd61733064d82d6c78296411861a82c4c123a0c1514c2830f4a2c20a5d171458046186a0a3d0589822f4174617a30bff826bc123a0c15070982e6c3f360c5b0b9982acc13660b33067582fcc7f3238b8a6f0c30041c7a08251d24917863df21eb90b5c8eee2d3c30bc506a25278616260b93052d8256c2e660ab3068d837ac7e922fc704d18d0cc56a546e196e28eda2f5c33f992d70c2ccc3e660cb30f5985ccc11660ab304d98272c3ed60d1b06b58202c12b60beb1fa49d582b1c309c310225a3862e560b8ca470c7b242cf608fb05f482ea281c31ec90b3d8361c17520bd506725dd86147a16a30f7e8268a8ec329b5068d5ed861bf60bfb056d87b6c190e1e8704929b50286c3080105c085d6412421678a6b0c23342f99756184d187a8c656e6e61062e87f72b2c30b13061e820f414ba3e18a8b0c247464224c811b1f5f9862cd225191f9c5b986162617d3066e5d9862d920c3505899cc8412917a618ff0969867b7208f6b530c20042d920c350589828d42ea60b93072e823748f421f69343082122c8c356c132d087e0c117d58618656824c2d0c360610b92825c469ea1678b030c20043ee209550500823042d862d6504e885e142d4547a18400830d416260ab50f7485d4c3fe2080905c982e042fc637950619859e472521f38b2d0de684b38145a186a98d662f34349a10f5f82e0c2ffd49a1b0d087c5c17060956b0d0d7a848343094f3f50c2e0c185d5ea18b64830d416267e21062f8377c197e0ab721909f4843e5a0dbf1908830543dd609eb06f582fac2e6608b30559826cc2de609cb063587dac1ad6080b0f59825241c923f5f3d908272419d208e92b90c5f74156a1753072e5ec862d920c3505898ca84e64308690fd493b042fb94321848e836fafa4316c9061a836fc64220c150f75837acb7021733055985bcc3ed6080b1c5c8392419d232a0bf10c22b41706098305418387483820d770f6f82cfcb44320350f75827ac1bd65b810b99822cc15660b730b79820ac1a561f6b0679824ac1016095b061e99704100216c9061a9af0413920c5d04348e2e418921ee50684828041a420bf50f465af06100216c9061a85ca419d20e49062482f943ee20a01066085c343d1965c18b6482c4c76d23f18ace0dc704115e0b8305d75c7067b720b830bf085c3a83830c3f065f8bf8466922034a760c2ad410660cdcab60c30d43fd20819060c92d04fe8262c1068785f84135d62c18b64953041a5e16af057385b5c5f325b40aa60de304b18217e105ab5e3062fc20d66ac60dbd041bd60ab3040585f8413ee0a0f1d145fd063e1e17e10bbb5bd0610025b411edc880d416020c8116f082fdab68308af0b97880d296830d830b4187e0c3d7e1f1704a782adc56dd6d4186aa87d641b49754187248e2e419d21728a2a0c30d42d8a26d9181f5a50617e60d1304d98316aa2833fd5060058506162a0baea0a0c30043d921711044885b9c3fce09e70be287d641aaa3124ad20c332415921f0906448abd2a4830c010f6483324159216f106788da6298833db90ff0822baa8830b1304e9827441cca3e6cac20c30043d920e3d05ba85dd42e2e0cb705ef85f7c3e5e0b4d041282ab47c421f870ba88aa22b7031eeb06f585ccc15661f6b04058c41287030a3d0f7e8aae2bb030801051e832642d320d0116e8596063de20af11f1c5e606100216c9051e826041b0209b106d8832f4149229f90f755ba064d0a0b68a740c7eec14f60adb0bed8336c3ff636e8ad40c398c19796a8191628b422950316bb04dd82b6c1bb60cdb041385fec45a96c8184ad8957a99030a3d05898268c3d460d530ba18294c187a0cbd067582ff4156623fea040d54048e020d1b0f8d8d0142e6616b3062e8a97a8e030b1304d187a8c3e86231f061182e4c14b6095b0b9982acc19360b9b06f58cc42aa030b130f898330c7a0a09a2ac80c5b24147a0b130b8d87c6c680a2985055985acc1ca61f9b05758304c107a1fe305748288c18060a44a500c5b2416260c6b0fb58346c187a083d04d187a8c1aa617d3072e82e4c139221b5072d5a0062e3a1ff6a400c28f416261eeb052d8957c5f920b9306758d26c13a60ab30fde88ffe3f360c129effc36fc3e3a170e9affc30d4182a39ff858e836fa53ff0d1b0f8d85ccc2d660aeb18ec4dbfe187a34050fb5823ac19d609a30f5185ccc11660ab304d587bac14b60c2b05d585cac3d5a0801051e82c4c42223c7f065e8308c17260cc3052985eb410da0cc104fa4f9fe2e660d2b068d83634171a1ea30bfe85bd4463d3c7f851e821f43f7a17ac923fc20042d920b1310df87c4c1aa60a5d04d182c6c2e362985045982acc19d2177304f985cac18920b8d066087dc2437f08010b64882fc1a36171b0b9982acc11e6359904f985cac1392086906c6831241a420d08905fc5b2416261ea31c4f85f4c17260a5b072d85ccc11660c6b06b58397413920cdc949fc2e3410fa09a2909fc7d442e322c22971fc296c5415363f851e8cfcc2e660d1b05cd8268c3d460d13048987ef417fa231e941fc5ff41b19303f9df4820f467e6249f1c5985ccc5f8e3d8c95efc30d416260a5b167c85b54172535df8fac826924bbf17330bf985ca253bf0a3d05898a47c10ba09a30f5187d0c1b9a0d311d9b879ca45bf16c906c88b9d42e5134df8b6482c4c14d20dcd1e4f4c37e16261f13130d4fd7e2d923819170c4dd7e3ed60ceb057585ccc156616b30f7585cac3e36291092afc2c4c187a2119041e4c57e1a361f1b1a0285ccc2d66179d0fce8a97e15d636d8992fc2334703d225f840085b245ad22b9f17e48296c12b60d5b0b9982acc13661e7306598302c74d12b9f840085b241a36089b0b99826cc166617f31eb44a67e147a0b1304d187a8c184617fd05c9836341aa6172b1f24830f2793f0d53072e4b27e15662af69a4fc31847971249f9ff9830f2713f) (ReplayFast.packedGroup 6 0xb810bf985e2c19563c69058d85d04158208c104598382c3d56081b2d148354c2cd231c2ad14c30d43cd20e5526b087b0aa4530bcb05b585c6c12b61ea304d19dd24c852173327e4590a6147a0b130b458bf1c16f20c7d2fe487c4c3fa617d31dee8f9eabf930b1313c382e4a9f9357c9373087f72af9316c9061a9f98416257bc98400828f43e320c99054c85a643d3208e7066b87e3c149e0ccf05678340411020b3d04bc85a2c3d16098b0b99822cc15660a73047985fcc12161f4b052d831cc10960a6b040d825cc17960ceb0b8d87a8c13464cc906175f3262d9235990b74890b2999316c9061a82c4c102a091d040e828742eee094f35a482724b69277490f6187c4c14ba3fd312165dd26186a0b130561831544a320b92ada4c317497e16b498b6482c4c2e5245492aa482d3c1986244d1acc87f4c1c465440aaa4c2b342fea4948a2a4c5b241a6258611a6f891d292930c3506188e43c18a20c8f070282b0c146a3599157b5d92610020a3d2924832641532178f0667825e499126788a924c30d416265f892a249712619261e930f6f82054cb115449861a95e24889308150bbf5e12611a22e6eac24c7dac1a365d88a424c5fcc1016173305598346c1bd67d88afc4c30d45fc21eff040a8efa2af1347093b4459e261626168b04c585ccc15660ceb0b8d830f4107a45a104d15f6269b125d89861e96a2410794d898fb58cd348d1155899fca95022cb130a3d168a8272c179617cb0b9982acc2d661eeb1b668262c3e363bc7065e53a2683622110bb44cefa4187a7289041e51a26147a48892e4456a26162609a306a9882fae5130b13186f92784c6123598be44c7e746dfd5c8994cf832f2d913227b0fb5532262d16098b0b9982acc14b60ceb0b8d965843d454889851e833ac15d60ab30b5985cac3e36293eb784c28f4463e0cbd0f518fc243dd5470985898efa4187a083d052e8b8fc93c263098b9985f4c62217d09861a828d44aa61ea312e98268aaa13080104f98262c12920e4905bc835e411822234a884c5b242de61f6b1f745f82618626a08af04c7b242f520c5d05d487f743e1217d50fe887d7417d16a098bd4935c294133bf513885c826186a17e513e85882618023209071e5f02618420b80ae04c2004d8130a210b865302610020b4105fa550265f060c00b204cd27c100144098fb5833ac2e660ab3059985fcc13e63f5eb004c5c341b1940098b6485ba411d22352b7f8cabc410014ff1840083924171a0d21141a51fc661920ab4bdf8c35fcd7e15bf185569d7c2d7e31f4f3b7852fc62d16098b0b9982acc12d60ceb0b8d87f749be36e610f515d7c618020825040889c44104e0a27049382b6c1bb6083b0b5d825ec3fb629a93778c5ac46c424370bb78d75c42efd56f18b5d8faa415b60947066656bc67ef2241eb578c32ac11994af1860087f142d620ab104a89f3c617a20c40ae78c7b241c7a17130b4a83654189e085f046f85b7c3f5e0e5f04de87f143ea20827056d8241c190a1e850bcc82d0c6b9167718556835343f0e0c47056d8376c2cf609bb144258dc664420c40a1b8c354418817d718bfa831fabae30c35060a9dec29ae36471057282004147a177f048e985c419320a9905e79b144ece16171851e82c4cef620ba30bd182a4ce0e176718400830d4147a0c990f4c8340411021f0f048a87a3c2ce21f95045282d2c11660bb30f79823aca2a16471861a986c43dca0d7f2fd85a1c619b208d91e045c1c6123a0e13171a8a6d417357fb18bc1879e2bf631f4f3bd885dfa9f63247905d75dec61626091d21d887dacd7a217331f9c8a6143dd60a5b1c3c9fe4287630b13048e9cac4c8216db1bfa882ab43f0e0c47056d8376c2cf609bb14d485ac41aa22658a8d8dfd44177d61b1b7589fac2836328f137305fac61abe1e7f29585bac6186a17ed1cff83054163a0b130f5f8253c8ba27b513958c7c4c806152b185899a74415261f133f1885dfad963255314fb532c6100216c9061a82c4c106617d3299885ccc2de60b0b0b458272c1a360ab50f5187ea43f2a0c551fa48360c109209eb21b0822cc14020cf3068454cc6100216c9061a823cc3dd63f490f5185c6c3e360ab30b59827cc131617cb06bc82ad43f520849049083422fc630801061a828f4123a0c15201887c6419320a9904738335c149e09cf0be78340411020d8f04a79e0c42f061e791c598262c7c92083cbc18c7c3cc2a20811061e97d4418ba7f5105a7500c62d920c3505899af44107a0c3d1b1f820cc2cd23211106482ad2d7a30b130fb5833ac15d61733055985acc3dd61f9b0f8d8c844122609d30f51517462f0646e13d7091502d3a341d133688368c2f9e6ed10fff50746139e0dff05ff9bb46123a7b5114c2831e4b0a166d1861a828f416264651063c90344174617a3052b879dc3f9e0d3f0f5f85ffc1b3e0811048e83054bea20e133fa887e6c10fe0ab3062e8e8ca81a37b510bbf5fd46155a3138afa8c7e1c1c8e0adb041d8336c104e080726f05ed46186a0b13048e83054530a7551320887dac2e661eeb052d8c844ff21755184008340411026151061e8fce42e660db30b79945462ec238b8b0a8c7dac19d617330559823cc2f6609f3068485d841c9146518400828f4c02252912fc882474530a5851064c82a643e1e6c518bc1879e42d16098b0b9982acc19d633f2ac28c2c4cc8221f6b0b9987bac14b623c53fc8d320417255f918f64838f42e260c2f051785cfc16ee0d5706df82e7c175e46e12d708fe6477d249e12e488314c14ba3bd50b7087f742db609db0fae87b6c1bb60cfb04fd82e1c3d8e097b0bd382ea45352085305ea8262417d20813067282fb43fa21f030bdc54a46186a0c150ff282ebaf92320330f3c57246186a0b133208836fc175e1fe52d708fe6493c20a5d072a87f74ea22167118da85ccc10e60a0b06a5879a496220a5305618330c3d4a0a59052852c46186a09cb068d82ad4134623c504f5822cc1ad63deaba88d88443ede1fc53d08829fc19866e11066e825ac2e66)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f1306a98394c186a0a3d19ca8279410061fe2af42c2c4c9902480105c987d0c18466f08a342c7dac15d617330b5987c6c3d46480104d158a16147a375f041e8f9fc6b316c8585898d8fc72b2337335e8889ea890b75410b645e21618f258858b64830d4162676490bf697c141652178f2e2457c16f7925f892a34879fc186a08cf222496412f60b0d89062056c163f76087b056d87b6c190e1e87190a50c1616861e84be82cee145a523784b682c28f44f320b12ba82c5fd4621d5505871e85c4c1c860d43132456416100216c9051e82c4c77d262e9253485ca42ed21e6f2cfc93fe4e3f240050f899d5e43fba16e9121682acc19661f7304c585cac1b5617ab0435837ac1b361f9b05bc835e46e5a0a03069c82e0415823f41045f5001693c208dd0fee826b4b9f14ff9861a828f416265bf91ec687c4cd1715bf98400828f4127a2fc70b9982ccc195608cd287c830d413ba757924f087b54f6f279f9861187a8ab3f3083f24bc5a7e63f8a1fe133b85c7e6100216c9051e83074b9f21fdd046e833a42dd249e139b4955a4485a0b7906bc82124156608c1065987dcc1bd63d12ae7cc30d4147a09dd3abc92784770a1ed50f518268ce6d23e7b063e82de2a1f31fdd1acc9f32419860ab3120f8262c16f20d790ba0834e417017b79851e8346c2e36375d0b9982acc18461f5b04c5830cc18060d78a6bcc2b6c67d97579861a82c4c3e260d530ba99f42445e209a2a4bcc7f14d9320acd06af971e282f30dd905e05f9e62e660ab33e645b9e63d92427905d4828342cf60adb202c5e9e61c7a171304a18350c41717279867687db419a6175ca13cc300477021ec8ae3cc2edce8f20b7f3c3c5d1e62efe091d0607591e61aae091d05b35e1e62f1217190ff087a5c3d920c35051e838f4d1b2177f04bf9a3a415de7f390726992e42dfa093d17e3884242e660d7d0fbe82ccc8d720ba90b3d82b6c3f76380d068a838541c3e20150b4f8262c1b1608d5049c82f8c7f620ab30b5982f2c10b60ab505928284a8d730c0105a885d54ebd209850f988241c160e17d1056d8376c19b6167b071d8b044188164b9861a828f44b8e3d8d345cc7b5411ba395d065e8ef7463921eeabf9cc30043d920e3d341c82b6c19b60d3b0b3d8209c17520b510baa82bc4ba720c0d050685e34a9b15d398600838f48c720b4d04238311c3db60ddb051d85dec13760b691512836742fa21fdd06208237417823d8d06ec85bf4137946398600838f4111a1f0d0620826f41bb20bc1134a838ec1276380d06ed85f6c1a2a1f7b058382b1c134e55d8b41cc30043d920e3d061d87eec16f609070fc38231c114e16a71c06826d41a2a41d905a6822343e1a55d905d4825ec1bb609db051383104137a09511a99557661c7a0b51057885d2416d216ed05ae833b42dc60afd1d92507663d9217130b9183034141a178d396c82ea416a20af12d6cccfb416d20ad30fe15cb6618020e3d0f3d825ec3db60ddb059d8276c144e54d98620826f4191217d106dc85a82d1b30c010f6497964bab20c0d050694d648eb20adb0fc399a642e9a0af123cc51d663d920cdb0b3d82ea416a20af1380c54d661c7a1723352c85af414855d598f64838f42e264059056d859ec17520b510b588f8843d766a590f6d8390c1a860d071324579663d920d27059382b6c1bb6167b04dd82ea416a216b0b52cc7b24f7324059056d859ec17520b51057885ac43d7609bb0f6d8376c198e0c7b062382c9c2e920d4d1be785bb419d94059860087b242d761f870b588353416a2095123ccc223477017b998f64838f4181a0a0d0fc6884242dfa0e0312e3927843da66199056d87eeccd32380d0578879b41a920ba906f68b1e43cf56199860087b7419b616c70be383104191216dd05f659a6618021ec90b5d87eec2d62174905a889fd2a5330c01066d85b1c18820c8906f65b2663d9250990f54826a412ee09b7384c82ddc123a2d6f0bab5c266103a0b76a84cc2dfcbe316099848e82c3cfae2390eaf8cc25fc18021ec9071e9f8642e221f110448836a4152e0aad06ab8247416ce17190ff085fd447ee0cb11f1087b4c2d761ebb24f082b6c3db625c704138341c2dfa234504de5f8663d9217133c0c836541cbe1f51055685fd494320df7048e8277a943317190ff08b4247c421ebb04dd87b6c1bb60d07062388d141a9a1f0d2e785e066afd2178904d68c87c177d7019860085ac47c4209bb05068376c18820c7b064485d22afd371e9071e9eba43ea27a110bfa99dc4120621090fbe82f0cebd22d0905da8b53c535175e98f6485aec3d760adb0f6d859ec1a0e243105d45c7a63d923bd5066d8276c15b60ddb05a3825ec1a8e0ba91d429aba4f5d30a7f048e8203ad5d317f5055683574199a092cb174c2c4c90d23c6905bc85ccc18b20d1b17e387a8c134638c10561975a2d1d30c35056a95da493c2395d071187a8c1a36375d0b99828e457bd5769858987c4c485a3d8d0559828e413160d78b9b4c5a2c1316173305599f324521d5d6995a987f4c51994d69848682f02ead3173315ef555a6186a16f30f79827cc1be61733045982acc2d660b330f7585c2c15960bcb0b8d890b41b160ab50f5182de46f2a33e51cb0529a62fe60c0b0b99826cc1a360d5b0f51990a413454c698fe282d44190954698b64830d4139244492dd4561a63f5650690435521a62d16098b2834c5ccc15661eeb052d85c6c5f916fa9851e87b0c197a37d10ff559ea62ede7d7118875eea62fea390eadd4cefa4135a0c350589948a415660cb30579827cc3e160a8b04c585d2c1456172b0435837ac2d361f9b05bc835e4965209a3068d82c6c3e361733045985acc2fe616cb052d8f1a41c1617cb339487f74b9521f13072a8921ab9530c35051e82c4c17260dd3041982ad43f2a70a90509859f419c570a9a0548ea9cf7e20d1ca054c28f4197a25b50501824e4131a4cb1068e59ca62d9209dd0b348297418ba6cb0a594c20042d920a3d0589831f4197a0c0317e387ff414720d39049c85ccc3d46) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4bb58bf69eb12e76b0c35048e830546c7d43b59fcc96212fb6b55b5072e820f414d608b30475556d67c663598b2dac7f043da145b58b64828f4162609c92d5a85ccc3ed60d1b041e8aca415d208dd05c98ad4c1cb60dfd04598292c14895ab5851e82c4c3dd60a5b0fad8d664197a0b93041e90e045bd14cb5aa5a82c4ae96b17331f38552d62fe60c0b0b99826cc1a360d5b379a522d616261f6b057585ccc2d660a5b0f8d9bcd6ac6a0b92a79ac300419b60d3b161a59cd618ce16d304295ecd6ba6a4ee4ad9ace1e464221eeb2dc085ccc13965934a19ac5b2411ba55d4ae9ac80d477126ff0a69ac5b2464220c830f4193694f24a5b80ac9ac5b24186a0b13052e8ddbaa26b0c35057282854122a0d8f0f4788f543f2a27d4ab1ac30d4198a0e230f515e8d6186a0b130f898274c3d460ca3056287b0a846b16c9051e82c4c16661f33065985ccc11660ab3069587dac3fd60d1b04958202c12b60c3d041e8328c1aa60b93046e85ca418ba1ec3049e821f4b812168ca5eac2004147a1e7504ba85a3287ab0c3532ea830542efd6dd5842e89fe29bab16c904e49f822abab7e090b9459756d8ca7d952baa87f7c3e9e41d4a4eac30042e9a1f4d04468c35283ab177f051e93b5416256ed58b6185a8a9dab6cd50fb585ccc3dd60a5b19089a55419460d130fde8294cc5ab0cbd04f182e4af9ab49553eaa96e02d9ab16c9061e820f489aa09c920aa51356162640d5224285bcc2e661eeb1f9c8374cd2a940d585898202c79ea0ab306e9837acd2a9575585cd8e0d4bec94755858987dac19d6173305598296c3f360b9306e98244afaab0c350b629255477d21eeb06f585ccc156616f3040591212d2ab3211048952556186a0c790b628fd24b10941558b64830d4162640092884833a42e660e490f758d66413e60ab305e5833ac187a085d0ba98354c156a0ca3046282b142d8a088319088e7fc176e09ff0f4b8357c18020e3d3dca94e5416ea17750f978d1e417be17df33b8831baf72b088f139282a3c1a9e7a110ba754e569f620a7f36d8836fafb2b0801284a85fcc3fe6080b0b99822cc156616f30415834ac3ed6510906798232c12560cb304a483924802a0c3d041e9ca549dca0b8d06c6833041a420b80b94ac2004147a0b13054c87a641a020881059e87cf42e1a1e8d05d682fd47372083306e9839941a1150958400828f416265f65247290054882a0d01044082cf43e7a6c15208a830bc17060d13048982e3419460dd33a8a8294cd9124484ba8ac5bcc3de609f30b99822cc15660c2b0675830f463b20c5d05fa504562d9217292884833a42e660e4907158d6643de609f30b86822cc15661e8d0615833ac187a31d9042e82fd2d82b083d0fb585ccc1c567ea1300451056147a4fe52772820f4171a0d8d0651821f49bc940158400828f43cea09750f4653f96186a0a3d058993b94171a0d8d0f518328c158a087d26f2830f4890a1ecd06a98fc6c3de54de5840087dac11d60ceb220485ccc11660ab30599830ac13e6094927f88330417e95ee58fe8881c2ddcb56e52772c260c15065a20ab72c28f416260b8d06c685ff4b9ca17d304918286c2e6616f30fb591212b9cb0801051e820f4b70223530fb5832f41a4217330f7a8f12291cb172b0f9582acc2d660ceb06f992192becb1f9b062d82acc13660ceb05f9921928ecb0c0125408e314632a0dfb05fd85fec15b61edb06ed8336c1476177b0fa394594188217d1065c87cc4544a2ab10f828e942a2cb08d913195859610020e4105a087f32bccb097b1c628376c144e2710ab32cb62cf8c96665a7409bb14f38a0dfb15089490294cb0dfb04ed8289c4e2222d4a132c309414c97c65845687e0cf1096c65868d85c6c3e361733055985acc2fe609f3057592196890a083cb832dbfc489095065872e85f72c0cb1ef93104827e2ff4b17f3040585ccc156616f306598fe64129147a586008b154bd4a2308b5d2c28f4187e2fe119a4832f2c74b0c35058987c4c106647f11acc53696147a0b13065e87bac1bd61733055987dac12b60c3d052e900c4172541a586b182e4afd4b0869061e57a9615120a7b0bed87fec3df209f90b5c87ae4d44a0c40b552c2cfc17060ddeb952c30043d9217130b9187b74458a79c5110a8a6a41bf60bfb0bfd82b6c3db60ddb066d8321c1b0e3f55068385e1c14ce0e250bb297f143e6217210fe883104175208d90baa8261414ea0a330469834cafa4b17191ce8827e4155d4d25935a82002ea4b16c9042e8317456a67925846e85ca2b24b0bfd065e5a4962e660ab30599944967f325508b092c30d418325e24bf12c394417815e25848e9f092dc4b2711135889d52ec4b0c4313888210c104e7a25907882b6c61216a258600838f43db209c104de8b14416917c25ade294f12b84b0e3d0b8985c8c137a40250600838f412a20b512fe28310481c217d105818e0c2804b0985046987f0abf8b0c010f648254416a20c410b4482ea28f8b08d904a88e522b78b0c35060a8c84441922d14a9e2c30d4147a0c15168a8a024179617cb055985acc3f361f1b10a85e71618020e3d0b3d825ec15b60ddb06fd8276c144e45e104fc5bb161c7a09f90f7c8dba42db21eb91b585eb162e3a6845061a93914868a4081250085ccc3dd61e9b052d9c314898a0c15058e9a002898b0b13364287c4c9902261b1a025c316186a0a3d05899f6241636171b0f8d8d01411660ab30b5982a6c2e561f9b057582e341b1a083d36c28cfca868b0b1d06df96124909217330f759f6242e361f1b1a0282acc2d6609f30575820f42e1e0c35224287b9417ca247ea722df2246dfe179d314282e74888a3dff14ff8ea643d4642451aff91022848b31d912af85ccc1ab616f304d98302c6bfe3f5ea222c30d4d90a0c1506075a1161626089317f087dac11d60ceb057585ccc11660ab30b5987bac15361f9b0f8d87a8c135a0b1d065f87bfc91123310a1c2c30541a257d85844e836fabb0b1f1d34005b6162fca798505c98374c18260a7d06715e6161626) (ReplayFast.packedGroup 6 0xba90bb482f449e6a48e10fec87d743fba0c5d2bcec5ca42fe6173306d985a2c7e6a0b60a5cec20043d920a41050687bc42e921f0905d485ea41ca20bc105b485e641b3a614d0fee82e04486a168b04c59f9e497e17e9d8bda87f14176e08010600830d4f51a0aaf0bbf879bcf10a081524348d0e4718216c3068d82c6c701a1733045987eec10f60cab0f5582b6c3db608cd066d828ecc2ca49d505c085cc42f822435062085e64141a2a48a38ec31e47b720d5f046787a5c16fe721ca98edc4747f2a3bf51c0687eec10f60a7b056d87b6c2fb60cdb0b7d87fec148e7ded330e5c4762cf6097b1c6282b6c1bb60afb06fd87e1c13b60a27330ec27e43df20b4d310483034141a17d8b90ec20942efe4081360e85fdc162a35e4b60ec303c162a171905db830d473a27d250f7c91e94701a3bf50b4f87eec66aa09e5056d82bbc19b61f553ef6988243cde0e1f1c6085e5445e14bedb1769cfb6123a177ea9f6c7b242d624af11f7c5f7b618020e3d0f7c9a1c413f175ed859987ccc19661733045982acc13960d1b06b58202c12b609a3195b87a8abddb0b33065987acc2e660ab304d98346c12b60beb3576c268ca69a1ea2b976c272c4bd217cab176dd3b49a9a550139da85dfad9db48ed0fa7993b2e9db4b4d0bbf553b6b1da0aaeb276c5dfc969a0c0ebc76dbfc41b1958ed8408822fad1db4385061a523b62f121f4f2876c5c749ed960ed86008336c2e0e0c41065c87d129edb0c010f64931b4975a1711044883244152e09e72e36975b43d4278850bf085b9abadb0c353d3685f141aae72f52666827943fce0c1706aa827c43eb20c85068382c1c3db60ddb043d82fec130e08c9057c82d9413497a6d8b739d924f35a08970bfa85c643f8a0aad21d65f1b62e323c80ae36c2b94e5ea0d56a636c30043d9217b10fd8821c41bae706d05729cbd416ed706dbdd68232410f61edb0f439deb43dae628d05bb5deb616ee4ccd041b835546bbd7bad8f509e2142fc21ed6a5d6c357c3cfe63aca9d6c5f84165d63ad841f966b2875b16b10f5d87b6c2e8e0d2d049682d0c1b3a340504d15e6b6889a71ccacd6c30041c7a632d04cc836641732082f0ba782a3c965a66ad05729cbd4145d66ad8f6485c643f8a1f51385682be41bf60bfb0bfd87fec15b61edb06ed85f6c2cf60d0704dd829ec6a8a0c850664827a4587570ad861a8223cec92672d38e68c87c1a9e0de51611827c4131d672d98af9113413460d4f05a18d93a965b1ea13c4285f84111d632d84d692b34e59a67cd058a820942e3239d10f3783004186a422d0fdf8287c13e20d550fac829fc15920af9397a827943f76087b054f82b6c3db63e41045c8336c180e0d070bfc8c7c2845b1f513616827c41c3d6c2d860087b2415921fbb043d831ec15b61edb06ed8336c2cf60a3b0bbd826ecf0921f3105d482f44188208d926b459f36bb9a0daf063f85dbc163e76490fe28345413e271cd109f826fabb9b0aaf3b2498a34d59a71cd2e66829fc2e321fc52f468e95c5ead71cd85899599416660cb3211a85ccc15661f6b068d8256c187a596104d18354cfb696acd868a85c7a959b4ccd0bbf5cb363d4278850bf0832bc2e327c8cae66c29bcbd1a166ea666c30d42fca72f4aa66c37ec3ff60adb0bed8336c2cf60a7b2ac45c33610020e31069887f041ba17f4d868d87c6c2e6616b3152f5dd363d4278852d3059d362fa61ea2a3a6c2e749a9a0c3cada6d4934173a72f4a5a6c30d4182a72f4a9a6c28f4783e0b12a1a6c7fb4a89a375f3c265b536fd1a09a2a6a6c28f416261f6b057585ccc2d661eeb052d87c6c13463c1f0f515853616260b33065985ccc15661f6b068d8256c3fba09a30f518330c7c316a4d840e94934173a628ca926c30f4680a1f6b04d187a8c2e661eeb052d97a12a89b0b9d1a028e27a889b0c7922c65e136147a083d061e85e743f3a62851acc85ccc1a561feb068d8268c3d461ec312af824f410fa0e5b0b46822cc12565c08a9c6c30043d9216b118e085aec18820adb047888352ab1b0c013946838f28b1b58850ff69599416660cb3211a85ccc15661f6b36405fa36da0a1ea2af46c26b4ad1a668d3dd4838baad1b7ba90fb759a36186a081536065ea36148e39d936fa5aa3613763dc106a65ca363efa09c105ec58a36186a0815397a5f2363d421fe128a08336c13b60adb06ed87eec16f6097b384699184b109708d8f64838bc988264613c2482ea43e12670d05d782874e5e9670d861a82b943e9209f1049785f94175d730d861a87fa4103208b51d1485fcc10160c0b0b9982acc1366168b0fb58346c17360cb306f58356ca81a08830f518268c5f92660d0f5096fd4155d660d85df94834135a0aaf39fa826fc5ade0a6ea906dd034b81a26190bbf5f0363ffa0d64ae06d9ea4d81b2d6f0f3753036c81a0b12ba06dd4141c5d540dbc0682abac81b337305298344af01b3f490f518268c5f926d052dfa87a845b1609ad33fa98fd414de09bf1fdb8fecacfeb1f3f0b3787f149be95bf5851e82de4678e2768b9facd62c5b162a4eb1fac5fd4621e4df505e285ebadbeb65810564537d618021ec9071e923d4176e617505ba85dd43eea17df05a682ab43f0e0c47056d8376c2cf616c704dd8a6a42d620ab10ba8925d417514af58f84909e2e5eb6c8522628c37c60f142f58659837aca2e95cf5863c8209491ea4f750600838f413320d990ba7905d42df148f5860087b242e221f11054b82ab4fea223c1045853dd6176e7775adba82efaaeeb0b132c9a934d417257b758bb18eec2b6eb0c010f64838f4155a6db13fa885dd43eea1f87062382b6c1bb6167b0b63826ec53520ab12c20925d61bd209e90f76545d67e9243b4b0badb6c4177d41759e4a9fd42fceb091d19088320c3d06083d06f58ad4c1566080b219a569d62d920c350ff28fd241b0616830f75827ac1bd60beb0b99822cc156609b305b985bcc2d161f8b06658272c18d60d1b0b398342c1916099b046d8202c12b61eb3055a85ca47f326a60b5dac3874f669))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2659109c5678e155a0bbeb4f1d7b8c2f6a0bbf28f1c2ab4101a0d51354685ac2bdc756e305df82ab4101a0d4cab71c7b243f0e0a47056d85f6c2cf60a7b149c5cb8e10020e3d055e87af418fe0aad3cc182904101a59c306a69a7e418420a47072385dbc2fb6083b351e829ec3e4e0b1f21a1969029ec74d4d05bf830043d920c352b4185dfc88860aaf3c4282054e4c6380d0fdd831ec15b60ddb066d859ec13760ba90bb487c24940671c30f3787f14a7da0e4d06269198c18820a410f7882544834659c2a331c5f0417a22c492ce187f647e6972638600838f42f6a08750b5a826d41a2a0e15232e8387c2d3e5a830f3794e8c95461f0d06268223442126e79062087df41afa0cdb04ed82b6c1bb616bb04838281c15620a850fe885fe2a7471ec9052087bc4141a09512ce19068c2e921f0905d4859ec15b60c3b350182f04421217990b7e96e0a83471ec90fdd821ec15b61edb0b3d828ec17520bc10bb485e64e3862434a551c20041c7a54832e619070c15b616bb0fdd82bec120e08670ba495634924616fd07019210cae4617c12ce183904c9060b430fa18261416626422ab91c30043d9217130620909e42db609db0f6d8376c3d8e17a706f682fb42cda096d056e837a410a61f310b6982a4416866482a491c38f4f3060dbd06be830042e460985054282a44166264230620909e42db609db0f6d8376c19f609fb0f8382a9c140e0be90fdc85fe415ba0b230fa25908e10021ec90be09670c16820d4132418330cc786176905d4879ec3db60b3b0b5087f643cf2168b0b9996f0e2fe60cab0f758296c3eb6325eb1e1c5b24147a71c31f9a824e4197a778306f587f7415660c5d125b5670e10020b8111e882d82e38716c90b4596d244bbd41c3860085b243d920e3d066d859ec11f61efb062082ea42f82176905e893cd43fb20d0305dc97824af395cc3860087b241c7a0d4d0bbe9e60c2dfa0d030701985f43cde5f43056d8336c2cf66371279a57d0e2d761fbb043385d241ada0b6d0f369cd741bda17db0f6382f6c3db61e7b29f650d0e2e464582bea1c25fc16fe4c43057285ed4162a0d15070a9250cc8866174b4a1d990c78dd49438457836fc183e0c9f35269710c159a628d1e379990c7f6e0a6eb321c30d4147a6a3d05618230c12722b53065e9de0c19aa2c9f06f55710e3e7e4d4d3d415310e117e64433d46946c2c88709ad3c215110e103a474cbc21c2b349a9a5282b421d2a0cee9948438400828f416825b83072c832f41bea1eeb0b99820aaef070a3d0589832f456a663090f7556e0e147a7d8304d187d0c197a30493e4887baafb070801068d85c6c2e660ab305998262c683d4583858a8290af3070e3d0b8985c8c1486210906938218c18c67e83856d94a62bd0708011a1c9f024d4797683b341838f2ad070b15250459a0e3efa177d05e05ea0ea50608bead41da8f41272617ca541c7a84f10a4c40a941d1c74b9061ea13c429e982b90708cf0f4b8357c16fe5882aa41c322495e9648384d18f3bc7ef20d1aac41c303c2e320bb7041f9fa7410020c010f64830d41c7a0aaf0bbf9e214102a6efd3d468e03477ea1fbb043d831ec15b61edb06ed8336c2cf60c070b63828ec1a0e0ca704dd9300c18820a41050687bc4169a1f0d04de9a80c3cde3439250182e042ed20c2105d49c8f4fc496a0384a8905e2940716c91e148e3042d861729068d831743f225af0a601c5b243d920e3d0be08223419120b4d047a83034137a16fd34fe879bcc7fa0ba90bb482f445892170306dc82fb415de1f5d0fee8317410ba4cb50b9458ff63d9217230f9482bc42eaa0b5115128cad42fa20b5d0bfc87f0c4c9169fd84008e3042d863389068d839042e666af11e775bbf618020c35071e821d42d6a09b5068a838541c3e169f232e90af4ecfa17a9057898df43e1a088d06208336c3fb60adb041d87eec16f60907046385a9c124e174904de85bb4181a1f6d0676957641b3a0a630f3787f74718216c30bca98e947129637d871e85d34169a7c3d06068336c3fb60adb041d82dec114e092704de85bf4bcfa1e6f30bed21a43f32243526ee579f62e26172305a896b62ecfb1ec93c3e85d34169a7c3d066d8276c17b60adb06ed85f6c3f76086704bd82ea43e1217490f3682db41ada735cbc3ec30041c7a17130f868223418824279066d85b6c13b61fdb0bb487c2415b61edb06ed820ec2d761fbb04838231c19f60a070bd38249c2e9209bd0538830343e9a7abd0f379baf416620be90fae82b7415da1fdd04298367415c6176cb75ec38f43e621fd10bfc8321419fa1e84bd5ec5b24186a3c291c6085e542e520c5d1a5450af63d920e3d0520828343de20b4d0f86974f4137a0dbd18249c8f4fa7a473d056d859ec17521f090ba4821ec3db60a3b05e082544b479473d8f6e87eec118e0dc70ba485bb43eda0ced057185d72fa7b0e512c9e574f6104e0a27056d8376c18761fbb05bd825ec9739593d86de8c124e47a0bc1051d838ec12761edb06ed85f6c10f61f7b058382b1c134e55d92d1ec79bcd47b48690fcc879e2e47b179906ec879e490d21e6ebe1ec30041c7a0c410be08223419120b4d0606907742e921fbb043d831ec15b61edb06ed834ec2cf60c070413832ec2df60d070653826ec137a0bd90b7e9c7749bba1e6f151282d44190a17d10bfc5377610020c351c6085b0c3f32179519c482c6c1c822548b8eec7b2417520bd1286e50776186a0e3d0578879b416da0d6d30ae82b6c117616bb057d8241c114e086705ec9cd742fb61f3b07038389c137a50dd0be882cc415de17f90faa820e4190a2ec90f37543762e461f310b50833443fb20db90ffc82bbc2ff20a8505a187f0c13460c533ab48346ae6bb16c90f6485c4c1af609c70fd382ea43dda17690fae82b743fba0853062e85b4c2e520b433a5a85fcac2bb1ec9071e859ec104e529905d4826f417a21703279a51976180216c90f6487e1c108e0a47056d87b6c2fb60cdb0b3d828ec2ef60a7b25ce831042f82088d064485d2415e2) (ReplayFast.packedGroup 6 0x762bbd3093fcaac5708010422831141c421738ad15c20042d920e110488838c2a45709cb0fe585ccc136616eb19f95b0ae186a08153fd85d0ae113a7a8d05648b7642e9a1fbb056d8336c104e0c01071e82834181a0c410646826f29f970c3d3a92820f2af975bcb1d1459f2e186a0ac50b62838bab79717f304058302c2e660ab304d98346c1bd60d5b20e55b72ee5ea17ed39f95d72e3e5a4152aae5dd7c4177d65cba7f9822fa8b9716c9061a82ad43f2a08550b948d6643dd161cb86749932a83971f2d31658b7e2bd971ec90b3d8d3c29d970e4b0fa590992ad97080106bc8fcd414ca2d8b04109670a95970c350faa820e45d9162cba9a68268a85970c351fa487f94f9aa0beb15c48fe62a9974df1041e5932e2d9240cb047485ca410167fa5055987e2419665508a065dad2cd24a774b0b35833aca0c9774b861a82c4c17960ceb055a85d4c2fb96b4b861a82c4c13960c6b0fb595c8286971f1d3ea5d1e94ba97531d1c06822343e1a1fbb053d8cd5415b617db0f7d87fec10f21ef8a8a5c30d4b8165d8b040c85cd484960e17049b87e3c3f3e3a2904058f0a41566088306f59262c406a0a5ea125ce0343f760c7b056d8376c19b6167b04dd9362c155a169706db9012a909708c30b3e85c12a0970a3d053e82fd280973a290bf98202c181617330559826cc10e61f8b068d837ac1ab65d8131c587f7c5f91638bb5528c844406a0dbeaec5c7f7c3e9e758aa6c5dbbc41801758b84bf9e22c1106618b24c58297c170609dea4c5c3004fea20aad28a95862e73a2380d36d887eec15b60cdb32458bccc117e0c35101a82e0c3dd60baf0b99827e43df24de1116a8272cc4120b9f05f79c22c2e3d648b84df82e0c3ffd788b9a1c8b7a42d2e508aa445c29541609708b8faa9202aa1170db727f9822fcacca0d5f0557830043d920c351c0687eec10f60c7b056d87b6c1bb60cdb0b3d823ec1476177b04dd85dfc143a72f52666830f4107a09e5070f836743eba169f04f882a24f4161f3111a482ea417a20c41048682b6417817a0b860087b242ea20d5105d48310417aa0bd105f45f02e9812168cae05c3004104e0927056d820ec3f761fdb0564833243de23034a405cee541869700b8b64830d4162616e90f6a87f7410ba0b92a7f9c7b24151a5bf339f985aa4d2a60e0eadf9c7b241552695306fb5cfcefbe60c0ea9f9c5b24cba61728a1f9d96d410017df38f6485c6492a61f290bd4934ccf5e6097f28769dbcc15ca17b504da82c541a2a0e1539799becc2ede6099063f5dbceb3c6787330e9859ba8de71fc529f65ebce159a4d4d26799110c2efd72f3857285ed4136a0b15068a838543ffe6fb2a679da1cc18020c35071e85c4c77ea097f3d4182bc4701a0b7f0f3787eec10f60c7b138885d543f8a0b51056d87b6c1bb6177f05578cad4e2660cdb055d859ec180e0c8706c38369c14760d0704dd85e1cf10a081505ae839343e62085331399670c2f820c4104188fa54ed062bdb0fea8387c1c4a2109051991acc1a061f650b4f589ce10020c01052082d041c820c41324185f44168617f913245e1ce3f8a0b5138995a1ce15ca17b504da82c541a2a0e1504bf82dfcdf6709ad3af18200418020e3d056693534f5061e6f070f82abc2d3e0af105a89e214ae661f310b58839348d660a4105a0839041a825bc3324185ccc1686168b0f3c820e415de17d1235c831043efa4d79066d51ace1c7a54b304d187a8c16860cc30fa18e4a415de46b90bcc87df4b70616fd1084552ce1a360b1b3ec185ccc11660e590bf9832ac3dd60a5b0fad831cc18560df5046682144703d5733860085aec3d7609bb056d87b6c1bb60cdb0b3d828ec2ef60c7b0ba492e7460694d338b648b7a4785234390b949cbb4119e76d304d6938cae26716b104dd8376c18f60ac9066483224a7194e33845f9574c159a16c31c608346c163617330459832ac3d5608cd381982bc415921fbb056d8209c107e097f3d4182dfc4e220aaf2224830d2e067097f3d4182bc415921fbb043d82b6c3db60cdb0413828ec107e6bd305bf89c42d7a70aaf040083004f10a616505c09f60c2f821799062083944729155d3b0e982efacba70c35159482b541a360ab50b99829546b323b84b0e9c5d4415e20d5d161182b241b6a2e84bb69c30d415ca17b504da82c541a2a0e152e699f34ca9a60c9f3a698307af9a7081d2da65734e186a171f05cf9d34e2f2a2194aa69dc34c155a17510b5887aec15e20d5d37405c34ebea60caf054f8287cd2867e52afa9c5b0c71820d1b058d85ccc11660e4b065587aac119a0aaf0400830d4f10a616505c09f60cbd060c21062c9ab342fde0c25046a8fec2b2a708cf34a9c7a5c92a70bb738a9c79fcb8a551539b90888847ab14153a22190202fca70c35356682ebc173e17950fcc9a8f4cc86083904d1895441a360bf90b9985e2ac4a70d510f788f102f8a731510f515714e1abe1719041f9f50c117e097f27b19564c9b260aad2dc99b64c1c7a171304318318c157a1ebd06d79204c162a082504469fa0c5b815b93871e83544db260abd0f5e836bc882608250f788b08adb27568305575364e18fe568306575564e1c7a0c793c4293f8c3e1a0c4d044687e3416fe4613057285ed410ea09b5068a8842416fa1f7d06be9ca4c177e6a9386a895bc42d617293860085b243d920c35058985c4ca9060c41213c8336c2db609db0bb482b6c3db60ddb045d85aec3f76090705a38219c3d8e0a0706a385e9c2d620ab10ba48333415221fd106f4829c41c3e17f904d682a14b99a0cd116f48f0a4b0d21f990bca838b4b1c2172906ce859b410a60c3d0f34827b43da60d1d050587b8c7d5e227aa309c30041c7a3bf504de87df45672080105209670c18420bbf061a97a3464820e1f06f29a8f2882717b521a185ac4552a0b26a409c3004a9060c41066d82b6c3f760d2721a1833229fc70c352224830043d9272e334f19520cabc60cc90fdd82b6c19b6167b062082ea48cc648693af1d7a34177d55e38bda9678c177e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa3d0ff79edd43e3d6d87851e85f9cf6ea0816aac3d3a1c147a0b1305fe8274c197a0e6305c98296c2e661f6b1f025fa1e147a1fd73dba830da9d0f16c9051e937ec850e0cbd0bb187ef42fde0ca306f19fd3413922984a143c2f8c2d3d7c87860087b242e221f1104488215c13ce0be7040887cc42d761ebb056d87b6c2e0e0827068389c445c4a16b504da835142ef20c84a383c30043d920a3d058987ad4176a1fb52403828442e221f1104488259c122e085704f382f9c10225c0726fd9281c1a4a1763065e8278c17c60b93060b8296c117217331faa8346c15b60ca3048390c12940f41410ff389c443eb20827161983212b80f0a3d041182ff42e8a0cbd0f8385d8c3db64141061389c42900f500731fd5c01ebcca29a8a803c38f42e26094306a182dbc13de081114d4859ec3cf62545056d87b6c120e1f07134087de4168963fb8408917ec53517dfb8fb58346cdbf73e050651537ee16260e5305298d014194545fb8b3d825ecbcca0adb06ed929942f5d51fb867a85a32c3f71f1d060892beca99a2214b77dc275cf5f61eb6bb7dc20041a820e41070251bee65720800bd7dd6fc4d5015afb8b8982e9cce694afbab4189c4471e23f94b17dc5c342d1942fb938888852f9f70c35051e969ecdef61f350f518268c8d0a524d24009e1342e6608c3069582e6c463e0bfd0bfe98deadef77d7b041e96e043ed608eb067585ccc11660ab3052d8206c3f365e7ab1bdc5a341b5a0c12bebddd5ec187a0ceb2f1591d52eaf70a3d058985e743f3a35990b99834ac17360d13048982d8c1b5a0dd3233d579ee1626695506898258c16c67a3505c9519ee56a67a7b840185a32b4f7080105ce833d4187a1f6b0475833ac2e6608b3055982ccc13560bab0b9587ab43f5a168d05c68250414420b80a83dc7bb41bda0e330b6e5feee186a0a3d058982e4c7e1a0a5b072d85ccc11660d1b0465835ac13461ea30fa1832f43ffa0bfd06b28f7ac11aa39b90fee596ee1a6229df116f5e6eed376178938dd5a6eea9760db725f65c6eed57662baa8ddc7ac411ae09370f9b87edc10ee16770b6b82adc162a08250b8c95a0cfa956abb8f648259c195268432ca958aee1b6e1ec934219654c1152083f04679972aa9771ff705b382d5c2eae1f770bfb9a10c9fe570bb840085b24186a53eb040a9f06c8db6593b0508838441a220e670fb38385c1a2e0d9705e48359c192e1f172ff585fd416363b851c87822cce3d61ee704259222ab27716c9381d8e564e5da3c290fee9b8ecfa0a0dc9298d5b8ee100216c9061a9c7ac14aa0a5d04d182ad42e360ab312a985ecc3d424c3b0b94824043e020b60a61dc5b243d921fc93e8d9654c11520ca90b54920ee1a324d32b81dc5b24186a0a3d05899386cd0867d1b2ca985ea4bfd60d1b058d85c6c3e363b850b99822cc156616b30f899c7ac166617f3072587a6c2e16098b0fcd85f2c15d617290fee8394c2ea63a55055a82354144a25851486824f418063f35139a51b6e2d920c35051e82c4cb0b609a30f5185f4c9cb6555b270d9a10cfa3659530bd493d6c16a60a530ba1957ac2e6609cb05cd82ad4142616e905fe8f5bc2e514f5b851e82c4c1726666b1acc8396c127a1fbd063e85ccc1166168b05cd8386c13366c2b12c2820e41245555b851e82c4c158608c305c99de0c14b60bfd0ffe85cccd47a0c9b05cd8338c14254e5b840085b2414220e670fb38385c1a2e0d97070085c0410520d67064b87c5c8c2217f51c8785ccc3dce0db3056182d8493c1585b84008346c1636171b0f8d85ccc11660ab30b5982ccc2fe6090b072587d2c12d61eeb0f4d85c2c2fd617b304c587e6c2f96729b05088399c3ece0e17068b8365c1c02170106b38325c3e2e0b610b8c85fd43fc2390f06bc82de43dce1f99062c85f9c6eba0d15051c9452c178a0de6b94dc5b24186a0a3d05899146c3f9209c9046e85ba419d20ae92c428d664156a45cb04a982d4c14aa0c2505099dc6c4e6a0cbd06018fcd2ee370801051e824f44b0a56cb071c829e416c20b4104be54c6ed08617a92ca99f46e3fee0b670bab837dc1c1e1f770bfb9b72a8a370c350589833743e260833055a9486c9c363599342185ea4b2a60c0ea70dc7ac412ce08d7049b87cdc3f6e1eb7055b82d5cf75209d6a90dc30d418aa0db71acc5f06e90367feb0b64820a4b4561e7306b985ccc1366096b044d937c2903716c93ff582f24b4563d992ff55ffae1b6e6beaaff5c28f4162609a30f519c7ac6f0a7d050b9994bacccd56bebac428e4ccebda2198a9f5c7b5c3e5e088f0b7382b9c2dae08af06189d8aaabd70a3d04b587bac197a0bfd1ef58c7cc142571eb851e82c4c1aa60a530ba187f743ed60ceb057585ccc156616b30f7587e6c3e360cbd14f88284aa5d70a5b0fde979ac17257ceb840085b24186a0a3d05898346c1636171b0f8d8226c2e6608b3055985acc13660a7304798222c2f160c4b072587d2c14b60a9b0fcd85f2c15d60d7305c987f74106608dd0be98374c6b320ab50509831543f2a0c6906fc8338c184a0d3107189c334127a1fc11a1a958aabcd70b130fe98274c55ee35490509599ae3d866fa913378206c18467c52a535d85945f29726b850485b443dd1626b84d6971acf8d717830557571ae10020c35051e82c4cd6566aab071a834d4182a09e5040a85f9415ce16d7047b9d72ca1da3959061e820f4940217330bc58312c3dd61e9b052d8bf241636171b045982acc2e16084b054d87e6cbd561f1307298354cb2020c1305fc87f8c160a2551049e85d0416b15eab8b64828f416260b933eda8374c14d20c1324258338ad5570a3d058997cac187a083d1c59922ac2e660d1b05cd8268c3d46091306898294c17fa1fbd3784522ae16261eeb052d82e4c1ca638c9264057cae16261f6b05759af442e6616b30f758296c3e367f90b595c30d4147a0b1304498bf842d5e1f6b0475833ac15d608150b99822cc156616b30f7582a6c3f361f1b0689984ae13461ea30fde8cc42bc570ab304b187e6c1a25) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa53073196494194540f7851e82c4c17260ce304e98a242eeef47b7058955dde147a0b13052d8396c12b61733045982acc18d61f6b068d8326c17360e1b06f5830f4107a0d1307298374c1cba5177049e8248c5ff15177851e8cc44197a0ca30401898d2dcef08010b64828f4cd6e09b106d882ec41c521fb7048087c04156e0bd72eb382924162a17193cdb9b6dc1a264fb7052d8256c2e660ab306d9834ac1bd60d6106c682e3410060a7d065e53ede16266bb70b9987dac8f6f0c3d041e8394cf56d6bb78fa587bac89ae1fd70fac8aac43fb208b91aca5b6de17361f9b0b9982acc14360a5b3d6b5e6de12260b9b0bcd85ccc11661f4b05a582594186e08b9155885e643eb208a50feb59ade16fe62b7045f5eade1ba60b92ad5bc2e6c3f36173305598286cf5ad62b785899695c91ae45370b9982ccc2fe60e4b0fa5838ac3dd60a1b052d98cdc1226179b0fcd8216c11660ab30b598206c19d6171b0f9591cde187a083d2d9bdb754e0ca6dd7361b9b65c17256337bd6b82acc1456172b0fcd8344cdcae44d706129275a8a6f0a3d058987dac1a360c9b05cd830f4107a091306898374c1ca60b9304ad82acc1bd662370bb1832f4662208030651898d44cdd6237851e9689c19c61fbd36fd5b0de147a0b130725838ac3dd60a1b052d8289493ae09130bcd87e6c10b608b3055985acc1856081b067585c6c3e560c3d041e9b754dbae0b9306a99ab9c1946093d0bfe9f02c1b196dd7851e82c4ca1ce17d3049e8328cf3af087d0b4697024171949d78400828f4e5ae7ad7055985cac3f360d132d13832f414fa168d360482e32f5af0ceb0b8d830f4b3ce083cb96bc5b2489ae0d130bcd87e6c11660ab305a58a43419d67ea505525135e147a0b1306b185d8cc5a948d7864e87dfc2dde2fe10fb5823ac19d61733045982acc16660c2b0b9587e6c12260d1305319b95c141e17192cab87a7c11722ab10fac8336441e2091f0b7e85d8cd74959578fd282f8cd74a17630b8e8247c701a0d5504f896c12dcaf080137f89e3b412924ff105c683304a0955a57840082c54122a0a1528cb85ccc166617f30fa58286c14b6605737f8825241c9270570f4f8247c18124c96b82bd2394ddca43d4b02bc2c4c141e35b90b7b9665c2f361f9b045982acc16960a6b040d833ac2e360c3d041e9b754b3ce4d970f899b65efece6ae6a6cbc28f416260b932873824f42ec662e6accbc2c4c12260d1306f190692a32f0b130fb582e6c5fc20c3d041e8244c1a260dd3072982e4c12b60d5b0559826cc19660c0b38328d6e42dee0be30bb18ad4a992f097105c05d25e16260a8d338b87bac1bd61733055987dac1736095b17f0830f4107a091306898374c1ca6095f05c959c5e2cfe4c6705cd85e6c3f360c5b0b99822cc156609b305998222c1c961f4b04b58286c14b6170b05a5829ac10360ceb0b8d82fcc187a083d370b8233cb42d6e178f509e9843fc22ac30408834bc15ce5754ad0bc2abce3ce0d5f04af9905aa42f3195310bcf25416994217844687c34189a29b118ca8b9e43fa226a4b20bc30041c7a4fe705ba85dd41a2e17170f9b832dc127e0c6f36ea95f9c2fbd4fe78f3782dfccfcd57e7858e99dc2cfcf6be704b39759c113a51bab5f3d779cf90e7d6705db879fc12fe7afb05df5779e3d6a0bb505db87a5c2e2679e70fc99401af3cf1e7f38035679e147a0b1306e99f19ae3cf0b15048a82854bace5a6732b3828f4f6ce54e7049e85a5cdbaa6ae731738387ad5cf0b130f898354c12460ca2b173c5b24147a0e5d1f02821a419460c7d0f525539e147a0cbd247385a5cdbaa50e73fb35239e2fde0a2526925439e16261f130be988242fecf16c9051e82c4c17263f3906a9833a4f81a0ca2bdb3c28f416260e5305c985f4c19461fbd0f619f59e2d2e6dd4aeb3c20042d9209b106d88292416ad6567840085b24147a0b13064a8285c1c6e1fef0f8f827dc1cca0965060482e0416720971049e822945d6a0948ad33c5b2416260dd33133830a419b96267851e82c4cf8cf0b9306a98a74419454c678f64828f42e260913068987b8c14c659a70f4a82654189e085f046f85b7c165e08ef0fd782044d74e0915050a8207cf6ea089eb5d3c28f4824e081f0bb1832f417c6089f045c87d941b0e0b87056d87b6c1bf60c27217d5669e18020e3d3a53826641b320b99067382b5c3d9e0a8f044785a3c102242a7057c9ea9e1bf60bfb056d87b6cbd960d070baa931a2854f0a3d048a82854131e7b7505c75d29e18021ec9051e9e89c108217b10fd8821c418e20d37063b825dc3dae0dd70beb8cee4b64e0915050a820dcf6ea0a36ad93c28f416264127041b8358c2ec60cbd04f182f8c17260a37052d83754163a1733047287dac1b0e0c3d056d83674118e08eca093db5043eb216870f4382b6c3db6082705fd89c4474917a27b11382abab44f0a3d049e8278c17fa4dfb33c35889e3d920a3d0b899d31c3d3a099d0bcb87edc16be093f047f85bfc1ade1eef04089bf1c122a0a15068f9edd4133d6fc7851e82c4c9d8e0d1f06b185d8c197a09e305fe82f8c1726099f052d8256c1baa08b9058e85ccc15663f550ff58346c12960adb0651828941bf608c70f6182be411da179905388aec29d8f0c010fac83554a68e0dd5045c82be41bf60bfb056d87b6c19b60d870f43833942f4a0bf13d825d31e16fe083f23839f21cd70e097f0408917ec968e40c705775831e3fb646f2a063c79bcae8e0a3d070f85d8c850e0cbcaba3c3754117272a51faa8310c10867a24a5a3c349412be4946a9a3c30041c7a7b61057c8c6541a060cb913888a404104e0c41056d82fc42d0e2b00a4a3c5a5c147a4047065e836f41cc61fbd2d2382bbc3cde1f5906aa9ebec7b024246ad23c5a7c16260de305c98296c2e667dfaa123c375411720af906fd82fec2ff60adb0f6d8376c19b6170704138341c194e17872e12829d2808f0a3d049e8278c17fa67871dfc9bbec9bf5678785898338c1726334d064d5ae1e122a0a153f439b61cab0e) (ReplayFast.packedGroup 6 0x1789060892f7acc7f1f871aa79ea32f47f1fbb053d82b6c2fb60cdb041387fec45a9423f840085b24186a09c9062a82644e19a0ab5071882e149cbd583f861a85f9413ca169f070f95334dd89403f860087b24701a1fbb043d82b6c3db60cdb0b3d85dec18823e8505d452f7e104a5d853bba54f7e7f2a7d4ab1efc26b4181e177f048e9377adbbf0b1d2e7a5377e186a0c152aefcc8443d060c831c3c837acb7024da50559956d410165b34a0efc5b24186a17e90ff482064183208b5040898b7c1b6e1729040582acc1bd652df990885dfac5bf5cdf05ab8209486955cdf8b6485ca4af9617f31e1485ccc104a0d1b05cd8268c81be177f260685fb4fa9540df84079ebec19ed5f5f861a8220cdc4a7a5f3b2f92d7c18320b572be596fc4101d4b5f861a9f57c16ae0c15048e9aaaafabf4bed06075757e2fe6080b060585ccc156609b3068d837ac1ab66aecb4afc30044fb20e31052082b441882088d06c485ae42d414e5fbb7d89d22ecbf0c350b87835dc18324becbd2fc5e24bb0a4afab52fc28741706725f861a9eebc3e6a08b5071a834d42d2e0db70400828f416264cef26cf8224c5fc26ba50fb5823ac19d60aeb0b99822cc156616b30f75830ac1536172b0fcd87c6c3d4617fd06c685a3416825d9f04d691bdabb3f51fb198885dfa9b3f7d1f04af828f416265b1f1a1c8b7a4c8120c3d041e98a7c13461ea31c4f8354c2fa6231f0bfe996bc1726168d052d85ccc10564c093e7d85dfaa53f1719060758a7e2d920a3d068d82c6c2e36315f0b99822cc15660a730bc58312c3dd66dd50425830ac2e560cbd26049f6bc2d1a0a033b7d85ff417f20a45057490fcab63f6ced1c4f935341a363405041e85cccef5d7d1fb30f9947cd9da4d4d061e9e5bc1079651f8b64828f4162617c906148324c3d26621f04d187a8cf03e7fef230885ccc1a561f6b1ada5987e2d920b1323f785f2418520c930f499d07cc43f0d1b0f8d85ccc2d66096b05758ebc2e83f0a3d0f518e304ffde781f841e87dac19d61733055987bac2e56283f065e5ffbe636a17330695831ac3ed60c3d2744839728fdf0b131a1c8897c5bd20c3d041e9b7bc13465a8906a99f224c5096def8400828f416260d1b058d85c6c62be1733045982acc14e6178b062587bacdbaa084b061585cac197a7daf06c682e342ffa0a03058682b043e82170507028354c17f245b50f688291299df16c9051e82c4c127a496f24448bf84187a083d29b78230cb75e09a3054a8346c1636171b15cf85ccc11660ab336ea831cc1096172b323782e32a6df16c9051e82c4cf2de0c290f4991d841346087d05c68a6d41a55796fa1a69debc2e665848a4b7da1bc118609a3068d82c6c2e361f1b0b99822cc156616b30599838ac18e6084b0b9582bacc8122fe1061e820f412be16c9051e9b754b812168d3237c79f43dea1705053483142d0df57af068d87c6c2e6616b305758bf84187a083d04af9debedbaa6cecabd7c84142cfe095f36765eebebd5e177eadd7c28f4118609a312a885c6c3cfa0ab334705f6be10020b8105fa82c342d1975af851e9373c162565af851e82c4c1a56172b0b9982acc3dd60a5b0b8d832f4f3f20b92af57c20042d920a3d04d69493cf05e0e110588824a41a520e010b8082f24d65e091305cd85e6c3f36085b0b99822cc156616b30f758286c14b60c2b0535833ac2e361f2b04d187a8cda0a534d237b824f42e860923072e8e2cc17b96b2f851e82c4c8c5e0d1b058d85c6c2e6608b30559838ac3dd60a5b061587aac1536172b0fcd8344c89ae412f2d6782e4a825f0a3d05898294c1ca60e630416832f417ea7a7aa317c28f4162609a30f518274c17fa5c2f052985d0c50920d12ae17c2c4c17262b53052d884141186173319b95e0be147a0b1335a78244c1a2668cf2be79aaac19262d1504e58372cee9e17caabe7c20042d920c35051e82c4c3fd242cf051487c04ab9e09a30f518294c3f7a4dcf84e982ff456a555cf851e82c4c1a360b1b0b8d87c6c2e6608b3055985acc1c56096b0f758296c1536172b05759135ce59e1f132d67c278c19c60a7d317d5cb3e16260b9307298cbaa859f095f05898e8a4af962df90bf98f0a413a6173314c293034134568cf8b64828f416260a9d0b4e8224c17ba1f6b047582bacee9f1733045985acc3dd60a9b0f8d984aad69f16c9058982e6c2f361f9b042d85ccc11660ab30b5985fcc1c561eeb052d830ac17960ceb0b8d87cac13461ea325279393c153a169d05ee5393e12be0801051e94d3474520901237b824f4f3ad4a4f968a8bf84d555524f861a82314198a0ac50b6287b14196a0935059a87cd4e92e480f242782edcbf1d484f85898284412ce091705cb97fdc112d5f8fb0479763c132e17b70b67838fc12de16af17f0832fcf3ee1f6b0bf085ccc141e0b3336c75763e12be498eb6c7c23ac19d608b30559830ac13e6172b0fcd9b95c1a25498fa947822bc3e2e0d4f05ef82adc14de72f73cfb8296c1ab61ea11edc85ccc136616f30fb58302c90c9528f8b649723ce11e0bc9257b5723e2d9208d70f9b837242dae09d73cfb95ddc2fc262f734a09759ae11f72f719a6914dac11f091305cd85e6c3f36085b062d85ccc11660ab30b59826cc166617f30fa5838ac14360a5b040d833ac2e361fb30f9582fcc5fc20c3d041e820fc119e095f2207822fc2d2e08010b6482c4cc41e0b930be99b75c19466dd50f66826c41b6209010f8082e3414920d60b107c28f416260d5306519903c3d420d8d0bfe9ab9ac81f79f70f375103e16260ae70b6b96cdc115d480f858985c541c2e09370baf8297cbfef45370b9982ccc2fe61f4b07158286c14b672f7048985e6c3f36085b062d822cc156616b304d98206c19d6171b0f9582fcc8e6d79f784af85a5cdcee16f304f982fcc2e660ab304d98296c19d60c5b17f08244cc5ee0d12a37bc28f4197a0bf50bfe85a3295ef5777397bd8bdcb56e0d12b17bc28f4162677770fb5823ac15d61733045985acc3dd60a9b0f8d9135c81ee)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd7f0bbf859fd6c428121509085a5c10020c3504afa58841b0216775f10a4603424317670faba588302430d170f9ba58837c430ae5058a8245416ae1fd7060c8247575025d66db10c7e5c10ee9621861a8257d504217e9040c8306414321735045a8e8a42fe6080b060585ccc156609b3043987e2c1a360deb06adb30843e5a0ddd0fef825fda842bb40e610f60843fbe097f7010b5086149e17cf0bbb97604191e0b4f058a82094f5f5d8218fef87d3dd043321135766a0878e8209ad0fa7a1f043fbec02125f6b8086107efcc1060770086110632110f75837ac2e660ab304e587dac1016095b63e0830f4107a57750572820fd7981c7c18bf6973d30f838cc10fefa73042fda083f69e08220c181e0b1505bf825fd1601d3c18b64830d4147a0b1326a697bb4babe79bb51c0acc043e860cc37e608243c161efc8105728d6e515821ea31c949d6bd1d820c23066a85f4c197a1fdd0f75827ac18ba0dcd0b99822cc2e521e7304e58342c191608cb3935838c4156a0b390fb48dae31d8308010b6482c4c17267fbb052d8396c10421733045982e043ce60cf30720838243ed20e30c560c346cf9d617330b6687b341b9a1eeb052d87d6c703dfcc1858aaf30616fe097f7e406730682a6ecc18fefab306642233494c0063306186a091d060ab1304aa02085d0fef8e1e38983d8c1044187f7d86827e74ec60c5b24186a0a3d3ae5948ac1a7a173d5ba0830f4107a33f31c5985ccc737216f3064d82e6c2dd20ce9068982ad414921f2506716dd0615d648b50b59aa1043e361ea2e3a0c5cb43e5a097f7aa06ed062fe6080b060585ccc156609b3068d82e6c1bd60d5b40c064d0613960bcb5ea085f2b86831f6b067582bad7a831733055985acc3dd60a5b0fcd87c6d0301f541841f82dfdf501d54186bf826b5b08284414a208257d70828c410bbf830d41626d641045a8e8a42fe6080b060585ccc156609b3068d82e6c1bd60d5b06898244dec8208ad04d18d0643d45f64184a78377d0301d641845f830d4162608ad0fa7bb605808221f325ea834ac1656172b0f9585ccc11660ab30b598296c10960a9b067585c6c10b623f3061e820f413460d350bf2a810318836aa520d085dfda883ed81045f65106199e0c3f065fbb6043dfd84418400826056081b841f42085dfbb08308010b40b2103d0830a1d045f6a107cf020b12e420c7a043e2eed8104ab6c10610020d814820c2adddb020d76d020c354cbd55c04185899540481020ddf25ea834ac2e56173305598296c19d6171b05c999d341079e781fdc085f4c13a63d49041e7ee06640a0b12ddc0c30d419aa0de318447ae061c3a170ed5c0c216d0301cb81866d8276c15b60ddb0fdd825ec7f2a380cd1c0d3534523e5eed2eaf9020599020cc359807b606115a6a5ed6c0ce0343f76087b063d82b6c3db60ddb066d859ec2ef609bb0fa391bcc2d5a9981860087b24f0921f511aa29b0b417521ef13e7864606151afc810b9687cb5f5018181851e82c4cd2aa32110689b5a04172609e304e9832f43f7a0aa2eb40c28f416260e630529832f417fa0aa2fd40d572d0501ba818b7982fcc2e6609b30f758296c18b6321134769135c122592818f3788b14718a2c84e140c26ec9b15828184089b77bf9035f5f20ef92dfd9c0217ed45809d1e3990308010b6482c4d810216a304d18c8443d061eeb06f582fad8e0217330559826cc2fa61e730fb58202c3d661fdd2c308be5418ba3b48e040c7d0dbe02c7011908b5c03be031eeb06f585ccc15661e730405834c41b9a22deeb80c2c4c9a9a29df110f87a8b8e030b1305c98ad4c14b60c830b999757c3ce665bae580c2d7410a58b01860882094a2fdb30184d18346c1636171b044d85ccc11660ab304d98242c19561e9b052d830ac3d56175b0fcd835cc119a4a6b040085b24186a0a3d148f82e0410420c210fe0838c41b221729380587ba413ba3599046e82f341bea093d073187d4c1a6a08552765896139c0379ff37ffbc005c4020a3d058987c4c10ba0cc31e82830f4eec21f6b047585ccc11660cab0f7587aac119a0cbd0bde82f33c4030b136c0087dac15d617330b5987bac14b61f1b190882e4cdc7e170f0608985fc701a7d4b3d1f85f1417de1f6f07119bb53b003177f4c00cc8443d060c8306f58ec049f95f001f000830f410ba7e750bbf780063ed617330f7594b7b0003085d06618233462296fff840085b2413626d7f3dff98dfc1aed7bff85ab822741aee32110f418320c3dd617330fb58346c187a085d118f85a8c2d86082527df5e7fe9a9a5d5f23a6830f4107a0c5d042e96dfcedfe6e3f3ae58227416ad76ff840085b24186a79bb2fbf826c412021f0136bf82d5cc2fe0d77355591c0413ca17e50b8d8226c186e1fd70559826ccccca17b306b985f143ec209d705c8834c2beff16c90b949fd346b320ae904d185ccc1b9a24b8adbfdcdfc1aee62eca5bfc36dc92fd737f861a83054d555637f861a830543d060c833cc05b5fe3d42329506bb830d4182a091d04a49aaac762a16f2a4bfd38fc97da6c7ea8bfdf52cc2ff0c01071e831d47f2a167b0f3d825ecf38a711d056d87b6c1bb60dfb04fd8276c144e22d50f7c82a843e060878b63fd41fcaf7e0811343f92ed48df60db3283485ecad0ff54bb38a985ea49075507fb67685fb4181e0c1127df85f143cdd4fbf8f378e314a7bd57bf912f9cbb4785234390f5085dfc135a0b1d0607820042d920c35051e9acfc56520d1b058d8226c2e6608b304d9829cc12160c4b0f758296c10960d73279f838d41a6a17e504f2960fc8a7e0db51c0687eec15b60cdb069d85a7cd2be0a9104c885a441462172905c085da42f8208210610900fc3dd20a4506ce8d66411ba6d05051196a0471294f3fa11f94fcaee7f1f87072382b6c10760cdb0413978fad67f753f1fca859ec12f60adb06ed837ec13b60a27116a82bbaea7f0aef06e2987ecba95453f863a8fe542cf6097b056d8376c1bf609db0513981941c3d5e3f840388b52dc7f7d850b87538fec7be) (ReplayFast.packedGroup 6 0xc3554c8a0d44123a0c1561a8989ad868293415da087cb52ea27c6b7fa882abd46a20ab305b585c6c12b6eb5165a88fe63fea316c90b9482abd46a20ab30b8d8256d96a23f9907248e064c39597518b79827cc17e617330559826cc3dd60a5b0b8db8d43d6a316c904e49d98396a30b330f5985ccc13660b9b05f5a0603c6a30c5b40c068d4619665124e1a8f614418698351fe28b7544135aaa90eea8e5544163aed8134006b5462d160d8b0b9985acc3dd60a5b55c065546186af1513135823142d8a67cb0f6b832bc135a524f044182e0cf42208aef8a8c5cb4115a0aaf061a85b14102a097f05db820fc177e529f045f8303c16fe17f50600bc9442f021ef14328ae9441a9a825128f1619469bea17b53a156e9461c7a0903108487df41afa62530bda9aa4be4a30c011c87879bd572217b51e99b2e044ab182518bda998fbf8a317ed050e82074176e083f742887cb568a2845104576d146186a16c50bc19e214bdda21993cdd61146186a0c314c28b61462d8a0aaecc28df1ace7e5e851861aa41442d8a67cb0457823dcea0a0caec828f56442e5a097f045f82efc18020c35071e85fd52b220aaf05bf8303c102a171955c885ed4cc7ecb811e9987d341206088d1084831043efa6252d5c8db6c50b22380d070a834542d3e0e1f256582bbd7b220d4d28f1899637b230e3d04818223442120d7d2b7885ac415621fd1192475646f8d670bacac8c2efc2fea0c0f1c87879bb0b231fbb063d82b6c1bb60cdb0b3db0a0353230c35060c822d4196a3a29694885fcc10160c0b0bf6820741bba17330559826cc1a360deb06ad88f15d0422fc9041fa9a44e61a0c0ed348c25dc3dae175704db8b5bc1badda91863c82edd8521ea91a9279b3b355231f2d56609493c82a5f291a0a9b0d053001d291861a822d4196abb411d1470a46186aa521046283314158a0cb5059a87cd50922172d0f96822b4107e08bf04bf82dfcab966ddec248c35fc107eeda10546ad9842fda73ed4f88a424416de176f4a90833db2123cf110f5a82ed43f6a171914d49401c161e5e64cf88c27bc1bde9521057b73c47dc22c5117688bf5841c7a17130f6e87e8c18c61793058782c559702380d0fdd821ec18f60adb0f6d8376c2cf6177b066382f1c13769981151294fb42eba0e4d0bb67b446180217d17eb082c3c162acb811c068310411b20a0d134a714463d92090f058ab2e04701a1fbb043d831ec15b61edb06ed859ec2e0e0d0704dd94fb5bc221fd10598954141751de118f648a494f4f1ee11bd08bd844121e0b0f43087d84618020b151ce8b2e0413f21ef9046c8fae30c230c01071e85c4c3dbad66173b0821d42d6a09b5048a82855ffc2a1e156f082b6c2d760dbb06fd87e1c118e0dc70f9882d44444aa3e10bf88dde418820ab90b6d8276c3fb61edb06ed820ec19f617a70493826f4181a0b4d680885bb4e4f1d0118b8982fa4bdca0aed042982b8c19d9ffe18fe885f4478ca0ab90f86adf8411b20a0d310b85be36fc30c01213c8310416a20cdb0b6d82b6c3db60b7b0fc385eec3d8e1fc705a682e2527c21e6d053682da327c317130f6e941eb47c3088d065c87a242df216a10f8285cec65aa0d44d6f0c30043d920cdb069d859ec2e0e0da7062082234197216a10f4482ea4544a1ebb04dd87b6c1bb60a3b05dd85dec2ff60c475a70ac38343c30c010f64838f42e261edd0bc08236412a20a0d173c8dde43e620ab90b5d87aec13760adb0f6d8376c19b60d3b0b3d823ec2e0e082706d3828ec2ef60d07066382f1c188e09bd587082614169a0dc3047e837c410a6175d0bb682ea42dda5ee4da70c30043d920c41307685fc4111a0cb906b482d34d3c216f9060682db4110a20f1069196beb61c30c010f6485c4c8f8a0c4130768223419720b4d0b509a7842df20c0d0f4487c1441e20ba90691b2c0416d1e761860087b248bf64a8118ca837ec15b60cdb069d94fb4842e521711328283415720c410be885a84544a1e8905d47f58618021ec913888210c104e0c2705138249c15b61edb06ed820ec187616bb0f8382a9c12f61fdb29f683935e2c27625065c87de582c1f161860087b242d6a08f9067ca798582c30c4104a882f043e620df11808679862e2617230be88d5947062093305916d987f0c2177eeb30c2c542e32b3a122fdb29844e22762504a68249c3ef2083b1ec09831b94c34a8118ca837ec17f60adb0f6d8336c1a761707051d94fb4149a084d5630823645821ac61860083104197217d10b508e0c43e622a251d2882c24128a2224fc30c7f7de0c20ccf17f087dac2e661eeb1908b8283e0c3080147d0a8e84130208770b3b8275c17ae09ad292798dfc16ae0b150b8c8227567418fa1840085b242d020e11058883804135a524f044187a0c114632110f7585ccc105616ab06fa87f353b41b3a19ce88a644632a3051160a68e8612be1f4f04d69493c1106ecc14ed0c2c749ee9eda1ec20a1105288286a1058a82454142ae6a15450bda853e4208bf0400828f41626ed8105c18326415321e990bbb87a3c1b1e720906b1aee0417260a5b072d8356c2e6608b304d98352c11960c0b289a7da87ad42eb8106df75a86143a091d0ffb79a86167e0ddf050ea12830d4382a10bf6bca842e461edd06df87dbc1c3ac2a10b877ca862e461edd050e824743fee0a6f6150c5c655b0182a1c250bb2843ebe0cdf4790ba283d943f4a105ff87ffd1e429f20fa50f9285894217cf76c0826fbc94309cf76c085afb8943fb217450612862f3e0b3f06ef9aa95e6424bd4f450fc2855143178f0f6fbb60418bdf0a1cf9087d3ddb02a0a17050c26b4a49da0a184418c8443dd617330fb5a600525019f218617836fc2e1ecf21b5da9c97b1e43095f7d90830bc167e0dbf0fb782fbce4be17196a907ec8610020a3d6e90879d412ea0ddf355285a35e6430d2b0b9587cac2e660ab30b598286c14b6085b3d6b8244bba43171904d6b34843e9eed80e690c253c19de0a6f2927b548611064764ca90d2bec162a517ed290f5504151a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1737051fba7442e5d9471dc38b34c412ce16d7055bbe1c61022bad0dc38c20fddf621e97040085b2412fe9fb1599887ac413620db10fdb859dc16aefc810572bd3452ea20d76cfd8c5b5dbfa1efb1844b82add17a1cfb1861a83064196a0d670bfb85ddc13ee0a0f0fbba4ac30f631f4f0fefa0743776354ed0546822b57b62e5b10f8c87d9c11ae084f072785b3c3f9e088f669885f841c3a1f76ded8c5c541c2e09370fc787e7c2ebe0adf0597b34c42fc20e1d06fb796c7956217e158d8ae6c415fe9eb0dcd8e7ac4193a0d970fdb82b3c16be0a3f6f588383b63630a1104b38239c122e0b1705cb8295c16ce0e1d669877ac61c3ad430cf58c28f41626f6a15558beac4174617a306c98315c14ee17ff068795d541c25fab1ec20a11050942a8a10fa7ba74355630cff4a2072ac62e5e1f0f04d7bb604175dd2b1855990bd325630c350bf483064116a1fdf42588357c1b6e3a290bf98202c2e660ab30b458346c1bd63f4904d196fd43d42ad30c258f42c43d620967049b87edc10ee16770b6b82d5c162a91814820742c6745217f304058302c2e660ab304d98346c1bd60d5b06afa074576624c415d688395c112e0d570b738c844104a6d4d1e149f21b76630b672d30aeb4336630d5f4998a0745666208976198ab4c36663bad16198a2f432663626b06ab827fd6ba1c3318608a74c5f062d1d104ffba7433a630d5768e882d9b5a631e975d68734c618020c35071e82314198a0ac50b62bf8c413320d9905cc8339c15ae0c4f0f6785a3c111e0a8f3d53a84c44e4a17e1679087ddb426316f90441b9b44145dfe31c418b70c55c621717042faeb435c631e975d6882cdc11be16df0597837dc3f5e08ef67908297d24621fb555e88277c1106acc1072f82c743ea20aad0bfa8f8832463abd104ef8220d5982773f072f82c74fea1dc318f50ae0c5a86216e705b38204487aac831044b750c7bfa2f83121ea87c8ce4be081145e87e0c61c1ee9d0dc18c2cbc1bee081121ea8297d90631f23392f620c62f12e7d1392fbb604110661414fe8aff44a75a17e16fe86ff4613bebad0efe8c7abd6ba19fd1860087e0410ae0e570b7382f9c13ce17e117129f1b3cfa30c012620baf443f020e57044b85b9c2e327c86f5e8fcf4557a3bad173688277b17a30abf46e87cf46110693d10f3fa374327a30b37042f8237c2dbe0a5f059787ebc162a171935408397d598209dec6e8fa7443fbeb5d1d2e89c97ddb021f8305d769746186ad8513135b6b44175e0dbf0ff0b2b43d3a3fed16d6887f7d03a2177f1edcb4746186a0c1525f6826b5e52255dec0e8fb6042efdfed1861a83314158a1f356d6887a852da2d6d10bf0820453e41d6d1e368b9b432da30811735079b46135aaa91754871b4617061f2321ea8f6e375a31e7f6d68f6a442cfe095f796885dfb95a3170f216598bb3e5a30d7f0fef87d3c2d2e0db76a6868b46147a171b05598262c3f360b7906bc8344c1226167d06018dd73e9a30c35060c82923a9a3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x8cf0f4b820fc1afe0c356878a4fc42d8a80f143d8afdc4197d93f1f2f8822b43e9e16970b3f8257c186a0db756f883064181dadf1dd6887a842efe1fdf6fb8953b5eee20c0ef2f8f3ec50f621f4f0618b47c4132e17b7061f832fc5fc20a0f7c38833ada56216aee8f8c5a5c2d920b135d6887a85cde2aef10f8a822542f3e612504fb6bbc78ce217ed7b508247410220bf73e35952ebcde316c90f64825fc167e0b770b87836fc3dbe09ff06bbaf9c4ecbe3bd57c3885b84183a088311e28336c13b60baf2948937543dd60deb056d8376c77d21733055982d1c12f60d4705b985bcc139616ab040582aac12b617296f3885da414fe0ba919249aba3a1e3bad10fa787f7c2efe1fe16a20603c6186a0cb579b86fdc7f0e216aeefb8c30d4102a0c155d68bb6049882bb30fbb8c5e0c1002091d51a8a5d4545a2ad510559825241c920d7905bc8256c1182092165a882e03e6e30c35046283314158a16c50f9a8233c12be1f4f0fef830043d92097f40b887e04142217110f888259c1cae16e705f38279d22e2d1713e43820442e326479669885cb4116216bb1f888b893a2e387b1044b645c63f6a7c8706abbb604112d8171dd6887a857761be71e698a6cc3bce316c9061a9c02c156a5a750fee8237419d249e104248215500021f70e338c5a5c2d920c356638831e42d8a9c71499887f2416ae1fe52eb385bcc13e617330559825ac3dd60ceb0b8d8fd24a9959c71858b85cdc147e8dd0e638e51c4162e) (ReplayFast.packedGroup 0 0x1abe))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 103 ||| neg 106 ||| neg 107 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 103 ||| neg 106 ||| neg 107 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 27, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 3 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 51 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 63 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 103 ||| neg 106 ||| neg 107 ||| pos 124)) (b39 : f 39 = false) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = true) (b107 : f 107 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [78, 86, 97, 106, 113, 128, 145, 193, 206, 213, 215, 248] := by
    by_contra hno
    have : (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 103 ||| neg 106 ||| neg 107 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 78 : Nat) ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 213 ||| 2 ^ 215 ||| 2 ^ 248).testBit k = false
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h78, h86, h97, h106, h113, h128, h145, h193, h206, h213, h215, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b39 b43 b48 b53 b56 b64 b72 b96 b103 b106 b107 b124
