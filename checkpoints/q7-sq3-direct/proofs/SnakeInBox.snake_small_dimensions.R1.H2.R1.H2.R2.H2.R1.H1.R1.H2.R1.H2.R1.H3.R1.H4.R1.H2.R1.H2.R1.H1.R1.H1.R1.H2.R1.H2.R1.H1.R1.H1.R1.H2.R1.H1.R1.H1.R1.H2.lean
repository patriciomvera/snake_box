import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275109379))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 1275125763) (leaf 2348867587)))) (.fork (.fork (.fork (leaf 4496351235) (leaf 2348965891)) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (leaf 37933755179011))) (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))))) (.fork (.fork (.fork (leaf 37935634227203) (leaf 81923079708803)) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))))) (.fork (.fork (.fork (leaf 79187223900077411688054791) (leaf 83022725570691)) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623)))))) (.fork (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (.fork (leaf 40134925950983) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 79790579942186610048679940) (leaf 79791760533807327459983364))) (.fork (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404)) (.fork (leaf 79791760605869320014209030) (.fork (leaf 79791760605869320014209028) (leaf 84122371432583)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 110511187370119) (leaf 110512261111943))) (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 110511187370117) (leaf 110512261111941))))) (.fork (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (leaf 110512261243017))) (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 41233498071043) (leaf 85221614641283)))))) (.fork (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (leaf 1155085))) (.fork (.fork (leaf 15944059559941) (leaf 24740152582149)) (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709))))) (.fork (.fork (.fork (leaf 42333143932933) (leaf 42334217805837)) (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676))) (.fork (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 1171471) (leaf 17043571204103))) (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 43432789794823))))) (.fork (.fork (.fork (leaf 43433863536647) (leaf 43433863667727)) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950))) (.fork (.fork (leaf 81605370723237347941498886) (leaf 87420906365063)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759)))))) (.fork (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 113810124955783) (leaf 113811198828687))) (.fork (.fork (leaf 120295719893927177397289094) (leaf 1187857)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))))) (.fork (.fork (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916))) (.fork (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 45631544647683))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 116008879808643) (leaf 1220629))) (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46731190509573))))) (.fork (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 83417800140907063963435012) (leaf 86321931657349))) (.fork (.fork (leaf 99516339658901) (leaf 99516071190661)) (.fork (leaf 99516339626117) (.fork (leaf 122109330011296305306026116) (leaf 122109330011298504329281668)))))) (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (leaf 84023517546404981246148614))) (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))))) (.fork (.fork (.fork (leaf 118209782161559) (leaf 100615985488007)) (.fork (leaf 118208171532423) (leaf 118209782210711))) (.fork (.fork (leaf 1253401) (leaf 13745439023113)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))))))) (.fork (.fork (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 119307280507029) (leaf 123317222723171364021371016))) (.fork (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))))) (.fork (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 3959660571) (leaf 2080595987))) (.fork (.fork (leaf 2080595979) (leaf 3959676955)) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819)))))) (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361555) (leaf 10537361547))) (.fork (.fork (leaf 12550643867) (leaf 14698127515)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))))) (.fork (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 33537051025421) (leaf 51129237069837))) (.fork (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)) (.fork (leaf 86322065875085) (.fork (leaf 121506572230805) (leaf 103914386186381)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 17044242358287) (leaf 52228882915351))) (.fork (.fork (leaf 34636696870927) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247))))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (leaf 53330676293663))) (.fork (.fork (leaf 53330676293661) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 106113677910169) (leaf 106113677910161)))))) (.fork (.fork (.fork (.fork (leaf 106113677893785) (leaf 106113677893777)) (.fork (leaf 106113677861009) (leaf 1335331))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (leaf 29140078370853))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181))))) (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125905692565637) (leaf 125906229436549))) (.fork (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))))) (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (.fork (leaf 30239724199943) (leaf 56628003266567)) (.fork (leaf 56628540137479) (.fork (leaf 88859811084653856798556166) (leaf 88859811120685952352403462))))) (.fork (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (leaf 100616656707719))) (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 100617059360903) (.fork (leaf 127005338427527) (leaf 127550160291364786691915910)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1384489) (leaf 22542605918217)) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 101716168335525) (leaf 128104447402149))))) (.fork (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))) (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))))) (.fork (.fork (.fork (.fork (leaf 59927477723173) (leaf 59926403915789)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307602444)) (.fork (leaf 95119232770189) (.fork (leaf 129361999467265690067828876) (leaf 129363770354696766184784012))))) (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964)) (.fork (leaf 129363770408741611181998220) (leaf 1433647))) (.fork (.fork (leaf 61026049810471) (leaf 61027123585067)) (.fork (leaf 61027123585063) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (leaf 96218744414351))) (.fork (.fork (leaf 131404458746027) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))))) (.fork (.fork (.fork (leaf 1450033) (leaf 62126769446959)) (.fork (leaf 62126769446957) (leaf 62126769446953))) (.fork (.fork (leaf 62126769446929) (leaf 106114751783085)) (.fork (leaf 106114751783081) (.fork (leaf 106114751783057) (leaf 106114751766697)))))) (.fork (.fork (.fork (.fork (leaf 106114751766673) (leaf 106114751733905)) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (.fork (leaf 1482805) (leaf 29140480991253)) (.fork (leaf 64324987412517) (.fork (leaf 31339638464533) (leaf 93089501971846011145191444))))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676)) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))) (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452)) (.fork (leaf 65424767508503) (.fork (leaf 34638307680279) (leaf 65425170161687)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334))) (.fork (.fork (leaf 93696104730988573316399126) (leaf 105015642841239)) (.fork (leaf 135801968418983) (.fork (leaf 132384387839312852956790934) (leaf 1515577))))) (.fork (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 35737953558553) (leaf 35737953542185))) (.fork (.fork (leaf 35737953542169) (leaf 35737953443865)) (.fork (leaf 94300641405253634983526424) (.fork (leaf 106115288719529) (leaf 106115288719513)))))) (.fork (.fork (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 106115288604825) (leaf 1531963))) (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))))) (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (leaf 1548349))) (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 1564735))))) (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))))) (.fork (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (leaf 192))) (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 4362575929))))) (.fork (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 4362543153) (leaf 4362543137))) (.fork (.fork (leaf 4362477601) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575585))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (leaf 17248559293))) (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559265))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 54430456635395)) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893)))))) (.fork (.fork (.fork (.fork (leaf 46734412161093) (leaf 42336097181701)) (.fork (leaf 55531042054213) (leaf 46734143692805))) (.fork (.fork (leaf 55530236715013) (leaf 55531042086981)) (.fork (leaf 46734412128261) (.fork (leaf 97926681079912863791333380) (leaf 125907840344261))))) (.fork (.fork (.fork (leaf 112713432342661) (leaf 125907571875973)) (.fork (leaf 125907840311429) (leaf 136617030286623793684693124))) (.fork (.fork (leaf 136617030286625992707948676) (leaf 1630279)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630151012359))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98531217821735768226848834) (leaf 98531217821732469624815622)) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559))) (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))))) (.fork (.fork (.fork (leaf 118211393151111) (leaf 1646665)) (.fork (leaf 57730333745223) (leaf 57730333745221))) (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))))) (.fork (.fork (.fork (.fork (leaf 128106595147973) (leaf 119311039013063)) (.fork (leaf 128107132035271) (leaf 119311039013061))) (.fork (.fork (leaf 128107668971721) (leaf 137825513366366805143617672)) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544))))) (.fork (.fork (.fork (leaf 137826103698209809360257160) (leaf 50033081294923)) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498))) (.fork (.fork (leaf 138430640403998419151503498) (leaf 138430640403999518663131274)) (.fork (leaf 1679437) (.fork (leaf 59929625469003) (leaf 51132458688525)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625468997) (leaf 59928551661581)) (.fork (leaf 59929625468941) (leaf 100344827939109294114947140))) (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 121509793849541))))) (.fork (.fork (.fork (leaf 121510062301381) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989293708))) (.fork (.fork (leaf 1695823) (leaf 61029271330891)) (.fork (leaf 52232104534031) (.fork (leaf 61028197556239) (leaf 61029271330887)))))) (.fork (.fork (.fork (.fork (leaf 61029271330831) (leaf 100949364644900102929465414)) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))) (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)) (.fork (leaf 131405666967751) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))))) (.fork (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803828366)) (.fork (leaf 139639713815581685712470158) (leaf 1712209))) (.fork (.fork (leaf 62128917192783) (leaf 62128917192781)) (.fork (leaf 62128917192777) (.fork (leaf 62128917192721) (leaf 114912858317001))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114912858316945) (leaf 114912858284177)) (.fork (leaf 114912724066449) (leaf 140244250521373594172883144))) (.fork (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)) (.fork (leaf 51132995625029) (.fork (leaf 64327403610181) (leaf 48933972254741))))) (.fork (.fork (.fork (leaf 64327403610133) (leaf 64327672045637)) (.fork (leaf 51132995510293) (leaf 102762974726248130400632900))) (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)))))) (.fork (.fork (.fork (.fork (leaf 122610110881943) (leaf 119311441649815)) (.fork (leaf 135804653068487) (leaf 135804116066455))) (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))))) (.fork (.fork (.fork (leaf 1777753) (leaf 53332287332425)) (.fork (leaf 53332287332377) (leaf 53332287234073))) (.fork (.fork (leaf 119311441666201) (leaf 1794139)) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 53332555767885)) (.fork (leaf 68725987057749) (leaf 53332555767837))) (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (leaf 139103053652125)))) (.fork (.fork (.fork (leaf 143871470702081848601379020) (leaf 1826911)) (.fork (leaf 69825498701903) (leaf 53332689936415))) (.fork (.fork (leaf 69825498701855) (leaf 105785658223678075989245982)) (.fork (leaf 140202699579599) (.fork (leaf 122609976598687) (leaf 140202699579551)))))) (.fork (.fork (.fork (.fork (leaf 140202699514015) (leaf 1843297)) (.fork (leaf 53332690051161) (leaf 53332690051153))) (.fork (.fork (leaf 53332690018385) (leaf 53332555735073)) (.fork (leaf 106390194929471084095537232) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))))) (.fork (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 98) (leaf 226))) (.fork (.fork (leaf 6913040483) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 7718363235) (leaf 6913024067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6913024035) (leaf 876496006111077417330701516834)) (.fork (leaf 15772459235) (leaf 16309330147))) (.fork (.fork (leaf 15369789635) (leaf 16309346531)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))))) (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 57731139264549) (leaf 64328745918563))) (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))))) (.fork (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 128108474425541) (leaf 128108474425509))) (.fork (.fork (leaf 125909316706469) (leaf 1892455)) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311))))) (.fork (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (leaf 61029808365607))) (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (leaf 135805190037671))) (.fork (.fork (leaf 1908841) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 62129454227529) (leaf 62129454227497))))) (.fork (.fork (.fork (leaf 62129453998121) (leaf 108807751456828358694338600)) (.fork (leaf 128108608430249) (leaf 128108474212521))) (.fork (.fork (leaf 147498100659037338362216616) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))))) (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 68727060930661)) (.fork (leaf 62129722662989) (leaf 62129722662957))) (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 110016824868412175078228012) (leaf 130307497500845))))) (.fork (.fork (.fork (leaf 139104127393965) (leaf 148707174052606756505026732)) (.fork (leaf 1957999) (leaf 69826572574823))) (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)) (.fork (leaf 131407143362735) (leaf 140203773255855))) (.fork (.fork (leaf 149311710749391465442230478) (leaf 149311710749391465442230446)) (.fork (leaf 149311194236051052899713198) (.fork (leaf 1974385) (leaf 62129856946281))))) (.fork (.fork (.fork (leaf 62129856913457) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))) (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 67627817787491) (.fork (leaf 67627683438675) (leaf 138005287166179)))))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 68727329300565)) (.fork (leaf 68727329169461) (leaf 64328208916533))) (.fork (.fork (leaf 112434676557187077582389300) (leaf 139104664461493)) (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519461942) (leaf 140204310323415))))) (.fork (.fork (.fork (leaf 140204310192311) (leaf 135805189939383)) (.fork (leaf 151729562424653919393988790) (leaf 122))) (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833403))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 935920755438411884356153589818) (leaf 1252872095844639916863203786938))) (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261))))) (.fork (.fork (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)) (.fork (leaf 141304224768221) (leaf 139105067245789))) (.fork (.fork (leaf 139105067180253) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243663455)))))) (.fork (.fork (.fork (.fork (leaf 69827243663423) (leaf 69827243532351)) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))) (.fork (.fork (leaf 140204578889951) (leaf 154147487882384119948886206)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))) (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (leaf 4309251))) (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4210951) (leaf 4260103))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 4276489)) (.fork (leaf 4227341) (leaf 4243725))) (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 4227345) (.fork (leaf 4292881) (leaf 4309265))))) (.fork (.fork (.fork (leaf 4342033) (leaf 4243733)) (.fork (leaf 4210967) (leaf 4227353))) (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4210971) (leaf 4243739)))))) (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (leaf 4227357))) (.fork (.fork (leaf 4243741) (leaf 4210975)) (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4227365))))) (.fork (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4260135) (leaf 4227369))) (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4210987) (leaf 4292907)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (leaf 4210991))) (.fork (.fork (leaf 4260143) (leaf 4292911)) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (leaf 4210999)) (.fork (leaf 4260151) (leaf 4227385))) (.fork (.fork (leaf 4276537) (leaf 4227389)) (.fork (leaf 4243773) (.fork (leaf 4292925) (leaf 4211007)))))) (.fork (.fork (.fork (.fork (leaf 4260159) (leaf 4292927)) (.fork (leaf 4227393) (leaf 4260161))) (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (.fork (leaf 4227397) (leaf 4243781))))) (.fork (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4227401) (leaf 4276553))) (.fork (.fork (leaf 4309321) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4309325) (leaf 4211023))) (.fork (.fork (leaf 4260175) (leaf 4309327)) (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4325715))))) (.fork (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4276565) (leaf 4211039))) (.fork (.fork (leaf 4260191) (leaf 4292959)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))))) (.fork (.fork (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4211043) (leaf 4243811))) (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227433))))) (.fork (.fork (.fork (leaf 4260201) (leaf 4276585)) (.fork (leaf 4227437) (leaf 4243821))) (.fork (.fork (leaf 4292973) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4227441) (leaf 4260209)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4358513) (leaf 4227445))) (.fork (.fork (leaf 4243829) (leaf 4211063)) (.fork (leaf 4260215) (.fork (leaf 4211067) (leaf 4243835))))) (.fork (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (leaf 4227453))) (.fork (.fork (leaf 4243837) (leaf 4325757)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4325759)))))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (leaf 4465183))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))))) (.fork (.fork (.fork (leaf 4563499) (leaf 4440453)) (.fork (leaf 4407687) (leaf 4473223))) (.fork (.fork (leaf 4456847) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4424089) (leaf 4456857))) (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))) (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4440477) (leaf 4407711))) (.fork (.fork (leaf 4456863) (leaf 4489631)) (.fork (leaf 4522399) (.fork (leaf 4424101) (leaf 4440485)))))) (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 4424105)) (.fork (leaf 4456873) (leaf 4473257))) (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027))))) (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4555181) (leaf 4407727))) (.fork (.fork (leaf 4456879) (leaf 4440501)) (.fork (leaf 4407735) (.fork (leaf 4522433) (leaf 4424133)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440517) (leaf 4424137)) (.fork (leaf 4456905) (leaf 4473289))) (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4407755) (.fork (leaf 4440523) (leaf 4424141))))) (.fork (.fork (.fork (leaf 4440525) (leaf 4538829)) (.fork (leaf 4407759) (leaf 4456911))) (.fork (.fork (leaf 4506063) (leaf 4489681)) (.fork (leaf 4407763) (.fork (leaf 4522451) (leaf 4407767)))))) (.fork (.fork (.fork (.fork (leaf 4456919) (leaf 4473303)) (.fork (leaf 4440541) (leaf 4407779))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4424169) (leaf 4473321))))) (.fork (.fork (.fork (leaf 4555241) (leaf 4440557)) (.fork (leaf 4407791) (leaf 4407799))) (.fork (.fork (leaf 4473335) (leaf 4407803)) (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4407807))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456959) (leaf 1204235)) (.fork (leaf 1138707) (leaf 10200743947))) (.fork (.fork (leaf 10201686040) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))))) (.fork (.fork (.fork (leaf 11275427880) (leaf 11543863340)) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1597451)))))) (.fork (.fork (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (leaf 13422911560))) (.fork (.fork (leaf 13691347020) (leaf 13825064971)) (.fork (leaf 13825564750) (.fork (leaf 745483) (leaf 1794059))))) (.fork (.fork (.fork (leaf 1138779) (leaf 1925259)) (.fork (leaf 942091) (leaf 1138803))) (.fork (.fork (leaf 1990795) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335315) (leaf 1335443)) (.fork (leaf 11274616851) (leaf 11275493416))) (.fork (.fork (leaf 11543928876) (leaf 11678146606)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 548883))))) (.fork (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (leaf 13691412556))) (.fork (.fork (leaf 13825630286) (leaf 745491)) (.fork (leaf 1794067) (.fork (leaf 942099) (leaf 16643981331)))))) (.fork (.fork (.fork (.fork (leaf 16644202616) (leaf 10200834072)) (.fork (leaf 10939990040) (leaf 92369177608216))) (.fork (.fork (leaf 94568200896536) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))))) (.fork (.fork (.fork (leaf 109961363914776) (leaf 112160387203096)) (.fork (leaf 113259898847256) (leaf 10201292824))) (.fork (.fork (leaf 14698086424) (leaf 10201489432)) (.fork (leaf 136349643374616) (.fork (leaf 11274616867) (leaf 11275624488))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11544059948) (leaf 11678277678)) (.fork (leaf 12215148598) (leaf 483363))) (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1335363) (leaf 13422362659))))) (.fork (.fork (.fork (leaf 13423108168) (leaf 13691543628)) (.fork (leaf 13825761358) (leaf 745507))) (.fork (.fork (leaf 1794083) (leaf 1335387)) (.fork (leaf 1794211) (.fork (leaf 942115) (leaf 1335411)))))) (.fork (.fork (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 94569274638376) (leaf 95668786282536))) (.fork (.fork (leaf 11274772520) (leaf 12550733864)) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616))))) (.fork (.fork (.fork (leaf 112161460944936) (leaf 113260972589096)) (.fork (leaf 11275034664) (leaf 14698217512))) (.fork (.fork (leaf 15771959336) (leaf 11275231272)) (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 95669054717996)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550766636) (leaf 13087637548)) (.fork (leaf 109962706092076) (leaf 112161729380396))) (.fork (.fork (leaf 113261241024556) (leaf 16308863020)) (.fork (leaf 136350985551916) (.fork (leaf 98967723868206) (leaf 12550783022))))) (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 112161863598126) (leaf 113261375242286))) (.fork (.fork (leaf 15772008494) (leaf 16308879406)) (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12550832180)))))) (.fork (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 113261777895476) (leaf 16308928564))) (.fork (.fork (leaf 136351522422836) (leaf 109963377180726)) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1531971))))) (.fork (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (leaf 13691740236))) (.fork (.fork (leaf 13825957966) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 1925179) (leaf 942139))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13691805772) (.fork (leaf 13826023502) (leaf 745539))))) (.fork (.fork (.fork (leaf 1794115) (leaf 1794243)) (.fork (leaf 1925315) (leaf 1990851))) (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 112163608428616) (.fork (leaf 113263120072776) (leaf 13422518344)))))) (.fork (.fork (.fork (.fork (leaf 14698479688) (leaf 13422714952)) (.fork (leaf 136352864600136) (leaf 113263388508236))) (.fork (.fork (leaf 14698512460) (leaf 15772254284)) (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 14698528846))))) (.fork (.fork (.fork (leaf 15772270670) (leaf 16309141582)) (.fork (leaf 136353267253326) (leaf 1794163))) (.fork (.fork (leaf 16643981403) (leaf 16644792440)) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xfc607b103bf01fb41ffc406c2028102090ffa079080a93f941ff381ec080ea8eee03c683f3c1fbe90e943cdaf9341bbebf010f75094f6038225780ec685fa7f6b07ec03f103c7c49b0fa7a0f203e34442f1018d0a5005290295014ac0af8fe120f6007ec03fe01f880ffa0f1f03be901507dfe3e9e42fc011240890211a13630f7e82ee017740ff4c04f1fdd057c7f7f05cc02f0100dd151e057b03fe01f880fd8077d07ff01ec00ffc404042a683ffdf8041ff87c688f1f07ff81e7910bc3f00422489e403f94ff987c68885e1fff2112808921bca422081c410e248714438881c4c0e2a071d039c01cb00e60073c0727839b825c807e203fe01fb00efa24d807ff03c7c0f3c8f7e43d80fedc0ae687fe1da321a680da80700200681f3914bd00020ae687fe028d8287862383feb028321f1909b4053002308ffc90ac428ba4152050e7fa307fc03f60ffe108900ffe1cecbf4f87ff03c7c0efa07b003f10f5707bf41ff8088c1bca422081c410e22071d62cd3e3e188e014197f8e14160bbcfe56099604cc026681ff00fc40ffe04a7af8d110bc079e4224811200efa0f1f0258235791a5c06bb14298fbfd0bbc1fca0ae687fe13c92297808e2125f460f015c0724e849b62bb061a5f1f813747c94062142bea18ec0a2019aa0a5005290295014ac0f62077e1f1a22179fc2417e87c7a49ea0efa094f5fcea14000a563fa01f4e212ac1dfc854d19d921aad0d5a8d2e034d01bac0de40e0e06ef81c0024f4c35a0ee00f0f03f43e599fcca1dc00fd03e500f6d3f9743b13e9d9f4d01e09f37416a5fc6c13340af8076303c881e540f3607927dff3f8843d583f3c41b83f020f3705f903f101ec00fd8f93a7e8685a902ef0fdd07ed284d303b281e000f4a0f4e03d683d7c1e7ebe974224017ec3c94154c0edc0f0e03d203ebc0fbc07e103daafa5d089005fb0f2d3f4d42240fd707ec887fb7ea53f5242fe83bbc0f1c07ac03ee81fa07ea61e720898076203b303b780ee0077803bd81d910bf6fa5e0bf6fa1a73b207fc07ff01f880f60f9420f6c0f3e03c103b3c0f74076803de81eec0f6805f97caf273a1f9103db80f6c0f3e079f81ed40f040ecf03dd03dbd0f6687b243b401e0c0f7607b4108e2112437948710438a21c440e2a071d072784b900bf43e8642ee017740f72a0a90f7104014225059242ac28440022285754313c077207ef81f680ee607d903f801e240f848f4f040f21c410e288711038a81c741c9e12e41f83817e9f2d417700bba16a507ef2768c3f7417edf4041a69538cfa987bf41001099404cb0266013340af63ef043b803c3c1f5e0405020403cb97c68885e21cb04a842b9a19f17d4abed142ac015681e1c12a546af21ac10d64be4c069701a680d3c07c046ff01bd00e140530093d0502463f616a255b881f710fb6865a07c7a11c53054100509508573478f84a951abc86b043592f9301a5c069a034f01aec1bfc0699037a01c2824f414090b51219b556e2065a03280a9d910bc1db81f1a2227c08a0045103b9a1dad0eec87694296848fd0e3a871e438881c4c0e76073929df390c723707e31f4f8fa8540e8fa620ec8211b7c6905f97c9d07e31f4d01df80ffaf95e0efc07fd7ca1077e7c6905280294814a80a5607b11f3c0fa3c0efcf96e10bc3e7e1f4321da10ec8844a147521dcd0cd0fa027cdcbe7f5475219a07d00044a7cb505a96d91079c7ca107b543cb2112851d487da433436c8824e0f9910b5236c843220b1547cda3e5b563f011200f76f95e0802840e03bc81df00ed0876b43b4a112030f2b20a08028573503a0f96d081c077c03b9a1da109a4ce9a0fc6f8d20fe03e5003f60f9387ca8852b1efd3e3347bf21fc90892ef627c66844a725f05a9724b044a7c6906b0553992a282fd09de8768c869a035801b440dda07081e750f8ed7c6af8c60a9ac53e0bf406f5586c210284a7a19ed79d40c2e4348813182b7415a8edfc1ff475da07fc7c5d04cd1da3249b461741f880f6007ec07ff03c7c0efa07ed03ff03ffc0f200f7e42958f71d099404cd026702bb80af2057b0952a1e791abc8d5f435821ac50d648d2e034c01a680d38069e035001aec0d820d8f06d701ba01bfc06ca034c836381b9c06f4036001c282f0e31fb07f72f7e90bc43df6188187fa83f92177868ce85f855ed05a90200215cd0c34861b5ecb01f597bbc3150188821f3909e404f1052f048fd0c42840b513d01c75189c081f0388818990b48ebce61e824d75eea8140d7b9a89be030a81808640c19b60800861a42808108409e4043b4310a1045b79cc4090a069bf5029b014d4768e5c4a0ae6bd8d4547885a40a961dac43cf21f517b5486440bc3a19203b5c86f2469701bb87b5a0fee42ee87ec44b5807fa4269017846400848c4429057342f101349900cf6490b7c04751ece217e07b3e07fa42ee0b6dc612c27a30fe505e01ecb0c3d83f94f6550bb605dc02ef01fe90fe485a3769b2cf1587407ec5bed43fb90bba3d8016d489e8ddfacf2b07ae60fee42ee8f6007b082b7018b3889ed922c5e1d0de48d2e037718e49ebaa5e1d0de486f4437aa34b80d34069e035301ac00d3a798e4d96ada9270305be1eae216a408ea3d4e03fd217707aa085f8126c215cd093804d218402f5692f0eab06437a24be00d340c2f435801c21e7541fc93b5cc3da0b523080432205e1d560c86f2469701b480afa855c789520690bc3b7e482e6017807a7a97874ed721bc90de886f5469701a680d3c06ab035801a747a7cbc9c49b12745793b0573587b01fc97938079e526c0ed190d3406b006bf81b141b3c06d406ef81c20185c86001e84a2bfc161c12e44393239390e5087110389838b80e3a073c07378f45c0f8c850c0230811e908c404710b7c87ce850f8143879d4057d588e0c53c0f9c84710527285750cb404ee13a221440281c253d0cf6bcea02beac3380ab604bc0341212c10d1a04c11e7e2287de74415cd0cf887c642b0a11840a603af5429a0e79d0e3a871e438881c4c0eba07210341a24790cb0d112129eb1d30cf73cd11e728c53c3e74253d09508573452f0c27162c8071d428701c44629687260277012d9247884c1055f012c10d60a4d8034d3b468200a253d0ae6896e023009dd8629e24d813bd015f50f9cbb4646172157014bc309c434d018000fa8a77c038ea1c790d4a06b006b701c440e2604b04395049c9091c081e441f011b062b207d6456f103d83048f07c78d485db02ee017740bbc0bbe030a0184c0ff48fee43f92f2007936079e42d1bb7b84a7aed190d3406b0036a01bb40df807000258218690cf6860d509a819f40d22066a42beac470090a0abe0657218ac0c5a062c05efa641538141ba2129e86440bc3a1bc90de686f4437aa34b80d30069a034f01aac0da406ee037601ac00d3a04b044b7088513f6293914257094f5e1d03fb9789286440bc3a19203b5c86f2437a234b80d3406d2038581ac00e1004b05e2b88ae03cf415cd0cf6849c0fd88134855f28abe02bea1a440d04a90e1537a19c858ae82866db8adbb1365ac3d80fe4bc420fd8b08089c0a1a591a5eadb7069701a601bfc06ec44e73c311b6e299d05b522dbb1365ac59c5ba613816447094f432205e1d0c8c0c8f0ed721bc90de88d2e034d01bb80d6031fd52d6012c10bf007fa44b7221484a7a13040952060c03058130c098a04c603fd2ef5877e80fee5dfda5e1d0c8c0c8f037921bd10dea9d56469701a680d3c0654030201a880d4c06d206df81b780d3a1b6b02bea16ec157e1a15341136dc56d48b6ec4d96b16709c087ec5920416f877d005e01df60b6ec61ec1fb1184687f28ed72168c76f624d877bd3be34bc3a5d880de4931677bf26cb49c0a1a5927c00d2e5b57178743230323c3f789d56455fb32583cf2c3716ce415cd0c34867b42ed817740bbc0bbe030a0184c1fdc87f242d18eda50d083b7b03cf2c4704eec057d455f8343c0abc068603e321f510a6038cf13be0ee9d1a5c069606af01b980de4139113a2a17902f0e05064282a1ab14e88863b034c018850dd20c5f0bd704014254218690c3686ab06d701ba0094093914697a1a6d0d3a8698034e01a780dfc0dcf037a817902f0e05eb53a222c7c736a865a02db21870189c12164330231fc0a3633c01d7aa94b062c8071d425b228780e22315743a5013a0769c207a0ae6849c0269017f0769a3b2e43eb21660768abb1f42c2029780a60092f03e721f195b8e864475dd0573433da1a09270c87084385234b80d34069e035581ba00d320dce035909d140bc81fb103cf21348765c8b1f02cc017b1768a935e424181610977c23792be415cd09a405fc024c0ecb90b30ec7e718a186a0d329cbe08028573430da19f12052a77c185321c75103c8a9f0388816a011bc092f03a703a7c0eb6293142f2893f10bea8643034a067a8200a15cd3c5aaa9443a0a1d110b0807110717070d45fa2871003928ec3549ea253a08028573430daec0c103c85a5046f0ec210e22071a03a98ec350b0830d55c678e4a80b6a86320c4d04a64392a38b80e883afe16df0573438e81c8820528584094d0573438829df10e220584248f0401430da16d50c6405980313220790c8208de24b90573429831558200a186d0e20071a03a9a515986fb185828001e40738285280294814a80a58057c02bb015e8750085db02ee017740bbc3a9703e321fc90ae6861b433e2eaf4756e07cd03e521f2d74ec390742308a0c02482b16402c302bf80b00071d438f228780e22071303ae83afc0e720a2e428c213940cb02de90c4d061b433e219340c9c0c9e09e487f587ff815cd74ec2eea1c83ac65c15fc07fa47f7211c4222e85a31c7c0a0c04ef8071d42db21c440802ba9e4206016600b3216584c6dadff8200a186d103cac96427c81988370814260802861b433e216300b1c07c143e423f390fcc87e5423881184737c847a438ea1c790e220713039301d2025c805ca434634f787ff01fb473c485a91d3a21f390f8c8fff126c21ff9d09415cd0b0ace3a0ae687b003f601f881e3e07fc03be81ff81ffe07c643e72e8480f3cba3542c282bf80aa00a9e03ea21f59274e090e1d2581fe90bc20471091fa1c750e221ef4049fa12850800849002100102d0b4630d4440f8a4c5117e442a129eb32b14152c2a50ddc8ddf469701a681abc06b503568e8f5092422130961040044a7a24fd082204840205a12c1107ec986671c338219d603fb90ff499244377237791bbe8d2e034c01a681abc06b5037301ba40d4206ad04a7a1804505485e41109812c10c1639b31d0c017b10b2ce3be0800894f4210020fc127e898e3dcb057342a90134873d6b38d1d02a44694e5885b403ab2283c0e30101d675b1feb0db9a1cc50e648711038981c400e34073b038c8b6e90b6605b11cfb21390881c1005103c84f90237010b922f684784c3a845250928052430e7116e089686dcd227c670a095084610920a1c75391e1c7a0ae6877d078f81ff073b0855203f601f88739cb92b0fe525cb03f60e7491f7c07e01ce539cf83ff03ffc7394e73a0fc407b003f921e794e70db220ae687b003f601fc90f8c87ce5b64213480c889efe726885a907ff39af8200a186d0b18058e03f321f0508c22fcc49bc85c982002104c59741001090c049d1700843c8200a12a10ae6861b43d801fb00fc40f1f03fe01df40fda07fe07ff8e431151e058402c2816000aa40550054f01e790fa887d64266817e8121c397342ed817700bba07fa47f728a7c5060277c1c67840a544e81785438ea1c790e220713039301d280e42072a072f8168c0b6c8598059782079123c0626446f013f40a12a76d526336dc4fb38a4806e3e38571cb2218080abc0672030ca6f410afa8dde453f01a60e07c18690cf6b9470c67218a0189e062a0335ae5411a5c0d5e035a81ae40d920e0e0341215a85244068e065f2d3684a7a1aac1b1e06ee049fa14e50c3084c302ae30c484a7a18690c6c393f469705e254e822fe6727b094f51c9393c985c04b084a7a19ed1abc0e0e038704e180960b76a0d050ffe03fe01f880f6007ec723707f242ef01fb0724a1fca0bf61e7a0c3686410320042e82b9a15c0f1b4db210c8a0c8e0de9a1bc90de88d2e034d01bb80d60db5a723007f242ef36d783f9217780c8a0c8e0de9a1bc90de88d2e034d01bb80d6005f96dad05a91c612176c0bb805dd720d319771d338fd488d29cb80eaa87150727815cd0a6212e4632f05734298811281fdcb8f10ff507314399a1c440e2a07100393038f9bb24100571c0186e0800840b434b234b80d4006ab379b0401430da112871c6b8c91c7007c383e225d402e965bb65060277c114f8e3650a148598059792088200a186d5060277c114f8142d719e05b642d201694af0c15cd0e86a220438a813441c7cc0b62ea0174b0b4face39c624317c597411f508e05bca6dbe370c1c13216f8710885f8126c212700896040142b9a3c7c713e2b701130a99d0610805a303e32297c2e9637110dd282db9386a3804438821c440e440731073f825390a16841c0272859c9c4c2c7f94b588656032a0e24554d055920ae687fa42d1814c4440a85e102689347830da19580ca407c64c6725d2c0c6a1ba50e1a81899700884e50ad5871082b9a19ed57508f1f1c2b8e1b03d900601030ca1bb91a5c0e0e038701a0970b21fb103cf2112c0f9cb387029701f59443a2a6e0ff5061a433da19f40c0806540b6e01865428e31fe0377237791a5c0698036e81bc80dc005bb0310a18a42e1ca9a1197ca0da3d9006010dd524e9c0ddc8dde5693034b80d300d5e035a81b740dcc06f2070701c380d4606e0037481c307080848602cb124282002253d0c34867b4205ae0b80d04a922145b812c10ada04911bb5026390c4288cf0627818a5af1c18690ca821470310ad1150c520560055f9bc7878f8ddc85b7637e242e60b6dc6fc885f81c0e2112d26c4dff8256424d85c0b26e954f501f1a0950912d0e1a81f192e963804438821c490e220713039101cc40e3804a64db981258125e047430f5040142542b6bd0e688e2e03929c2a82002253d254437da57ed27af91bfc8dff4381234b80d30069e06bf01bc80d8406a81bf321154082404764467011980a1a2008096113d74a0b971199f32a9ad7ed4df516f84044a1bed2a965670686a0520506a18254215cd641cafcd4258825b9903ccf990bf0079e4225815cd0f8c8fee43fd2297c2e96209d4dd281d050e8a9c35038881c600e20b6c23d7cad9e095104f80268c085e04a7a15cd3f62079e5bcaa180c0960b7a407f721fe90f9ca09d59c3814b80e82874543eb21c440e30315a038801d4c0e6a277e0fa904004958a15ac08ca0dfe438127b211a5c069e030901ad40d50098e423b2108098d430bd0c12378147f721fe96ed28568104eace05092c092f0dcd81d050e8887d44388838b8384607260392a2e587f721fe90f9c8bbf02d1882756702892f184601d050e8a8711038c01c400e6a6ee66eca849c022587ec40ae692b202690c2b87f7415b500a43fb90ff487d6424c33819bb1879e8972309d8fb3817e8279013a71b8d0dc7c516e094f42b9a11280a62373c599584e750ddc8dde469701a601abc0d7e036301b740dc606f2038701ad00d8406c80258216e80c16207202868dcf4671a12e407f72803c3e7480a1031cdcbc0c32860207f721fe90bc41fe213be0a0c0453e07c64ddc8a7b43e74253d0ddc8d2e06af012c11fdc87fa5864817883fc4277c141808a7c0f8ca77e10b3afe6836921b591a5c069e037893c384a7a19ed429e2d2609bb84f280c30a8ea4f6ba11883a0a1d150e22071803882db182650132c099804cd02bc811286de48f1f03cf2dbd93f62057342988a9b822dc07fa4df0a333c0cac176003e326dcc3e747ec41fdc92b2615d06730a730f1f04a7a12c163f616a246af21ac10d6492a2069701a680d3c12b206ff01bd00e14066d4a0489814fefc19104e5c36d903cf23c7c099ab6ee09381fb166f905f96d91094f5b68a132c0998077d6d930619430c2180c0c041d56430601df4129e8f1f096135ff4547815e80af60575057781df41e3e365203fe0da0510bc07e20200218690cf6adbb1b442c3a0254413e009a3018650c30afd3030007b200cda866c4f538d1c42562065006870347c3d38863a031d8cf5c0d0485ac47072383d0e108b1f0209834b80d30069a0205a1b2c0d940d8e041f010800bd405e619bca13045892854803c80d03169341e4a67cc9ea755b8037f92d9686184697360c9b3e0add9129e861a5b3c067b84a7a18690cf6b6594256833fc6cd08dfe438021c051a5c069a034e01bac0de406db03780188516bcb3cc0c31061a43362d9740c3086ee46efa34b80d3406f2036d87bd8310c9c980c3486eb03791291833da4d180c329ec80336a343845dc9b46129e861a433da18706c6e22e40874818650c30b63843298d7f50cda8aae06ff237fd0e009eb0069701a600d3428df035181b080db6361a16bf07e256ed36164329819b51bfc8dff438021c051a5c0698034d01a700d2c0d5e036c01a8c0d8406db037808a9421d20619430c21f88129e861a57e98a37c455005ac462f816500a2a84bb08b7360b46ff21c051a5c069c0378043a40c32861843f10a37d9f3419b52daa360703f133e684a7a19ed0bfc0bff0874a37790d3006e93df907fc03f135f6830d2194c0cda914e43802317c0d34853a0c34b4674294014a40a54052b0296015f00aec05781ae3a18700fc60f7e5aeea12701e3e077d193035e282dd85c3822401e401e3e077e1adf352983cf21df41e3e35535ae5034b80ddc0dfe030cad7402da828ea5484227c833da19f46772b595437f2701913e4d54d1a5c06ee2795067b5a76219f40d08351c03be8d6716b66849c6b7b2a6b6b690602030ca1bb90de08d2e034e038380e020f1f66c5332b66c5079e42002253d0cf6b5ac5ad404e9d13e41001129e867b5ad0211f811fc33b2500326f410d5a865c06873371830d2ceed51d4865c3cad3588442f0d65c0f04358b6a210448106ea1001129eb58b447f012ac67649d534306a1aad1a5c1bae6776b55353d21c1e87bf21df80f2007e30200a15cd0c36b5731ab1226b809b007ae03d021ea50f4287aa5a912118408e2058212018a2e8200a15cd0c36858d02c701fa40fcc87c143e423f3969ee85e00230811c409a2047a48fa223c8254215cd6aa8899f026881ff4096c8726438881c740ff48fee43e72cf183e341ff5aa841a581abc227c67770573430da19f10ff487fe07ff83fb90f9c87c6541801780222e84710230894b00e3aa403038881cac0e76074a03ae83afc0d068571033181838592c8a4f42eca139009f4062646578934d0a34a7e342c1817cd64fc15cd09382c55026901fb46a440f1f6a4104015a80061b83fd23fb90ffa3316614d061a430205ac90c3286ee46efa34b80d3406f2036d818850c74a4260ae68f6e03b401e0c1e7e07b843c9ac7550f6687b950512118409a4047102f009504388426b8135e04d803d701e810f5287a143d5211c5873419f10fd207ea03f581f990f908fce59fcac2710cc61e2b0e3b34e943be83c7d930419ed690c34db46ff21c051a5c069c06af038380de00682430ca18610c18d21e0800861a433dad2643aac86824f2a838391c1e87084385219a51a5c0698034d01a780cb4065c031d01a800d560d6f06c781b680ddc06ca034c836380d64077d02d622d794e7e0619430c221780826060302f5017a40a72079003f18d2b4676427840f3d040044a7a15cd09382c570269010e967f204060210012c10a64054202608d2680efc07fa43fe8cc1d2f0ccdbc79fcd2511a5c06ee037d0ced430c418691abc06f20387018850cb6069259daa18300df6869806ef018650efa73720cf6b4731a3e019a5195c9e55437da34780d300dde0c31067b46ff21c051a5c069c070701bc00d048d1e0c31061a59e1867b830d219b50cd89ea7031c8cf99268c0653032a8b91c30c418691e3e3440430e016480efa34001a26ad1580cda865103298d16468a8cf9a561e19c10952b0af86ff2cfecf6444a951abc8d5f469701a600db406d951d91ed405afa1b691a5c0d5e037903838254ac9260c0450760802b1555155a1075269c1001129e861a59fd0cf5c0f20342d43008adc0521285901a0021859089a089e1723a17110c742fc20dc1077d02002253d0c34b3ff49a304a88481813e009528c2bc6782061956dd88b753d9006000301819b50cd892b1025829b450ca0063a0260821780b588b1f02c98102d107c07b103f181fb4680605734ab281fe91fdc877e03fea2ac82b9a14c414bc1ece63f6c91a640c1dd20336a6f9159cc6f8c952c18099f7c10050ae6861b42c6816380fcc87c143e423f390a5ac9320efa16cb0fda819b50caa33e5469703578254a2dbb679706ee169221859099612a546afa1ac10d648698034d01a780dd806f403852bb2830d219ed0db486db469701a680de40e0e0380018854b941a0a0b3c183659e22d6d479781e481dfeb5ae08e205e00230847a8347018e4eab476e1163415cd0cf88b0f057f87ff097249f144fc4a3aa0cf6867d068701980334c19ed0cfa0d1f2239040044a7a11f811fc093f1dfd0e2f6103123f4ff5a40750c96064a050791f78200a12a10ae6889f0228011440ef2076943b5a112808f0871d438f21c440e26073b03a981ce422341879457f016000a4a8a0e145d27a825c907264727a9ea00e22071513d10f7f82fe0112c66f82c5133e314b8080122742f15044b05df817f00b46292e572ba446923f26e961bfc2bb943362bf683d968e0f434c01bb109ac1a680e0019a608028573430da26b8135e04d903d121e850930052e056f02a392ea414220800861a433dacc5d0af0333f030c281a40ddc8dde46efa34b80d30069a034b01b740dc606e6037481b6c0b7405e412f38cc940c4286825862a16480cbc0b3e05afa19a50816862b020885ee8200219ed0c14060b034128ad83b4006021992a18650cb8059e037722d790b588d2e02c981b740dc62f8a08170e0e4385234b80d3c06ee035930af830d218080c3286ee46ef234b80d3006e6037901ba40e1805e40310a7bf0a0e4bf69678c15cd09a407b004a7a19ed6542b3074de9a1bc90de88d2e034d01bb80d6007086141057343fd21ff81ffe07b107f727b2065a632fb4294014c461ec3dfa0bc01029438ea1c440e6c073b194b0253d0ae6861a433dab3c5268c066c4336a287c254412b1030ca19683d968d1f06870194c0a1c07ce43018383d3aac8471025821a600c72063b052721318098606ca02a182b783eb4253d0ae6861a430da19ed151e057a02ba8b3c5268c30f60336219b525442d9e0958818651efc9ecb468f834380ca607ce4301814c41c1c8e0f43842755961389feb425828a7c44f40d2e034c01a680c6a0639031d8130c0d9606ca06c701899589286330dcd8142109f01f5a0c30a069037721bc137a60d2e034e038380e0232624294014a40a54052b02b9a19f10ff487fe07ff81ec41fdc87ce43e323df96138a29f13be089e808e2240302a90b6bd0bc00461038ea1c791c7c8711038981c540e76075d039081d000e900724193601a0d0ae206630527ab259141e478a0802857342b3019600a3484e402718ad08103c892f0947129959e3060b131d04004300816400c3286ee46ef2377d1a5c0698034d01a580dcc06e9036d817900bd885ac45afa10440844102e08e205e0186bb15582fc8ace53d904a660bf2aea26448849c19090c90139acb96209508573478f8bf6d096204b2025a012d412dc04d0182b0c8c80f5007e5573d040142b9a186d6456308d42c60163590b410050ae6861b44d7013600f40853061f91baa641d316802542c848642e0f1f17eda12c8096804b503f681ec4611aae7a1e3eb9625f4e07c14298022fd76dc12a10ec404b3172c2fdb83cc21d901dfc0eff03c903cbc5cb0c25a09a0c15a195ca3fd4f2aa1bed0cb6bf0a3f6282460ff807e263f505cc374d0619539b861898e792a598d40c7d90e220722270f071003930c71863aa0f1f03be83df91fdc87b003f603ff80f8c85dd097c0195863b09787437921bd11a5c069a06df81ac00dbc12a510b4016ec3f6213ce458fb0b9895104a9442d0c2120a54052b0f650602030181a090ada12c21abc86b04359234b80d34069e06ff01bd00e14c5520950857342980158861028e3e438a81c90094684951392012d90ae6867c4308811f50e3c8e3f4389838b80e54073d03a9039f824e48608434581a280a7885450b1104014254215cd0a6227144ffb09c780e6287334251a1c440e2a0495049701c401c7c281f096d04014254289c8223487f343a9a1d550eac8711038a81c600e3a0e4f0717811f108fa88de0238120384a7a19ed0ad009de18a80c5b11a5c0696036181b180d920e0e1882a14c8620486bd434d01b500afa8abe055f812c10d0484c2065f0522835d81b481bfc31520a0705f85751309b4f470e5e039c279d839b239b90e220715038e81c50379440a6517a8a4e433109ff82b49b9b82b4812484c7422fc238011f60bc049020bba30dd2d45057d455fb11584ef311082fd09d306238312d628f0573452f0c44923e848fe0800b14109c8864150a0a84dc3819061a433da1a590d32869d469701a680d3c06d2038581c200dea057d42b601a090c040655033521a250cba64ee0c34867b455f8c4540a069905427801a650d3a869a034f01c200dea06824310a32f80ca69d120d7686be469701a700d2c0d5e03572745826e81440255a19aa0950872623f70d5e46afa1ac11a5c0698034d01aec0d94069906c7014c988141b180d929e7a0bb85026080085054dfa815013b7004205d5f08bf08e0011f5248205db02f0a22182ef0c3a159d4100109b605034df2814190816841102080c2a90a24853344ef050d82ef04f813d1c12a108c220a9438ea47010e2204b12293056804ef128c95c5866d893d21534505886f54928939197e305d895d90618976f2fc58254211f10e3a87110393078dd0a6c19ed0da80ddf02bea1a2061742a3c0a9a054c02a5299d8dd0067b84a7a19ed273a13c3430ca6ea826380d2e025825ddd1a3e707a0c02170e0cf68d5e4359234b80d3c06d2038506e6d0ad41a0a615a253e0bc44d1e0c32861843019280826d8a6f830ca18610c046e8e095085e0088babe45096204606097061943010180c9c14898c200c178091f41a650d3a9e82034d01a796d1412a10b5230901846a12d45f9e1e72095084b417e787969840079e8200a1d4d0eac8711038c01d041c5e12c30b6b094f57f1a12a56e9cc1cc2b9c12a10ae684d217e7212c412dc3056183901ff860d82ee303e32c1982b9c14c16dd416f80ffc306c02b9a1f1960ce89860ae6858402a902a7c1ffec1920bc20530045fb04b83e32b0e9117e05be15b8089850bc205a31775011f516de871d571a81c45709c253d143e13460951012c15b3c07b117f50bf8c0ffc30440fe5047d471f21c540e48094e4253224bd591c10050c368cce1819216300b1c062417d381f995fde846003a121c4c0e90075902e5217250c0e19660ae6b0204280014c4604ec0b208c05ba21fdca070572b817883fe0bfde0c36867c466f819c00fec846002f1301c87f7211800bc40fff602f1d175591a419109160b4e5c73301347bf2152c4ca076b20ae68f7e580481f3914bc047d471f2705c0e2a265b5fcd067b4958a15ac1bfc857d469701570157e06c3070701f510d049c17104189938197c04794dc307d697ed26df90c160dfe4301034b82e1284690f9d0401430da16300b1a2fa70b6b0573454781544153e07d443eb21570db6499d00cac105143008aea11bfc8dff57cc8c2f83d8afcf8336a194c0cda866c432a819780cb8755a129eafa12df705a3176b05b583bf01e400ffabf060ae685300920a11840e3c97640b9311f40e9504014f4384ea45b7c452c33641f8c080284a842b9a186d09a42fa342c601634163c07e557d3816d50e828743576b21c440e2a0584039303a7c1c7c047c425b21320092c17d60bc405e103f3299d07e74ba455f121fca0c3486195535818180cda866c4c8e8194c897434b80d301386436e81b800e180abf02dd99f3825421c751c7c8711038a81c980e484fae0b746d920ffc2eb817c203ffc5cae3dfa0ae6861b428009b315e5e85a602d90168c169c05b017a90bdb10b080551090b218c45ee08fee445f0893023ec10055ba8081e577707108200a186d386a2ed60313218cc0c6213f342002207c5d5e883f021083fb90ae6ab11445f040d44498047d452f0bd550a96b7261f1c87d2465f93fb8200215cd0c36862303fb21fe55e6e881f045f0babd107e2f3c176b04fed197e07cd452f011f53a2e8e3e5591a1c54ba8c15cd0b082e93423ea6d94757c10055ba8081e438821c440e440eae174984a68200a12a10c36af1845478bb585d3e85e202daa18c80b302dd4025321c890e220710038d01c98103c84b64236810b90c82b906080284a8430dabb3c5dc42dd4177d012990e448711038801c680e4c081e425b211b45d68842e435da1af548180641069701a6856222e560379038380e0014090fe70573430da16100aa22ee307f724e980b6a8632090b231fc482a8711039001c88123e12920e828743438881c540e200726071f2dba82f10fee82b9abb690b080fee42f101660117c2b0808fb2ed607f7217880b3016d60950874143a221c441c5c0726039293eb82002186d0c46062503fb217885c82881f02cc0babd0b6aa5af021081d110e8a87c5471701c605b92072503ac01f4d5d26821e0b7c2b7007ff8b95d756420f808da125c5757a13b8dfac100108169173087704a842b9aba7d0b080afe054f889850b4605e1171a8b7504a4e2dfd5bbd04015130a168c0bc22dff438881c880e8204a644a7216d50838b7520ae68cce5c8507fe07ff815cd5ce28a8f02c202bf80aa40551054f81fc95cb284015588a178849d807d443eb23df95b92a6cc571c213b813bc081f03e724e9816de8b4e040f294fd11bea2f6386a07f2572d03fb90c3685e217340413c2ee22dbe0950874143a1a1d1127d48711038a838b827a20726071f01c9408f2933e096d05be110a226196ec2beb970005738200a12a10ae68710039301cac1d3e075b040f212d9183c1c2545f7a15c815be19ea0c34867b4310a755945a21bca0aa419320c36867c466701931242c8eae466f819c00e2293f2080093e01154adc982b9a186d199c058402c00b8610e22074603a5016f04478845d0245811f50e3c8e3e438981c540e5407430757813010b6a86000319030bd0c988609063f0bae8200a1c740e82047d420d05b58200a186d0e20074603a501d381d3e075b09af220790b7805e50307024bc11bc12ee45f7231f833d420fc4c74154915bc1d180b7888f2096c88de16f2819f1183c1c25439621cb50e5c8713038a838b81d1c075103ae01d300b780bef42ed21a4c33d41a0d0c1c0cef03308695830da3078384a872d438a81c6c0ea2b75a0802881e529fa1c4908e00c1e2fbb085e1366207482172190c5f7c24bd5394253d25441051432b012c11bfc8605022c834b8481a79c2481804db0a07040150bfa168c0e8287445102a1c441c5c07100392820790916253a0bf4b6720950847d51241689834b21a650d3a8d2e034d01a7962a41d4c0e6a0401430da1429443e142e0d4406a658950696434ca1a751a5c069a034f037f80e1006f50336aae2c33641b4926881b5657502d7049a304a880c32861849f00b5c80ffc2d7116b9a1e400ae6853103fe81df80fc607b103f681fc90cf6844a07ff83fb90ff4a77c141808a7c5244278103ea215300ab81eea1475a1a091a5c0e0f436901a60526415f65ad03dfa44f882aa50bc253e0f8c87b103c82d6c9678879483f681df80ae685305acf13a75419061a567e81ec05a42861c03cf27b2026e8066d43362ae7c0ca207fe16940a8350a002d5343f18b4b00ffab51e0cf686184f65a347c1c1e870a434c01a780dfc06b203302a83d52d419ed0ddc86f1549d034b80d3c0d5e035a81ae40d9206fd036b019810d20068e068f8b41d129e8573454781540153c057d43eb21f510aba18de0961085e13860b49c0894aeea561e4e7608941fc20ddc9be3525906ee06ff0b48030ccb47167dc19ed0cda866c46872cf6830d219ed0ddc8ddf4378277491a5c069a034e01a580dcc06f2036d81c040c42866d4336218e81a1c079e567f2c4587ff83fb90ff487f242308a0c00bc02ce5488d2766913e0b5e824e01ec1678c18653d9006020336a19b13caa867b433e8347c3ba418625908a6d8442f0b3ad58aaab3a3f631ec80336a19b10ca0065a16721fb19505978a8200a15cd0c36ab3a159ca1bb9561e0d2e037301bc81c1c260516488b32c5974858c02c701f990f828f6e47e72178008c20a5f02692c6d8200a15cd0c3689ae026c03b380f4c07ae03d4a1e811e7e87aa43d0a118414be04711201933483bf01f191efc8573452f815cd0fc607fd07f721fe90f9c85e002690445d08e2071d471f21c440e2a074a03920179057a684830251a17c00be2176609508573433e215f80aca0566025b21a0d0c201a5608028710039d8207909f2293e080284a842b9a12000902078b43c221e310f0a84d20298082a53a26128e0f20077e590105734269101283f181ff563ec11203dac10050ae6861b562c216300b1c07e643e0ab16d14be044802b9a97a40fca84d20230ac64823ea1c790e26074802e5217250ca006000b65866d8f640ace50cdaab0f032803f390bc0047d4ede85ca87b72ace84bd21f960f62b1220ae685510fa920880ae70dfe038401bd4a04c1cc50e688711071701c400e4c0725465b2bed0801053234bf2ba642d487b21621c1790580caf4e0ffc2c3a161e8b0f857f6af4e57f6b01a0c0006020301ac3482b9a16140aa40fee47ff8112557cc253d095085735612a38390e148d2e034f01bb80d642bf902582af4d0982048358312bfa16112120d5e9c253d09508573433627b2d0ddc8d2e06af012c1098204d20224825390e448723438881c4c0e4c072a025b2b0250b02056504bf8745c3e1c6ffc098084600f8706194b6581bb91bbc866d469701a601c1c06e915f487bf0ee84afbc433e0619430c2180c270c85e44697037391bfc069a0fdb066c83010867c30cc11d94e7823ba10bc26cc42370400433da18080c3296cb0377237791bbe866d4336234b80d30069a032881a140de40daf037481b6c3e6285eb42088b2e833daaee51a5c0e0e15e3a18080c3296cb06ef219b50d30068537a92bc34380a5b2d0d387b0a0c34866d433627b2d1bbc9dd2434c018b00c568c761e3eae9a0cf686e806ff0aec10cda8602034285ed83362502509ac18690dd006fa06ff019b5195c862b031605ee83008adc030ccae785740079e42fd04dd0573e1fca099a1e7a44f8adda09382b7a42bd84a952d448d5e435821ac91a5c069a034f01b681bfc0699037a01c280cda940903282b89830d27a1033dc15cd0cf687f243e3217e42228a7830298021781efc855215aba18040ca812922d892b73442f09b3040e885f9159e07b5159cc1f1956ca1fca562019b60c34867b437721bc11a5c069c0379038380e02066d4f42066c82b9a17e456742b3c159ca1bc1561e069c0380819b50ca00f7e42a904ac80ae684d207f721fe908c205e013be094b0222e871e471f21c4c0e2a072103a001d200e4804a644a7281e8563684a84272013940b36091f44bf05cb830085b2cf53c140158d418690c30861943010180c4da29386469701b680df40dfe0336a19b1195c9ecb430e018b01c1e85ac434c02e7c0db28aa2080284a8423ea417c0e3a881e43888122cdd5c1259269c9b2d0bf227a3434b21a6552108d2e034d01bb8fdb41ff957cc981433641bb90de08d2e034e01bc81c1c070128130e3e483285b582b9aabf00f7c07bc03d9214c049da20b447b7a17e4fde41ff81ffe1dae43e3215cd0a6093b209940aee02bc815ec254a8d5e46afa1ac10d648d2e034c01a680d3c06bb06c7837f80d940699037a01c28552486440336219b528121299032d019404c0a2acf442f0a9d80f7087b943d921ecd0bc004611418a0a282b9aaaf40f7087f503f9a1f2954ec8a5e0238876e00fdc923f438ea1c440e8c074a02de0168cb444aae41efcaa764edc07f282f103df90f8c85734230814c0248287fa43e721c751c7ca77c1296011c40e220715120181cec0e482a9f457f01600149e851a427701368281c186939d004a6503d01f59092007d45544018850c72063b0a8705a313a705b5954825e1ca04c3df924f4066d494c8a9d910bc1db815408fee8200218690c56062d0df2814e50912102e0fe485e203e3210050ae68530023081fe920fa9e8713be12c3830d214193c3c4c763aa849ea092c94fe0d3206f454d30abf4013057342a901349156c1c0524dc5c3a24f4a8320c34867b437721bc11a5c069c0379038383dde87010341218e0197c21200c432a580fe505f84e1905fa030d219ed0c30a9220341238391c1e87084384a34b80d30069a034e01b340da406e806ff01b100d9406ec0383037380d80066c4336a14300cba0cbf0956a19480c58062b1506a1400256407fe022501001129e860d4f8f076fc0cec07fd145b817901ffe077e0261828f90bdc84ee024181218121c040b42b08a7740afa8a8f03c8014290e648713039e8a6750950867c4557815640f809eeb1f3f07f2550583df927229b2e0950861b49590192c0c9407fd03c801df80f8c87b103f183ffc0ffc07ed0313289d04e5c075343aaa1d5944c28711038a81c600bc2071d0727838bc25c8225e49fd067b54f18a7850c8812b146ff234b81c1c0682465f28b682fd883ad49dc17e8532c28b70300a9db82a5013d02a1c1001129e861a433da7d9c26e8066b4958a851c197c0cbf0956a1a090c520c8f0314018a81c1c8e0f438421c291a5c0698034d01a780d4406c1037401bb81a7e06ca036c81bb00e0c0dce037a01ac80c30867602f2012c13e3c05a002f72130c090c090e022d8102d0a288515428e0546008509bc0042f01ff40ffc079003bf03ffc0fc607b107bf21fb41fdc87d643ea29fe43fd4253d0cf6865309568a3a95314856b02b601a090e14869e0359285d830d2a55c53000618503481bb9268c86214697086c14b6ca5f02544066c5491170082002186952daa92243050357d0d608698034d01a900d8806f40310a18e052b0148a0800861a433da1a093aac8e0f4384a1c2918de0638034c01a700d3c06a4036201b901c3c0dbe03590148950c0083f08d7094f430d219ed09522945469701bb81bfc06184958a13140c1806824eab2383d0c70069803620522830d219ed0de40e0e038704e180c428682430c280509a347d9c958c19ed0ddc86f0469701a701c1c07011485868283761dbf8200a1c400e346f9a16de98930e8306ee46efa1bc11a5c069a034e01a580d5a0d4f09bba86684a7a183142ec253d0cf6a82049bba1a590d328d2e034d01b480ddc06b00384018650c30a90e034121830429e12c2129e867b43031e5c8294832f8336416402d64253d0c34867b434b234bd0d328d2e034c01a680db406ee037d037f80db206b00384018650c308669468701a090c18060a025821814195c861c031608aa02d647ba8f7bca165151e057a02ba82bbc0a9a054c02a50a2d451bc8644516d06042d6707fe07bf21ec40efc07e302b9a11d40a6228c803f927d9c27869baa098e019b11a5c06a2036081b682f12a7f6100720eb822501e400fda07fd07ff81f590fa893ca0dd501fe945483fba0e248714438981c540e780e6e4e1d2392129f1f670cd9061a43772377d0de08d2e034d01a700d2c0d5e036181b740dc606f2038701ab40db606f906a781c040cd8866b43220313c51368c3f13fb064983d8010050ae6861a430da83ac0c428c6f031c0a1800fe4a86603ff0a1e1135c0ece03c081e980f5c0f3f4c4f01ea924d2853102f081cc50e668711038a81c981c7c12e4091f811f125d81e860efc079007bf215cd0a620fff03f181ff40fda07d643ea21fe94e1a0fee4aada195043a613864029040044a7a843c423088ef508504b084a7aa1710c1622b8096105d1500a05a582dd49e38503407f243f601ec05054a1360800861a426a013541e7c852b0a05282c03d881f8c508e857342988f7e83f681ff40f200f7e422503ffc0efc07fe03fd28a083754283507f721f514ef8229f14182781832b066b89e1a24381a5c06ab094311054f250756513d21c601c5e82ae503aa82940d322822795052b140ea4d380de486f4469701a680d5606b04d9b052c4e77081e422e847d8280014ac24f49b2e0800a7fc46af2357d0d608d2e034c01a680d5606da037701b640d3204a1425029fd80c32a803107582d7d16bc882f0427040b820021869080e062009e5016880bd416b64f8a27f603d827f782b9a14c515249fc93f2410010c34858902c505ad830d219ed41d60b5f4336219a50a54062c1141018654d9a85c006870773035648a0830c4237c8db4186941d60b5f45af29f6d0c740b9f4f9f061a433da2d7d16bc863a13e7a347c0cc086fd469701aac0ddc9b360800861a430c281a43aa686ee4310a21381a5c059424bb06db436e21a680d380ddf035727858200a7fac2e961b734398a1cc90e668711038981c540e200719039501d344f52081e4237013e408f0987508d6a14588a4c1390ed0c393d2e96871503aa911a869722bb8edc2790839881c500eaa111a377305320a8105734ed1a118441520470050f094fd24e08565123f232bc276415cd14bc91fe0bbc06484d990dfe438021c051a5c069a034e035780d5a06f013668618913e26cd8324076e1164415cd44e80550028528abc285c1c4144f01c520ddca282469701a589c8c253d0da486d4469701a680d2c0d5e035684e449e0413b5093405f00230812d9175e8b8f0981040142b9a186d25c884d103932393d0e50a220038881c541c5c071d039c01c501cde047a446f05ab9103c84ea02cc018990b4816da0e869b65222f0dfe4380234b80d34069606af01ab427227b9e0cd48dfe5399070084a7a12a50dbc100109c09c013b5f041008b92133453307f1422507bd82fda0eb84a7a18100c0a1d56430604b0869701a680d2c13914587111a48d79ba98325844690c94075348fb81c4488ec34b80db48c7e080284a8422f022fc103c8499096d0401430da1c991c9e8711038a81cc40e28075510b1050b830da142d0a14933b44e7013f08d841438292c112915241ff045dc1f42430109b440c021fb14fb384dd00cd8866d432d019404de286ee5141234b8151e0aef03c8015280a9806f20707050244dc81f710fdd13c349e507b2d1a5c070a435581a780d641ee7454782bbc0f2007f247bf21ec40ffa07ed07ff81ff80fc6077e03fd23fb93f5e85e044e5049c136aa17f119cc8bb83e8486020fd8a18693da806184f8d13869053094f828008e450bf007e203d801ff048f607fd03d88974d151e054d02a5815244ce685be03cf21f8c3b5887ed1130a3ffc0ffc07d443c801df8093013f51345012950e448723438881c4c0e4c074e074f81d4c0eba073d12e5a12a10ae6861b433e2168c4d1a05e5030082fb90bea8678033c81824183c06834313230bd096c8ace097c014f509d21f1a387c8678033ca451825421234091805f903f92168c4cfc2087439121c440e4c1e3726bd1333422101c490e2c9c234389838b8183c0750074f170b893a25ac84a7a98b1268c12a20258213040f3c87e30200a12a10ae6a65a444f811400ee8876d42fc813480ee6844902f1011e51c7c87150392124483c8015cd09a425cb4224898ec3b588fee47ff81ff80fa8a0830254215cd0cf88498092221c890e220726025b211800ac6048c0e49a18000c0e0c2f4341a18240cf067f2080284a8430da16300b1a07e643e8217880b6a874143a221c441c5c072603929c1084a7a97e009608d5e435821ac91a5c069a034f037f80de8070a0336219b52812065a130281e79080284a842b9a1f8c0f2026084228011440ed2877443b6a1dd90ed684d2029802b784152a3ec149d05f912ea297a5301c1869271c19ee0ae6a5f24ed623fb90f8c87fa44cf011c0177e053002249ce8826081f8c0f20079e43bf0972d0ae684d2022481f190ae6853007f721f51382e49060802a5e50c37065c02cf05d182c6016340f82a5af0fcd057347f721f190a6005e012960445d20be0e3e4e0b81c541f3c8724454d23f90fab094f49a709324490e04b04260893294b9205f90fe5065b0cd9040142b9a186d4aec858c02c681dc40f1007d812d927a584b580fce52d5892f00a6005e10797a1f2109a40449023887a142dac1f990bf40f2f42b9a14c0089288e60b9868160c34a5964309095f442b6856d0e55896840cd8865b4a31061a46ff21c01396a8d2e034d0196c0e1c06bd0349218f0282c1001129e8c2f43060130c098c215b4e34292700ca81c7b4f11a12790cda869a0697037fd0d7a06dd034c014190b7606a3041701168f38495ec33dc16942ecc19f41a1c06881166047f8336c15cd0a6024f742df01f8c0ae6861b466701e401ffe226142e60178449b0849c0269011244a3c863512af095614a0a0622032625108200a12a1113e045002288114929ec15cd093804d202542186d0b9805e102d1894794a580635025b222fc08fa871d471f21c440e2a075303a1818990b6a863242ff0711038e847b8200a4084254411ed0e3a871e438881c4c0e9407391120a13680a0c86bd4cdd01a680eec870002d18828c33641c994a4e8711022f01c7423ec10050e4c8e4f438881c540e3a0714023e2237840f418693c321c6842b681830395606214e6904a3c379420790c4c892f0237027f82174186d0cf8864e064f094190b9805a309a8292f008e21f3237761fe209508eae4757a1c440e2a0726071f012d9117e11f608028710074f82079125e2fba0f200fff49e9048b37c507fe03bf01f8c0ae6a4d84269011241fdc846102f1049050e3a8e3e438881c540e200753127081d0cbc2c10050c36a2584597816600c4c881e463f824bd20ac17e83cf414190a0a89be026f12588254215cd0e3a871e438881c4c0e4c073908be04b69255a4bd833da9030260e85064697013741bfc1e230336219b520a20655493d05fa0f29056b12590856d39560cbe0336237f9396a8d2e02781eef833da19f438f69c68434d013c00d7a1416093807c6433da9030260e85064697013741bfc1e230336241443c321d5643481c6b8355a1ab10d5a86ae469701a600d34069c034b01bc80d7006ce036a01c0038f606be02bea19b10a0c9b9d0c8790bc86af21ac91a5c069e06ff01c280cd8a3a50cdb047108f705734298022fc5174253d0952096e11f5a2a3c0a9a054b02a4817e40c0607fd03d881e400ae6879e43bf01f590fa887ed03ff03ffc0fc607f2424c013480c36867c5212a19e40cf0244b5228a1c440e4420874999a1c511c5e8715038c01d780eac91360c36867c43a981d740c4c86750d0704a842b9a186d0cf8a40f438881c400e4c075303ae84ccc096c86264341a81e90ac807234392a1c4c1c5c073d03a2090bd0c6604eb031a067e50be42dba080284a8429ea14ed091a054609af22079099005f224b924234388a40f825421c9833f8a405520aa12d90c120c1e034203138185e87fa497c049d0ee94186d0e9c0e9f03a9817942ee22fba0e440449410f06dd0b7706bb435ea34b80d3406f2070701c0094cc12a1459e19f20e708739438881c4c0e4c071e43c7061a46572188522e81bea0ae687ee43e123f793b5207c943f28178008e204d20ed1a73a141501c7622841c76269c23a9424e05dc1129e861a433da1848478a867d068f81a440cd88dfe46ffa1c010e028d2e034c01a680d3806e6098381ae00dd20704035e81b540bc8050642bea1574097023c7462f831785ef470200ce82f7a0c34a15b4f0ca788d1a5c069606af0367c0dd60e0e11da019b10c760505435ea1a680da88e621bfe87004380a1a600d34069c035a01af40daa050651d40505898e079e833da1a090ac077a20c34867b435d8788c0a0c862d11cd219f40d200d1f0e691de7833da77fc34141bc828122394109a8c2f84a7a84dc33dc12a515c410010c34a388426a013540f4607ab028228bb519bc8d0d093807fc03f10253d0ae6a33f51aa82a3c0a96079003ea21ec40fda077e03fe81f8c3e84a2ee030101804462a0fee430c24e191a5c04d2036d037f80cd89ecb438421c290d34069e037a01ac8222804b043f9213040c1605e202248705c0ff49029452f014c00f8c92b10f9d061a433da7d0945dc1fb1430081808462a061849c3234b80db40dfe05afa2d790cd8866d43161f44917888cf8467e854d0f3d22d84639067b433f033fc0f2a854d465910e94f6a0fdf833da1aed0d7a8d2e034d0377c0e000619430c28440336c6e9515341869345c86d2436a21b551a5c069a034e01bc838ec06bd038087880310c703843a844520dd217ba269c0619430c219ed3dd4215b516893868200218690cf686ee46ef2377d0de0934e497c034b80d30069a034e0152c0a921dd2435c81b981c1c06a9037481af40e02061c02f201a090cd8866d465f018ac0c5a062c0282217b913de84020915079b4874a15349a74180cfa141aed0d7a8d2e034d038381bbe0700109d866c8dd2894e830d2377d0de0869a034e01b6c0e027be60c349e9c0310a19b1248a1bca0cf6934e030ca18610c0c1ef750ada34b81a3e44560e4c075d104499fc82ba075440cd89d8f0cdb06bd036d814190a0a9dbc08010400435681af4094284a0428321415105c6f9e129e86ab0377133d90a7a1b78e1a911a84a7a1a590d328d2e034d01bb80d6076b60802920a0c3705e1268f125f088ba1780edf41084205c10010844168a39be10063d5010020c36a27a114f849a53d80142a0e628733438881c540e4c0e3e2dcf094f5146812c11abc86b0469701a680d4c06ab034c823bd42488462129ea285030c2754d0de084c2034e0353d08c4253d098604c5423f06ee46efa34b80d34069606af1ef58900040082fc061883a9a1d550e220715038e8393cb73c1789139484d4336410050ae685310225044690ea6875543ab21c440e2a0718038e8393c1c5e12e4023ea41ed11143fb90ff49274442b047c5124011c00f8c87fa49a3221582b9a186d4472a23103200168c169c223b4318879410b041241438ea4b090e2207460b7b040142b9a14c008fa847c422f011b440f428b92668855b032808758336c876c2544186d0ffc189a0bc405b543a0a1d0d0e2207150393038f8b74c10050ea6875543ab21c440e2a0718038e81d041c9e0e2f02daa4b90169c047d445f081e8f3387a990f584a8827281390904418690cf6867d02b5018283742a014062798ce8d028fee82d1a205898e24e9c0ddc8dde46efa34b80d30069a06af01b980dd206a10356817910c6c12a10ae6861b433e233380bc2217f43a0a1d0d0e220715039301d381d3e075a10f1238f8096c92e402f28307808e005f4423e219080d2687720e828743438881c540e4c0e3e025b24b90f32c4b90ed1c12a10e4c074a025b2307808e0176614bc19960e4c074a025b211c0183c2ebe0e029d5123fb11f8426b061a433da1ec01ffc0603024284c71274e1f670377237791bbe8d2e034c01a681abc06e6037901ba40d4206ad02f20841d431a85ec42a6018b842be86be0cf6a184467f019f40f60219c42a621af83872014830d217e80c060485098e21bb91bbc8d2e034c01b980dd2070402f20841d0bd8862e0ce906ee42f2234b837344c710ddc8dde46efa34b80d30069a034b035780dcc06e9035081ab40bc817860200217e80c0604850f73a6f410bd884130210043c830d219ed427a07b010bf131c82f0a09c830d219ed0ddc8dde4378234b80d30069c037301bc81c1c1400038601c040bc8068242b005b7c0c42a1474342a10782a68f7e82e61b6e8200a15cd0c3685310934a142909f804fb2bc3068510a3862182b9a2978292c19ed0d048e0e4384234b80d340dfe037a049e83c46066d4eca9d5683d82149836d8b5f825421c980e5604c9096d131c42fd2144830d219ad0c6c19b60ddc86f0469701a700d2c0d4f09bba10f833703379083c19ed0c32861843031361825e04d94a00419ed1a3e1836422c094f430ca500d097606ad4477a1a686a74253d0cf684a14a01a12e4097005dc41f3040042502128508467ba2189e19ae423084a049a50d4e8224855843c9c83583b5c845e177c23ba420c837a0ddc86f0469701a700d2c0d4f421f0d0e270d094f4477223bd3e4884bb379f04c2023187ba049f4180cdd8c3ff80efa07b0107c07f2837921bd10dea8d2e034d01a780d5606b0034e9ee7906c0c2e82ef017ec41b80f1f03f1010010c34a0eb42c4816280b5a86da4f7906db8de9a1bc90de8a069469701a680ddc06b0038401865129e867b498e136887bf211203cf43f3c1fbe90e9493a9bd382bea1a44306c132c099804cd1059082f4419e9b830f3b094f506401ed00f740ecf03c104e4105a48314418884481dfd04480ec720bb437a21a680d60044803ca81e6c952c3cf908901e460800a0b44ab0a6f4d080a040808728f2e87b7a1ed8de9c323c0c8c064803f881dc81e9e07893cb31bcc080306023ea904713b470711038820a282502500c098612c20cb4176237a410061ffe07ed03cf21df904dc2efc0b462dbe0ae6879003ff01ff40fc60fee43f921f510bc404d20e1a8821d0e4487254388838b80e2007442f0b18c90d0705521efd04a644a721258125e708e0eba875e475f21c440e2a0718039101c500e520401425421299129c848d0246137a8ab0811247b7c32fc08d25c060ae68f7e43ff03fb90ff4853108969117837921bd11a5c069a037701ac0b6b4253d0c34867b430c21bb91bbc86f0469701a600d380d5e037301c380d4606b40361036bc0dd20704038081790406220401009018850c6c066b432a81a090ce8201442b6812c10c061c213e9f0400430d219ed0ae80abf055f01a09402818ce4627818a00c540629028a245b42f741bb91bbc8d2e034c035f81c1c070e038607f90286c253d0c34867b42ae080480c4286360335a19540d04a01442ba815b40ad404b042998180c09100a6f428884bd830d218d8a5cc1869189e062a0a2705e23fe10400430d2135009ac040422e306550d130abe0457051282002253d0c3484090205011f811fc0621449fa5a64379439390e528713038c01d801d7c62aa0e4487254388838b80e20073426771feb023e211f511be046e24bf071d471f21c440e2a071003a981cccddcc18693f9a19ee2e961750097210298feb01e580f38079343cd21e510f3295610ba81117822483df90ff487ce43e321ff40fc60fee4c3c91178fe3019ad0caa0c4f0341218850ad852e60c34867b4667818d8197c06214341218a00c040abf0d1306f2437a234b80d3406ee0bc4a1c20f65c19ed0cfa06540b6e066d83f9217f03cf415cd0a98054d03bf01ff40fc607f247bf24e9c3e849f6703010180c0c02066d433627c481fdc85e20225014c43f268d2e037903838253207c642309f7482002253d0cf686a20355835bc0d8206ee037d0186127941ecb468f8383d0e128698034e01bb00d80060d42608130c127c84860205a116c3eae883e03298497c0f8c97500ba584b9023ec19ed0de40e0e0a0484a640d0487c2465f011842d4a7d961bfc93c60e03057343e121f250faa87d147b7a76a415bc04f802b10138c149e851a4ecb073b865724ab409c249ee0c34867b4f6a018613e964f0e08008bdf425ea1058597434b80db40dfe05afa2d790cd88592031d0347ceab418652d9606ee46ef2377d0cda866c469701a600d3406e60379038381b5e06e9036d817900800861a433da44503df80621432d81a090ca8068502f5a17b5105e2cba0800894f422a025bc08168423127d094f433da347c098a18361a5c06da06ff02d7916be866c431d01648f4e41001129e9ebe0f7221bb91bbc8ddf4378234b80d30069a034e035780d4606ad06a7812c111de88ee426101171082824fa0c34862c031585eb85afa18b0336c3838edbc18e85af41ab4f73c1aad0d5a8d2e034d0377c9e1c19ed1c1c165f42b606828271853a833da19f4ee541050205c253d26ac4d82090a12c2129e867b430ca18610c04060309c3234b80d4c0dfe0e02823b90cd884c5068f8707825841bb91bbe86f0469701a680d3806f2036d81c0488b419ed0c3293620c310dfe4380a5b2d1a5c069c03010180c0de04efa139c04fc0c4d040044a7a4c583d601299470721c210e148d2e034d01a780d4c06990359130b82002253d1bfc8702469701a780d2c0d5e262f086e2907061a433da19b50cd896d5032a07a710cb6063a0341271a4df5c18690cf686214eab21bc91a3e5a5e0cf69dab0f37a76981a5c1e350477a788c0cda866c4329019500b841d56468f8c2f82d2823788344419823e419480ca84a4e0800861a46ff21c011a5c069a034b01bc80d7a06db0edc014153c5406214279818f408168591209b1b740cdb040044a7a1a581abc13810ed3023bd3cbc23ba0f5492743cc9047008f91a050f55040044a7a5d8836d688ef4dd1022bc93bc12c10d1004c60afb061a43f20425d271e18860cf686824657238391a5c1bea0c369e46438881ce00e82051a42dc216d50c6605a6242d061b43a301d4c0b7a05ca49bf21d210e928713038c01d080e7405b5428d2169891ec307825b411cc264c37f90e008d2e034d01a580d7a05064e92850582d182efc2dac1c44d06c37f90e008d2e034d01a580d7a06db3bbf061a435d837f80a0a863b0cd9061a4952a5a891abc863b3b35067b433e819f83bfe066d46ff237fd0e008d2e034c01a680d2c0d5e06cf81b980de40e0e035481ad00dd206bd0952814190a0a9c8b42ba1d2f830d219ed0ca20d0f0687018850de486f3437a21bd51a5c0698034d01a780d6606bb036901b400d60069d028321415254a1d2e0afb067b4df907775195c9a2e032d81be938d21a0a32289dd70a0b061a4310a72d40de4866d46971da4820021869137e0c5f0946840b86ef26fc0378418652d960dde4336a1a600df632ba129e867b468701a200cda87014b8021a700daa06f00e1f857d8e69894f82e5a5d9038f42d7d16bc884f020c040b8e04840084a7a19ed0d049386468f81a44097811fe0cd9041816bf06480fe5131b096105490fad06ee4ecc134e82b9a1f250a5a1f0a0d4c9174265306fa195d05e00230847b8222118c836d21b6d1a5c069a0a000377c30cc34b80d7614161a5c0696270307110e71061a4316819440a0c9c76469706bb8200218690cf68d0e0ec2a13501ebc05064341271a435dc19ed3afc0505435da34b81c1c0ffe0d05040044a7a18690cf6863b028f0756c0a0c86bb435e234b80d300d5e035c835f80dba06e3037e838380d8406fb033021a090c3a1d5f084da15a4098c04c404f7a213ceac4253d0c0a04bb0e230cae830d218b41ffc755a0ba48b7e0b75061a4954867b834d06f4825026f3830c410010c348dfe46ffa1c010e028d2e034c01a680d38069606af0367c0de40e0e035a01ab40d7a06f002832141521d204d40e8907484129e861a433da3ff83a5e84ab03412681c3a3272d629da040044a7a30bd098c04b04dbb8102d105c0415097b04004477a23b9082a702e129e861a433da1de8095806824d03818850c5a0c5e39a905e202248253908fa9b650e49067b467f019f40d22056d02b6015a8185e861842fc073fc3a081cd542fd076382002253d08fc08fe024f0efe82002253d0ae69cdb0e6e21130089c089e03b081d940edc0edf077781db10ed49bc6054f81dd509a40a5e0238873a10bc273660802905f023e21c751c7c8711038a81c980e4804a64926024b840f43c7ce6ac7361089205f90ee505f90e6aa11243c4c50e04a7c1808d7141318306c1001129e861a426a04d380c428c2f437921bcd0de886f54302834b80d30069a034f01aec0d9a06d2035b01ac00d3a050542bea12c1373a040b4212010984c7410010c348dfe4380234b80d3406f2035e8188509a8141a129e861a4329019b51bfc8dff438021c051a5c0698034d01a700dba06ce037001af40daa05bb0283215f518be09be02e2a12e82b0c12a1094a87224391a1c440e26072603951289830d219ed0c42865104df8317c137c0c5e0336a1c050d3806d502bea1a200ac0048a2e25067b436a01c000afa8d0f0cdb061a433da1bc81c1c06824d1726ef50da8862d034d01af42834186922ea70f61a5c383a0c34867b49a7043a438a006214329019b5377a0dfe46ffa1c011a5c0698034d01b741c1c06e0035e816ec0d04850643020317c2e1c19ed0de486f4469701a680da40dfe0384068b8289819b60a0c8512435ea14350d34051d0380066c8263061882f28bee835d81b480df40dfe0283215f50cda8510195d0401425421d4d0eaa8756438881c540e3007220727838bc129c84a6424b024bc383e12da0928047209930401492784a882f5a243c5974122c40f435791abe8d2e034c01bb80dd8060d0c3104a8438ea38f90e220715039301c90267e12da0d9014e20cd88b9f16bd09df0817042408170d2e0d2d043432210400420c04e2834c0d2f8353037f811dc85d00cd90400420904e08254225390e448723438881c4c0e4c072a025b222fc260410010a0a84120a0706d3436aa1a600d3806fb0380832b8336c1b680ddc05ac42e006198213040b8217081e893604008b4c12a586970d5e8497881e84a7a12c11abc86b04359267111a5c069a034f037f80e1606f403851668837485ed8bb3061a8222021fc40f424fd0c32926d0d5b043c094304450220081e8200a11180882207a08b42e3a0cf686e3070701a090cbc060a0ba905734bc3a15403ea468b924f4481a269c10e9340b040142b9a186d0a5c050b4285213e809f257860bf40485098e217b51bbc86980dd30726096d060125e1040144478110c40f41804dc9c12a126ce15ce2df819ee08ac23be373219ee0dc60e0e0c8a85d1826e013782b0c15200ab815f60ddc86f0469701a701c1c070135651b7243d801fb01ffc1b89030d219b52daa1b82432291758380a1a700de06dd608c409de315304e50c4d04480f7b0dbf0377067f50b561866129e8dfe4380a34b80d380d5e0378128182788277c2b7417e430cc6c0c2e34442cb2641ec0355086440d821b6d83f11b4687ff1b6a82b4857d89c088ee8da2043a436b68c8f03f61b63838a8e3e8d218400893d26ac40de49a0c069701b48345c0f1f3209061a4da686d19345c86d3436aa1a600d3806e00380819ad33fa865c031498ce830d21878187e1a354324a1b810d301be21e3e077d340b061a433da1bb91bbc8ddf437821bc51a5c0698034d01a700d3c06aa06af01ad40d7206c6036481c141c1c06a3037001c300d420d4f038081b5834181a350335a68b835d28cbf032f01970191e062902e1a2e390b720b9e02e681a092dbe857402b001578157e1b0e020021169304688ee4203043d82002253d0804040304f7012c10a64098e433b01504249c2bbcd81449e06ffc1f880fd8094f430d219ed35dc895f03bd068311b7e86e0437126ac51a5c0698034e018a01c1c0dff03869ab387ff06b6835d210e9078f9a05830d21bb90de08d2e034e01bc80e026aaa0cf68dfe46ffa34b80d300e0e038601a2434141001129e861a4647818a40c501ac5423f023fc095c0bde437421ba50dd48d2e034c01a681c1c0dde06ff81b84d0146afc0b8686e0434c0377821d263aa0cf685b90b3ca64111a5c0dde4378238380d30069c038601c040d1219150cd7061a46dfa1b811a5c06980379037fc0c42865c0cd7040044a7a18690cf6866d46ff237fd0e0087014381234b80d30069a034e01a780d2c0d5e036481b980de40705070701a8c0d5206b4036101b800dd206f6036601b540de006a80874830bd0c32860a03058683034301a2c0d1a869110aea0aef0d2f21558155c078607df812a80816862142f2016540cec0b8e42e1a173834d20bde4318229b8245410010c348c5e03398144c08b488ee421084e04084005440a9d061a4d2b02e390b2a0bcf0310a12f41e3c426e0800894f430d219ed34621a4b423f023fc1e3c0bde4c9d868284a7a18690cf699ef4258219b819bc5dbe345c6906107e04220ba7040044a7a18690cf68ffe0341268150c42847e047f816540ce22f7a0800861a42c48162c2e1c18690b2a0ffe0c43094f4d13067b82002253d0cf684030d10068910aa805550afb094f4258211600b2c2e3a0800894f457781f8809608458025ea20bc5c741869187c0c3f3425040042e1a10582e3468400fc4648a0cf6867e078f99ef83ae868382002253d089a089e0b8d045a0b8d04f20278056e8c92267bd0f6064120cf68c2f430501a090ca814ca0cd7074e074f817942fb41005103c935e45a701c440e822dba0d128bce0b870573429718df8cbc0671033d607b03361040044a7a18690cf68aef03d80499432e8912f42a4837f91bfe8d2e034c037b80e0a0e0e035a01b800e1819280341219500c080c2f4344a182c19dc04b04c948102d339484f33277061a433882f380c4294ca059f863e86af265d8ce0c45b088d419ed1abc86b2469701a781bfc070a322d067b435da1af51a5c069a070701c000cd8866d432f144c82002253d0c3492650cba244bd1bfc8dff4380234b80d30069a06af01ad40dc6070e035a01ae00e1806bd0cc0018850cb81989025821814185e860a0c91219500ac006894c948102d09e605034b87a19c808b2138a0c34860b0617a18103244856d0c9381a490c7848c2129e86520cbe0639425841814185e860a0c8599228379264751a5c065423c9040044a7a64a0324486540302019b5185e8dfe46ffa1c010e02860b069701a600d34069c069f035781b3e06f206f701c140d6806e0038601a840d9806d50258215800d1299290205a64f9327e865c059f8650909ec063e453f84f280bf20bce0b87a170d115e05ce043f04288677015b909ea18fa3276186a0c34857d4c9d019c4310c1970167e0bce05c72170d115e05ce0c96018f919dc854a029f010a10bf221fa09ec13ca0339054e822c170f830518e482002233c2e0417560c30860a2d2b067b4c8e81a09225e92451c1d067b437921bd11a5c069a06ff01c200cd8865e0d05040042832140d0842043908171391028324ef4137c1586129e86040617a182c09608560283913910a0d094f433da19102a1218ea493d219180de486f4469701a681b7e070b038405eb50cbc0ccf0b4aa1a090c080c2f4b3c8532928d285c6425d151a830d263210cbc065c066798e3830581804617c63390c5206280a6697db827c050a8200215a40a94634a0802861b427c813e8103c8626422e81d4d23e811e20924054344c7210904f7418690c4286494379234b86f7c307c25b418690c020c2f430ca18240c14060b02fc062102f5a189d0c52818850c6a0f7e42b9a4ac81ffe07fe03e321fb40f2007b103bf01fc90ffa07e30225062a10aa4627e0d2a1a0e0ad0148a30c6974b097218a48c4e061a8200a6260236a050b487e84f283cf411283d441188c124313c0c50066b49229890821502d380852050a4398a1c440e9c0e9f2e17094f433da35780d6a06d8037183838296284b0434125e8009745dea129e86560335a37f91a5c0d5e0707012c12a5c045929631875096d0e3e4b9f21c5409f44d2225c808bf08f104014254222fc096c872647272393d0e220713038a81cc40e780714040f213e42c9a142609508a1f0ba585d402f5a07f243fe81f8c30a892e40305011e12a9888bf026084b6833da61211a5c0e0e0341218102a5c14b14229811e10ffa07e325c9094f4254218690cf68def06ff019ad0ca00c4f032a018850d048635063781c292f2a869e030581ac82fac04b044b701ff40fc607ce425b25dad09ca050b4398a59d50e220b4e027c812680e3410ba0b9c59220800894f430d219ed0cbc065c066785ff90ddc8dde4378234b80d30069c034b035780d6a06f2070701b800e180d4f0380818850d049482430201158282e08af0b6fa102d11dc84b04a34815d00840263a0c34867b4bf5018850c5206280beda34b80d4c0dbf06ff05c990c0806050aa821a0908cc04764a2281158a3cc1bc90de686f4469701a600d3406b6036c81b900d6007080bb705c68b9041c4c0e5813260cf68e0e0a6401a090c0853ae129e861a433da55310c12060a0aa805f051a5c0d5e06bf01b0c1c1c04b04286054b80d048560029025df40c7018860c34867b46df837f82e4c8c4f032a018850d0486380707a1c250d30069c036201b900d80179642860173829041bc90de686f4469701a600d340dfe035b01b640dc806b00384019ad0800861a433da19500d04860a0a4d230bd2a1c8c6f2ecf16482e03094f433da30bd2a98973645bf013100ba2953b037225b3034145d40920c1bb82eee186624f43dfa27224d3a0802861b4827816e116de862642cc02d3c40f41869189e06280335a1a252e3637fe0c34867b437d037f80cd68c4f2ec705a60c4d0603185f096f17bd094f42330504c2584186d0c4c967e4ba00753821285a1864701914310c1c4c3a443438657449e924a44e060c348aee0952a35791abe86b1469701a600d380dfe036201b002d24850c240316fd0e63072424170e3e4b9f25a150e2a04fd2691061b43932393d2dcc8711038a81cc40eaa050b42852139488dc1c4409f245420c36871d471f21c440e2a0753039985c28313418690cf6866b4aa62313c16fc06214a1ca31b80dc886e5434c01a701c1e0e1f0a1f0682830d259e40cd685c3432e018a4310c19ed185e8604034121978a4d41a6038641a981b7e06ee023b222bc28b2865c0667946982f20bde86ff234b8a1bc17a025ec18610c14060b2e0105e50beb04e50a17067b436e81b8c1c1c05ba0341219782ea421384c7450e4336437f92d968d2e280107110e7d060a0d0504b04305861884a7a19ed0c0406030341212c1197c521209508461045f81fd00fb612da1fde07dc03f9a3f7925c849060bc411f625c8445e080287264727a1c440e2a0731038a15e2830d219442cc019b60cf68dfe4b65a34b80c080e0e0d0512a50c3106522d47067b4294815f00c308d1f033021a090dfc86981c1f0dfe4380a34b80d380d5e037804a9430cc18691b7e06ee030ca15f0254a86b04358a1a680d3806f406df018850b76065202e1a18a4336c18149c3418100ca80619493786698254215cd0cf8847102f0811f50b040a2e42ad0a1e87ef211c43e4c3238336c15f0254a96980cd905db02ee811e908f8846103ed92e4869706ab89228d5e890806188aad818610c32860b2aa1061a42be04a950cd6866c43582313c0d3406f40c4308bf096d07f343f7217842ec410050e3a8e3e438881c540e2007332bc5061b48da818990a16914f0ea706ee06ff030bd0b9a19ae08028731439921ccd0e220713038a81c400e720e3e040f2117809c8582e0c34867b4335a19780cb806824aa8018850c501a260cf68d7e0361838380a180682465f0a3f8200a142509c8081e438821c490e220713038e81cf008f085160a4b050b4285213e88dac11283f2c10010802894f4254218690c36867c4aad818652a5c85f807072383d0e1087094385234b80d30069a034e01a780d4c06ab0359836fc0dd00dfe038181a900d8806ca034c837380de806c00359019ad0bc8127a02582313c0cac065404b7018850a180635031c031b82aba1516441f020fc08d004230aeea13600ab40451064f858287bf4577c2b9c55902b02158203c8010050c3695f142c6016340fca87e903e0a2db90e82874343a2a1c440e2a07180393038f80e6a12e40285a145823c410050ffa0fff03e321fc9236a101d0285a1cc50e22071003930207925c8045e08f112b3103d081e44e78626828d2160823c4186d0cf89586432703df92ac815810ac115d48225078a8ae0856a808028573430da56cd081a076943be01dcd279407644269040490e3a901d4388813940ea6189a0802861b433e233380b18058d058f01f9516dc8741438883a7c0eb412500be90cce0acc81e840ccc87cd07bfa46d40eb4914f0a1704014254215cd0cf88cce024001204090413ca077fa1348129c8722438883a7c0eb412500bed0401430da5649135c09af03d301eb8ac8c4f28ac7c142d229e45260ae687e303fe83ffc0f8c879e48da8134821fa142e1efc95640ac0855e9279455860ae68a8f02a9015400fa8879e4242049e83e72557d129e95180a8ca114c0b82096f0ab82152824f415cd17bc867442a40150d159e0a4e439da1c440e3a04784269079e82b9a14b814be3dfe089404480f3107ce4a5b07d6820021190aaa419ed0ddc86f0469701a701c1c0701289b040b4a0b81711082623be129e867b4302018149cac253d0c348c2f4302812c11abc8d5f469701a601bde0dfe0372019ad189e0b7e0324a31bc2e8c18690c928c6f0a9aa174528d4357e0c348c6f0637054390d2486e5434e0e1f84a7a19ed185e861943050182c0b9c0682432a019ad1bfc8dff469701a601abc06e00386012c10b86856005e70689893305c48577815d02a1c10010816846a422c028fd0b888574041784bd84a7a181416fc04b0426285d1830d21914191c0621437921bcd0de88d2e034c01a680ddc0dfe037201c2029f0865e066794db833da19ad0ca806824305030bd16fc061842d505d1828c215f8527419ed0c041a0a0cf68c2f4305817340b8c8dbf437021b891a5c0698034e035781c1c06f80386850f4341418690cf68c8e0310a1bc90de88d2e034d036fc0e1006824302018650b56532a1a5c0dbf0300830bd0b9a170e129e867b46af038380d0486040617a182c0b9a04b042e1a12e80dc48689434e070d86370692843f2100821f415cd09f00ade0285250382934253d0cf68d5e035a81b600dc606f20707052300cd68dff434c01ad00dc0149a034121810185e861945c72182c0960856024cd040044a7a18690c1406184617a17550b5406050637812c10ada098e442705a1830d219ed189e06540310a1a0918de060a0bab056d0a4304310817061a433da19700cbc0ccf0310a1a090c520604171d0400433da1a800d4c0dbf0477210f5084414690617a181016fe068242e92383d0d301b92129e861a433da182c0b9a04b0435821ac90d34069e037a01c280c4286824314818102e1c253d0cf6944b43050182c09608d5e4359234b80d3c0dfe0385019ad0ca81a0a185e85c205bf819ad0ba893f41bfd0e0e4384234b80d3406a6034c84ddc477415b43494253d0960940002b0141b8a06861a830184b082002253d0c34867b434b035780dba06e307070102d0b7414094211017491bfe85d343050182c0d30065c0a0001a090960870c0310a15800ca206710d13061a466781a250c5019260800894f42320119899b419ed0cbc05d0034121818617c453c39dc174d0cd68c6f06278621830d219ed0cd8866d432e019789c64253d0c3284b90943094f433da35781c1c12ed096105b542dc216740c88066c493f8dfe82690573869706e38254220790e208714438881c540e440e4f092304a68200a12a10e8287444388838b80e2007260392844c440f41a590d32869d469701a680d3c0dfe038401bd494cc10010d2c0e0e0205a4a65107e4e2a08028598020c816e1129c87444717072582fd139d897107f883532353d1a5c069c0378017e8263813bf0c3313560961060209c30618830d219ed0a9a1307469701aec0da40dfe0283214150cda866c4316818ec0caa05100310a15f50de8869026c907414882081e82fd13748200a1d050e868711038a81c400e4c0e3e083d881e84a7a19ed26380619430c218080c16060a025821a090d64869e0e151232080104b0480306f4832e832f80c4286510d050476438121a78354417f04a74253d0cf68d5e070704c602584100108600436081705ca42dc21d210e261d0a2260207a1d1e913f25c90400421a8217c205c253d0cf68696434ca34b80d3406ee035801c2026380619430c24c642584267809a012da0d2015f60d3407080d050602068f8682825821214250c10050e20074e074f820790bca092f05a705f58200217e8094284a0424301244205c2dbd269217620ddc8d2e0379049e899841a68356c499c3a541ccc285441d895c41bb90de08d2e034e01bc81c1c07012533048c129d098f094d04a0426186188200a142d0a1484e6027d881e825821150205c4ad42b9c1005111c0442103d061a46efa1bc10d34069c035e81c04991418691a9c86a8434d01a780d7a07020282a14190cda866c431d818b4310c17e80c06186608aa102e0c04060c0d0506a82617040044a7a1bc90de886f5469701a680d3c06a6035801a7411dc88ef422a822b893bc10010c34869603790383825328700434d01af40a0c8505426e01374081684f30c4306ee4378234b80d3806f2070701c0424f44a660bf418662286253a0b4a17620c0c1a0a129e84a84231011c00a4484b642b5825b8258412a125aa15ce095085734969a23780b4a05d843a521d2d0e220713038e839382052899f026884b68200a12a10ae692c20814a267c09a2125f025b21c991c9e8711038a83a3c0e2805ca42cc081e8200a1c750e3c8711038981c400e90081e42cc022f82e54100520be108b103d051942c08a2f8272050b829885738336a19b10ca60655030d219ed0cba0cbe0310a1a090de8869a0e11094f426581330258435790d6086b2469701a680d3c0dfe037a01c280c34867b4336a19b10ca606550310a196c341418850cb818361a5c06bb0a0d084f209b055c026d84a202bec130025b41b490da88d2e034d01bc80d7a127a0a070c2f430584b0869701b740dc605ba0ba7050d0a25061a4323124d834c06e082582118c205c484037941bb9241e1bc20ae685630981126a0ae70701434e06f0834d0ddf8281a10842834159428c415cd0a62142e0e221d06179e12f60d2c869d469701a781bfc06f5225f0401481184a8834b040b8253210b90e4487110e350400430d213c809e206214205a1bd50d3c1a760d2619920918048d20430c8f0c4304a8425322539092a048b096d0722094d0496096d0d2e1bfd049802fe04a682f205ec82f10118423ec178408e211f20c66189a080084cd02bea1b490da88d2e034d01a580d7a05054219021bc205c48a00a0686bb435ea34b80d3406f20380112f82002487c225e86f2437aa34b80d3c06bb034e92188200237f90e008d2e034d01a580d7a040b42090505830da33380c4c864c43a9a1c44757434b8377434b80d3806f20380912f824b04a684e7013980c4c84fd103d06d54336a1a70380c207908ba12da0c7028fe086604380817070142bea1a7036ac12d911be4526203c1d5623c61bb20c36862648cb91f38388871d8254215cd0c36862648daa1d510eaa846e038981c5408f0873c0727822fc0a2c45161bfc19b60d301bce09508573430da19f10e3a871e471f21c440e260715039301cac0e6c075303ae81c640e7207330285a19040c4c86320318810790a348a2f42510122c0afc0566050f212d90d068523236d04a842b9a1c750e3c8711038981c980e7204b642b28a2e860f84c98200a186d09c804e5040f218991c5e87180ead04014254233380c2205084398a1cc90e668711038981c540e20071a039301cec0e32072a071f01d342318081e42371195838ea1c443a9c11e108f8917b445f81184096c85e3424a01758217410050950857346670184408bc1103423c211f508380471046f8178d096c85c802b284c082b2851a8254215cd08f08a4f445f815c025b418851a5c1bca0d2c8d2e0d4105124289a195822dc45048b04105022dc10050950875343aaa1d590e220715038c01c740e440e4f071791548200a12a10e628733439a21c440e2a0e2e038801c981c7c0725040f21299129c8419229507310a1507110e6305134336a1b090d3037fe091643ae09508573439301cec096c85700a4b07110e4507110e7707314825a1c44393412a109f2046e0285211e1223488bf03a9a1d550e22071503910393c094c8494096d110f0c35065c0c430401438ea38f9203a8711038a81c400ea60724039984468094c894e42852106c0858207a0e621422195c19a609fa189a0c36864b0325062682f01029888a066c86ff066c830d22d7d16bc8592031d06218336219b50cb806520c4304f90a1504014238813e408f0881e438ea1c44388412a108bc041e423c2122c11be12da080284a84398a1ccd0e688711038a838b80e200726071f01c94209604a644a7220790916045e025b2263c23c4253d0cf685fe05ff0c2f820021869089004490807214ac212810b60205a1a591a5e8699434ea34b80d30069a034f035bc0d7606da06ff01ae80db206b0037a8425d213605de0324019b10cda90bc430e018b00c5a104d4283214110a9205a2465f89ef830d218850c7605044282a152c271410010c3484480224840392128040b434b21a650d3a8d2e034d01a780db40dfe035801bd4212e85de0324019b10cda8653084d818850c7405f916bd094f433da1a000d0212c2129e8fdf03ec84b08200218690b12058a07d701f91200a904d469706da8200a4200129c87244392a1c541c5c0e3e03a2011f5083416e208028419020e011f520cc16e20950847d423e2118008da12da0802906b025321c910e4a87150717038f80e88047c42158b6f8200a10a4085a047c45b7a38f90e2a1d0e0802871d0391011f10852129a0e208714438881c540e3a0722072781299129c84a8423ea11f1097c098f096d05dd032b066d82f102cbc2dc417780c9016ba080284a84399a1cd10e2a0e2e071f01c94094c894e42148125008f084be096d0401438801cd80e76081e4287013f808dc1496117c048d04a72186d0e448723438881c4c0ea6071903132166820f410050950847c423ea237808e008be023002079096c8714438a8e4f830da1c751c7c8711038a81d4c0e66050b4284219040c96189a080284a8444f8114023c41001129e87b403db01ee8081684b0434ca1a6835841001129e869606af0102d1f9e12c2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 12429 16524 == neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| neg 72 ||| pos 106 ||| neg 107 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| neg 72 ||| pos 106 ||| neg 107 ||| pos 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 12429 16524 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [27, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [27, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 27 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 4 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| neg 72 ||| pos 106 ||| neg 107 ||| pos 124)) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b64 : f 64 = false) (b72 : f 72 = true) (b106 : f 106 = false) (b107 : f 107 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 85, 86, 97, 106, 113, 120, 128, 145, 212, 215, 248] := by
    by_contra hno
    have : (neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| neg 72 ||| pos 106 ||| neg 107 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b42 b43 b48 b53 b56 b60 b64 b72 b106 b107 b124
