import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147)))))) (.fork (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 13087334531) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 20342374440963) (leaf 37934560485379))))) (.fork (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (.fork (leaf 90719172731011) (leaf 90719709601923))) (.fork (leaf 108311895646339) (.fork (leaf 1105927) (leaf 12645390409731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 1122313)))) (.fork (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247))) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245)))))) (.fork (.fork (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (.fork (leaf 118482109776547054372307076) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 1155085) (.fork (leaf 42332338626565) (leaf 42333143965709)))) (.fork (.fork (leaf 42334217707533) (.fork (leaf 95118293049477) (leaf 119691183116071077963448452))) (.fork (leaf 119691183188128672001376388) (.fork (leaf 1171471) (leaf 17043571204103)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 43431850270727) (leaf 43432789811215)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 96217938911367) (leaf 113811198697607)))) (.fork (.fork (leaf 113811198828687) (leaf 120295719821861886777966726)) (.fork (leaf 1187857) (.fork (leaf 18143082831885) (leaf 18143082831881))))) (.fork (.fork (.fork (leaf 18143082815497) (leaf 82208726765350394861289480)) (.fork (leaf 82209907356971112272592904) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)))) (.fork (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 1204243))) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 45631544647683)))))) (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (leaf 46731190542357)) (.fork (leaf 46730922074117) (.fork (leaf 83417800140907063963435012) (leaf 83418980840616371656237074))))) (.fork (.fork (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317)))) (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 122108149311589196837830788) (.fork (leaf 122109330011298504329281668) (leaf 1237015))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 30238247673863) (.fork (leaf 30238650327047) (leaf 84023517438318590189256710)))) (.fork (.fork (leaf 84023517546408279848181778) (leaf 84023517546404981246148614)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407))))) (.fork (.fork (.fork (leaf 118208171548823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486)))) (.fork (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 84626873552489231146975240))) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259))) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219))))) (.fork (.fork (.fork (leaf 2080595979) (leaf 3959676955)) (.fork (leaf 6107160603) (.fork (leaf 1812094987) (leaf 3959644179)))) (.fork (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819))) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10537361555) (leaf 12550643867)) (.fork (leaf 10671579283) (.fork (leaf 12550660251) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 1286173) (leaf 33537051025429)) (.fork (leaf 51129237069845) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805))) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))))) (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927)))) (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))))) (.fork (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (.fork (leaf 35736342749201) (leaf 35736342732817))) (.fork (leaf 35736342700049) (.fork (leaf 106113677910169) (leaf 123708011454623))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106113677893785) (leaf 123708011454621)) (.fork (leaf 123708011454617) (.fork (leaf 1335331) (leaf 21442960056323)))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 55528088969221) (leaf 55528357404677))) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413499013) (leaf 125905692565637)))))) (.fork (.fork (.fork (.fork (leaf 126945623585573977877397636) (leaf 1368103)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059360903) (leaf 127005875364007))) (.fork (leaf 127005338427527) (.fork (leaf 127550160291364786691915910) (leaf 31338833174565))))) (.fork (.fork (.fork (leaf 57727112241189) (leaf 57728185999397)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))) (.fork (leaf 1417261) (.fork (leaf 59927477723173) (leaf 90671650296583557193433100)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 130304812884139) (leaf 130303739125901)))) (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 131404458745999)) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033))) (.fork (leaf 35737416605713) (.fork (leaf 35737416572945) (leaf 106114751783085)))))) (.fork (.fork (.fork (.fork (leaf 132504104607919) (leaf 132504104607917)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 131177380490088539141456018) (leaf 103915996995733)) (.fork (leaf 134702859460787) (.fork (leaf 134702859460757) (leaf 131779851142528144019587220))))) (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 1499191)))) (.fork (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104730989123407757334) (leaf 105015642841239))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135801968418967) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))) (.fork (.fork (leaf 132386453901671256282153110) (leaf 1515577)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607))))) (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719513)))) (.fork (.fork (leaf 136902151184567) (.fork (leaf 106115288703129) (leaf 136902151184565))) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283)))))) (.fork (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))) (.fork (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))))) (.fork (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))) (.fork (leaf 1564735) (.fork (leaf 35738356211743) (leaf 69823350956087)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 4362592317) (leaf 4362592313))))) (.fork (.fork (.fork (leaf 4362592289) (leaf 8657575999)) (.fork (leaf 4362575929) (.fork (leaf 4362575905) (leaf 8657575997)))) (.fork (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993))) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))))) (.fork (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585)))) (.fork (.fork (leaf 12953559225) (leaf 12953559201)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433))))) (.fork (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55531042086981) (leaf 46734412128261)))) (.fork (.fork (leaf 55530505150469) (leaf 125908377182341)) (.fork (leaf 136617030286625992909299906) (.fork (leaf 136616439954784637960077444) (leaf 136617030250594996665729156))))) (.fork (.fork (.fork (leaf 1630279) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56629748359175) (leaf 56630151012359)))) (.fork (.fork (leaf 98531217821732469624815622) (.fork (leaf 98531217821735768159698950) (leaf 127008023109831))) (.fork (leaf 127008023044231) (.fork (leaf 137221566956385805480247430) (leaf 48933166964805)))))) (.fork (.fork (.fork (.fork (leaf 57729259987013) (leaf 57730333745223)) (.fork (leaf 48933166964745) (.fork (leaf 57730333745221) (leaf 48933166948361)))) (.fork (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768))) (.fork (leaf 99135754527527676485861384) (.fork (leaf 58829174317131) (leaf 99740291233317385788735498))))) (.fork (.fork (.fork (leaf 138430640403998419151503498) (leaf 1679437)) (.fork (leaf 51132458688581) (.fork (leaf 59928551710789) (leaf 42336231399437)))) (.fork (.fork (leaf 59929625469003) (.fork (leaf 51132458688525) (leaf 100344827939109294114947140))) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)) (.fork (leaf 1695823) (.fork (leaf 52232104534087) (leaf 61028197556295)))) (.fork (.fork (leaf 43435743043599) (leaf 52232104534031)) (.fork (leaf 52232104501263) (.fork (leaf 61028197523471) (leaf 100949364644900102929465414))))) (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 131406606508239)))) (.fork (.fork (leaf 131405532684431) (.fork (leaf 139639713815582235803861190) (leaf 139639713752531290929283214))) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815581685712470158) (leaf 1712209)))))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 44535388905489)) (.fork (leaf 132506252353743) (.fork (leaf 140243660158007591654981776) (leaf 140244250453817950360633488)))) (.fork (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 64327672078421))))) (.fork (.fork (.fork (leaf 51133264076821) (leaf 48933972254741)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 102762974726246480931749908) (.fork (leaf 121510330785941) (leaf 134704470319253))) (.fork (leaf 134705007206549) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 141453323896930263274913940) (.fork (leaf 122609976631447) (leaf 135804653068439)))) (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))))) (.fork (.fork (.fork (leaf 1777753) (leaf 66526426865737)) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385)))) (.fork (.fork (leaf 103971162662587912732344344) (.fork (leaf 103972048137830297584173080) (leaf 103972048137830297584074776))) (.fork (leaf 123709622509781) (.fork (leaf 136904298930391) (leaf 123709622509721)))))) (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 136904298930389)) (.fork (leaf 123709622493337) (.fork (leaf 136904298930329) (leaf 1794139)))) (.fork (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811))) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))))) (.fork (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 51132995575837)))) (.fork (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726983196) (leaf 139103322218709))) (.fork (leaf 123709890928797) (.fork (leaf 139103322218653) (leaf 143871470688569400049107100))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 69825364353055)) (.fork (leaf 105785658228184424664186910) (.fork (leaf 123710025162959) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (leaf 140202833862863)) (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 144476007394360208863641758))))) (.fork (.fork (.fork (leaf 123710025212113) (leaf 123710025179345)) (.fork (leaf 123710025179297) (.fork (leaf 123710025113761) (leaf 123709890961569)))) (.fork (.fork (leaf 123709890896033) (.fork (leaf 123709622460577) (leaf 145080544100153216969933008))) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)))))) (.fork (.fork (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851)))) (.fork (.fork (leaf 6778806339) (leaf 7181492323)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 7181459523))))) (.fork (.fork (.fork (leaf 7181459491) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 15369789635))) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 15504007363))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15504007331) (leaf 16309379299)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 15235309731)))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581))))) (.fork (.fork (.fork (leaf 57731139264549) (leaf 64328745918563)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093)))))) (.fork (.fork (.fork (.fork (leaf 130307497681061) (leaf 134705544192165)) (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455)))) (.fork (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311))) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639))))) (.fork (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)))) (.fork (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))) (.fork (.fork (leaf 66527500755017) (leaf 66527500754985)) (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601))))) (.fork (.fork (.fork (leaf 57731139051561) (leaf 66527500509225)) (.fork (leaf 136905372803303) (.fork (leaf 136905372803301) (leaf 147497805479605312215908520)))) (.fork (.fork (leaf 147498100627510491568734376) (.fork (leaf 1925227) (leaf 67627280851043))) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723)))))) (.fork (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68726792429645)))) (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 110016824881924623630630956) (.fork (leaf 139104396091621) (leaf 132507057823917))))) (.fork (.fork (.fork (leaf 139104396091565) (leaf 148707174039094307952623788)) (.fork (leaf 1957999) (.fork (leaf 69826438291535) (leaf 110621361578709332567834670)))) (.fork (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031))) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143362735) (leaf 140203773255855)) (.fork (leaf 132507192107241) (.fork (leaf 132507192107217) (leaf 132507192074449)))) (.fork (.fork (leaf 132507192074417) (leaf 132507057856721)) (.fork (leaf 141303419347153) (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720))))) (.fork (.fork (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)) (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643))) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 2007157)))))) (.fork (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 66528306045013) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)))) (.fork (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525))))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 151125025727869210456785108)) (.fork (leaf 151125025727869210456654004) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)))) (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511223))) (.fork (leaf 66528440279095) (.fork (leaf 113039213253971786519593046) (leaf 113039213249465437307715638))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (leaf 140204310323415)) (.fork (leaf 140204310323383) (.fork (leaf 140204310192311) (leaf 151729562424653919393988822))))) (.fork (.fork (.fork (leaf 151729562424653919393988790) (leaf 151729562420147570182111414)) (.fork (leaf 2039929) (.fork (leaf 66528440393833) (leaf 70926621139033)))) (.fork (.fork (leaf 66528440164409) (.fork (leaf 66528305946681) (leaf 113643749955258445950943288))) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))))) (.fork (.fork (.fork (.fork (leaf 136905775554793) (leaf 152334099125940578825207992)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615731) (.fork (leaf 8389615723) (leaf 8389615707))))) (.fork (.fork (.fork (leaf 8389615675) (leaf 8523833459)) (.fork (leaf 8523833451) (.fork (leaf 8523833435) (leaf 8523833403)))) (.fork (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411))) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599027) (.fork (leaf 16980599019) (leaf 16980599003)))) (.fork (.fork (leaf 16980598971) (leaf 17114816755)) (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707))))) (.fork (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084797)))) (.fork (.fork (leaf 68727732019293) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757)))))) (.fork (.fork (.fork (.fork (leaf 139105067180253) (leaf 139105067180221)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 70927023825007) (.fork (leaf 70927023824991) (leaf 69827243729007))) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455))))) (.fork (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023808577)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 116061638510497148659695712)) (.fork (leaf 141304358904001) (.fork (leaf 141304358772929) (leaf 141304224686273)))) (.fork (.fork (leaf 141304224555201) (leaf 141303956250817)) (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 4210947))))) (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717)))))) (.fork (.fork (.fork (.fork (leaf 4210951) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967))))) (.fork (.fork (.fork (leaf 4260119) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137))))) (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683)))))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4211007)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4325697) (leaf 4211015))) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169))))) (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4243787)))) (.fork (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405))) (.fork (leaf 4243789) (.fork (leaf 4211023) (leaf 4260175))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211027) (leaf 4276563)) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4227417) (leaf 4260185)) (.fork (leaf 4276569) (.fork (leaf 4227421) (leaf 4243805))))) (.fork (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4211047))) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055)))))) (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 4243829)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449)))) (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4292987))))) (.fork (.fork (.fork (leaf 4358523) (leaf 4243837)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4227457)))) (.fork (.fork (leaf 4325761) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424073)))) (.fork (.fork (leaf 4473225) (leaf 4424077)) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4407695))))) (.fork (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237)))) (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239))) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))))) (.fork (.fork (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))) (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863))))) (.fork (.fork (.fork (leaf 4489631) (leaf 4522399)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4407723))) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))) (.fork (.fork (leaf 4506031) (leaf 4555183)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419))))) (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4473271) (.fork (leaf 4440509) (leaf 4424129))) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))))) (.fork (.fork (.fork (.fork (leaf 4555201) (leaf 4424133)) (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4407755) (leaf 4440523)) (.fork (leaf 4506059) (.fork (leaf 4407759) (leaf 4456911))))) (.fork (.fork (.fork (leaf 4538831) (leaf 4489681)) (.fork (leaf 4506065) (.fork (leaf 4407763) (leaf 4473299)))) (.fork (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473303) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4407775)))) (.fork (.fork (leaf 4456927) (leaf 4489695)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))) (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4440549))) (.fork (leaf 4473317) (.fork (leaf 4407783) (leaf 4473319)))))) (.fork (.fork (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709)))) (.fork (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))) (.fork (leaf 4506097) (.fork (leaf 4424181) (leaf 4473333))))) (.fork (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (.fork (leaf 4555257) (leaf 4407803))) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807)))) (.fork (.fork (leaf 4456959) (leaf 4489727)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))))) (.fork (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))) (.fork (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 12080021515))) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))))) (.fork (.fork (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))) (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560))))) (.fork (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419)))) (.fork (.fork (leaf 14362435670) (.fork (leaf 745483) (leaf 1794059))) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 15033171979))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033524320) (leaf 876555)) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259)))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))))) (.fork (.fork (.fork (leaf 1990795) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11543928876)))))) (.fork (.fork (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 12214255635) (.fork (leaf 483347) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))) (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14227767315)))) (.fork (.fork (leaf 14228283476) (.fork (leaf 14362001427) (leaf 14362501206))) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))) (.fork (.fork (leaf 1925267) (leaf 16107044883)) (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675))))) (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (.fork (leaf 10201030680) (leaf 12550602776))) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))))) (.fork (.fork (.fork (.fork (leaf 113259898847256) (leaf 116558433779736)) (.fork (leaf 117657945423896) (.fork (leaf 10201292824) (leaf 14698086424)))) (.fork (.fork (leaf 123155503644696) (leaf 10201423896)) (.fork (leaf 15771828248) (.fork (leaf 131951596797976) (leaf 10201489432))))) (.fork (.fork (.fork (leaf 16308699160) (leaf 136349643374616)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 745507))))) (.fork (.fork (.fork (leaf 1794083) (leaf 1335387)) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928)))) (.fork (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 1990691)))))) (.fork (.fork (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 98967589650476)))) (.fork (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 113261241024556))))) (.fork (.fork (.fork (leaf 11543470124) (leaf 14698250284)) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108)))) (.fork (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 136350985551916))) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 113261777895476) (.fork (leaf 117659824472116) (leaf 12080341044)))) (.fork (.fork (leaf 14698315828) (leaf 123157382692916)) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196))))) (.fork (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 12214558774)))))) (.fork (.fork (.fork (.fork (leaf 14698332214) (leaf 123157516910646)) (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 131953610063926)))) (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499))))) (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13825065019)))) (.fork (.fork (leaf 13825957966) (.fork (leaf 14227767355) (leaf 14228611156))) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531995) (leaf 15033172027)) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179)))) (.fork (.fork (leaf 1532011) (leaf 1925307)) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139))))) (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))) (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13825065027))) (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14228676692)))))) (.fork (.fork (.fork (.fork (leaf 14362001475) (leaf 14362894422)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))) (.fork (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))))) (.fork (.fork (.fork (leaf 1925315) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))) (.fork (leaf 16644595832) (.fork (leaf 113263120072776) (leaf 116561655005256)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117661166649416) (leaf 13422518344)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (leaf 131954818023496)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136))))) (.fork (.fork (.fork (leaf 117661569302606) (leaf 13825171534)) (.fork (leaf 14698528846) (.fork (leaf 123159127523406) (leaf 13825302606)))) (.fork (.fork (leaf 15772270670) (.fork (leaf 131955220676686) (leaf 13825368142))) (.fork (leaf 16309141582) (.fork (leaf 136353267253326) (leaf 117661971955796)))))) (.fork (.fork (.fork (.fork (leaf 14227824724) (leaf 14698578004)) (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 131955623329876)))) (.fork (.fork (leaf 14228021332) (leaf 16309190740)) (.fork (leaf 136353669906516) (.fork (leaf 14362042454) (leaf 14698594390))))) (.fork (.fork (.fork (leaf 123159664394326) (leaf 14362173526)) (.fork (leaf 15772336214) (.fork (leaf 131955757547606) (leaf 14362239062)))) (.fork (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 15033172059))) (.fork (leaf 15034179680) (.fork (leaf 876635) (leaf 1925211))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440))))) (.fork (.fork (.fork (leaf 15033262176) (leaf 15772418144)) (.fork (leaf 131956428636256) (.fork (leaf 15033327712) (leaf 16309289056)))) (.fork (.fork (leaf 136354475212896) (.fork (leaf 16107044971) (leaf 16108052592))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419)))))) (.fork (.fork (.fork (.fork (leaf 16644923512) (leaf 16107069552)) (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427)))) (.fork (.fork (leaf 16644989048) (.fork (leaf 38924746820) (leaf 39193231434))) (.fork (leaf 39327498320) (.fork (leaf 39461732434) (leaf 39730249820))))) (.fork (.fork (.fork (leaf 39864483934) (leaf 5702213)) (.fork (leaf 5784249) (.fork (leaf 48189956681) (leaf 48995361355)))) (.fork (.fork (leaf 49800766029) (.fork (leaf 6161127) (leaf 51277341265))) (.fork (leaf 6267475) (.fork (leaf 113) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x168841ffc0fff2d1981c900e8a076e03dc81f880fd4da2c6d0e968cc09d22ecbb3630ffe07ff81e850f4cda1c6d102266ece443ff81ffe5a2103f883f680fd4da1d288ea28b80a30099eae3704d0b4395a1c46470266ecff43ffaaf0d6834b432899eb3910fff03aa83a981d2e0e9a072b0383c1d5e075443a703238133d59ce1ffe08da04cf167fd5d968c8e03f403f581c7e0740076b01e841ed40fbbabcb564f4473a309d1ffc04d02ce9a2b9c0ae80aeb02bb038e80e3c073e073f83b3c0ed207a003d903ef80fc808ef023d030bc1d4c84a22c36a15a0a7f88ae603e0a14801f9c855129fd2216c10be10064324033ec1a0c068e029f229edb38a899eb27689de038801c480e680ebf079f81ea01d3484a2121ad86d846d012780861670e148c05f20ab50ffe07ff966c00e48074503b701e980f7207e203f5366d50a302ecb4275511dac9da28b8a23a84ea0d0ad1a282002239d1ffe59a44205023e811f60e3f439081c98191c04d0b0d50c2747ff966750c3c0c3e03f42323acc843ffcb32c0fd603a003b580f420f6a720b0c8e2cc78239db32288f7b3212e3b0268593b8473a309d15ce0574057502bac0aec071e039f039fc1d9e076903d001ec81ece0fbf07e381f9011de047a06178134009d0596e42b401f050aa2315a69e6965bc0fa0856e1f5d0520a7d7595103e0a1544b2a43a6203e4a5298293c596207e72ecf16e7960a2b2b28ca6432a21920192e0c8f0345019e02b22b8fa1134844c443b010f00ef0d82845c3a432910ba44382c8a1f050aa20ad702b503f390fa0d1c503e4ad1d8442e221042262192008800cce067d88e6868a4960c059304d6425e41645184e8ffe2c6322cbc0b300b9a05cd81738173c0721072301d081d0e0eda03d203dbc0fc00fda43f7030b80c3458c9446d01278b22e8568021803e1d0aa20ad726f6815a81fbe8f9768e287d2ac8283f7d086059092c888686ec87415481f2ecded1f0f0f8766f683e5d294c373c62dd0a9f02a801544ad8ae30e09d4590242a88f878473a1f6508603c2b2c6d01f490adc58e343240323c19740f8766f683e5d0aa414a60a4f163ad10ec08770cf5823f96286113211348ca7432a21928192e067e171f22e1cacdc100111ce8ca6032c8c5ad089888df441f81244cf9c100111ced8ca044d2113110ec0877021e067ad0c90065903390237d09f0083f02489a08a97f065483aaa4dfca79d61b60b228ffe2c51216640b340bd603930393c1d1c074803b801ea40fca07f16c5a215a0b148586e1d5f58b00757a1288a8c161b611b458a44d0da10c01f6e856e03e321f510aa205201e158172429b555810aa21f1a0800859147ff161a9146c0a37028e02cd81c4e07150735839b80ec4079807b303db80f728f770204161f4b10ad886424f013a8b11085510f5907ac4218d1bfaa0d586f87bdb62040e9c8ae6b0df08da024f0b8c8442561da0ad0586f446d01278b0e00f7b57191487141cc0a9f02a80154461683d6e15ae1eb20e9c84a22a30af420153f409a0800859147ff16075128c04a40252812980e120e1603960396c1d7c076103b401db00edc8edf2c24a2a7c0aa407644763361410c1404e9a03f04322c100afcc1d2ed1af081d8128a7f856110b06084e80274946bec18c15a0b062d81e4667a192819b6582103b225298293c58342c14085810eb48ba6021e04c09b9e01dc915ae3b1aa8c23a5eb05a0e976a005461824f03b190aa204312c13d81eaa1a05ea8473a19a527129772464d01244a33c154008602bf30218142182002239d1ffc576a4433810d010d40436038301c280e220714071d81c880e488e4e04030101808ec04782bec038b90aa257f10394b5ffd0ad00ae62bbe210c4707c10c856048ca74325019f8afe807186bb60383d094404ee84b514a60a4f0dcf0acdd5fb50ad00ad72be6baab82190ac09194c864803450564409d205915581232990ca8a2c603240325c19d60d2e033c01a502aea0a6b51c68c1e854f8eab10aa40e2e6bb60383d094457ce42b40abfaa0c4aa9ebe143ffc0ad257c61581214c814ce5225552b0ca64653a19200c94aa7a08e887294277010c85604cff12bbe23299194e86544386219200c940c97067f01a200d14067e068f019a00d0c160c2bc4a1398af088e1e470da17286e7885e5027c81ba91bac8dd74376237691a760d3e035001a841a8c0d4703570366c0dcc070106ad0369c1b7e06e406b3037f80db806a2028d31e70140c243e09788fff138922b6914be685209cc0e1e470da5cad09f20a07050311dde2bccac099fe20ca64653a19510c90064a064b81a280cc80668033c058300a6c8a6b42909843824f010c58b9c100111ce8ffe2b8da226c089c089e0707039681cce0736073f03a180e8a8e8f2b9095cb1153e0552039c35cc111b4049e021895cb809d008db43a5304f90cb28cb75073019201934068a0334819e42c1837412b9aa15a81cee8e7a589dadcf10bca06ea46eba34ec0d40070106ff146b587cc164514d6853658e90c21059bc39590945409a08620ad7a85d5722446d012780e7084312b9181d2941cc374184b50ad7a86754611cad0568039c2154472dc84312a17315eab39a2368093c57116b89a3e390aa25543342f556042a88f8eab6395581153e055002a895074ae040ec707ff01f150f840f3607ad0cded65f03e3e1ffc060a03e2a3b1c1c5e0f5a039c81f080c28853919eda3cd8628a84a10ff325298293c06b143592359d0d688d3b069f01a841a8c06e606d781b580e0005382b6b21f01160c0b1b6b6f05210d2dc1649adaad6d8452d815302b1a9ee61636a3a10a9d14890c2905390358a1ac91ace8d3b069f01a840dcc0daf036b02c6d0a7014ee42ef0a9a82b415b10d0dc1544cf6413a8ad74554312f0a10c0839414d529e695a102aeb5a6e0aa256ac6a94a323d192c8c9b43240325c0c9c0d27069781a304bc294d5ace953cd12f0b5a102aea569b4a6aa1a291a2e868c43240325c0c9c0659032f0326c0800d69011cf04004473b5a350c900c8f065d01a28ace8869643270197011be8470422ad3ba8613a19c81a4e3a0a6b3a2307d10ee53c8462b84f882002239d1a5c8d2f434c21920192e064e032c8e829192c0cbf046fa21d810ee392810351575641f0ffe2b3381c940e8c0eae4251143a01ffc50832a3223e69153f57c6aca4566143b89594d153e0552854556572b1422a7c0aa00551194c159650e2d4eae1d3e84a267b7072803a4957d10aa157c61c2f5946a8ad44820e5c54610e990ffe07ff81fa00fd207ea47eb03f5c1c7e072003a001d041dac0ed703d081e881ed40f6b07dd81f78abb20591594222858143419836ac4232e90cbc843c27f8a1920192e0cce066d0345c2a8ab2860a6a84e7c59bc3ff81ffe557f2af8958480fd207ea47eb03f5c0f4441ca2b0a1585da83e960c02190dea194243ffc09a0283da7730fff2af2aecb87ff158240fe20746075723e69094450836869aecb823a23238ac00890703a201d24755e073942685459aafa157f109445165abef0756074d81d410aa404d0a8bf04a22a30b457aa0fc1d610f9c8552a8c305422af622f58839450031f1d0fff2af0214605d96d5e4464703f58a8aa3e1a1ffc04e9288ea10c83e2c3ff8ab7a42a22aed81fc684c55760a34884322e0706146ae8a18a00c52074403ab2128aac3557350f520e9b42515596aae5a128aadfd571ca8b054692a30d5bfaadfb570d0e9007e5a04d55c02813306b43e1506b439cc3abc835a3a7e09380a1a0cc1a1979192e0c96068b956b18544061447ff956a10c50062903a201fa5ab0c1d5a1ffc0eae4a22852ea88ec3ffcab40874803d481f941fac8eaf6813545887ff95658ab360f6b0268558f82681563d0f680e6f2ac30e9e823a23ffc121c0e6a03d123a6d835b44ae1ffe558503a081f782974558868544ff19901a2e1d8fb5409aa24c52e8a32ad45503e101ce4a257514a0802847447ff03ffc104c08270242812180e408e470392a393c0e500708464701288aad09983432f2325c192c14ba2ab0d195aab101c650aa404d019bda10ca9cf506b4717d5154717c3ff81ffe08da024f154990c1404ea2aa921c811c8e0725472781ca0191d5506a96ad54d428c0323808614476aa948bd62aa18f8eaaa3a3f78aa861f121ffc553d03f881d1aaa142b5ea33410c285bc1340086041ca1e15d5388268010c050003c2b2a9a148b0a8e0b1df55f9d44882c8a309d17ae05ec03e32100115ae05c929e921839a66c29ae0800842e0216081a82c8a309d1ffc0fff1765952f117ac0e4f03a401dc00f5207bc03f283f78164e0596030b018640fe28fd647f3a134008e8843020e5013a0785620e603e3352f50aa40f9b58efa3299194e8648032503edd191e0cba0330819f81a1e0d1e2934153a96e7885e503752375d1a7606a006cd81c041acc0dfe187ca16200b0845bb121f0ffe2a71017581df4b13b03ea215a80a407bde080088e7430a23ffc087854c5047f212400882547b6a6301f5115f4057e182aa1a801bfc0e06187ca1600160e12e64315214a80be809fa040d28f50633415a8c9b4122009ec194f2a3da1f510b083055435030f9a951d39e87ff03ffca96c07ea68d1210c49a1d52d008614692a964d45b1f1d546e02180a0009fe204d0291581f10a8e0854207638afcc63be84e8065321920197406620337019c00d240739077721f081e6c0f8f47178cf54a9248b8705cb0c83564025c4ea4dc08e743e0213480f0284f92a3eb521011fc84882a3da16100a0846060a3504410230827f861120496426f216045ff43c6d268a5cae08e8890f632581ac50d688d3b06a301b981bec0700284b058eaa0f83cda9cf4f3180862545c58efa13a1a3b413400e72c1ada8b3049e1e63546287ff15184757410c6a2f4128aa24c2b7c7dbcb8ce9dccf0ac09d541d609d0eeca798c0431a46b0432a77307482a248eaf996b215440b920432a8950eaf075303a681cac0e9f571a015440b924dbe79bf3d0884fb0ca64653a19510caa864803250325c19340caf065d0199419ce0d2e0657019840cfc0691065b01a5019d54a12294a17a60aa20e7a6a170395915bf50960b22849e0275011b9a8468659465ba19710a42ba0e09443d08838d049e0275010c444ac237a1ffe14c31f0d0ffe07eda3238cc041d3915be1ec2080088e7596b3500908120434043501c840e4c0e0f558122b980ae40ca6432a21ca50e348648064b81a280cf01591768d53ff474ba2b7c3b34e5b8a79e53faa7970ea642b907d08473a309d0a4053d942ba02bac0aec0fc7061783a9915cc0fce69f5a12f8099d4f321ffc53e01da3233bd0c94067e06838347814f6855a42f905d687ff05645171c068a4324033ec0d1c8e4e730453d3075782678785628006ee90ae604cf0f0ac7a5614da0eaa8adf0fb304be021e3a7998baa15c815be3e7e080088e743452345d0d188648064b819384bc286590330019781936194f325b192a11fd0fff29cf21270093c0a1a02870a000a75e0fd61dd90f86a9d6b45943a654e90a7528e6f29b407aea9a314bf17a1033db4757bbb28200a11d1104e048607278eec99bdc100508e8d33045c394cb9a6f688260413821b808700486072781c65a71a899e02740a00298c41c210944099e1e158a000a708b37b5dd921396985d44bd0e54b73c4375250a51a7604fc02ec035fc4c741005a6e08414039701da80ee0537203a62128a8b2c267809d14b1aa6ce8e6f03de01eb91eb4d368427402679e035469874f54d790fca15f84373234ec0dd4373c07e7b28743e154d4509ca050c027414cc5751214a61b9e013a472748fe703aca1289d9d42678785628002999b4d18293c14a6296025741094453441d5f07481dd90739820021645184e94a61b9e14b6517ae05ec07f3a1f1915ae0a6b4307214d926480d27429113aa87cd839da980439da97e54b7ca65a099ea349532743e5257e10dd086a1037b25bc84cf0f0ac50005320438b039bc4a6c1eba0802847469842209810dc0438038cb4c5c776438be09ca04e803842128867b684a22985944bd0e549aab4e8824310a0fc5644139e3b4675235303439caeec909ca04e8751352c7297b14be4a5f888daa5b30c97065b522e83a821288838d452e09ca51a502748f9e830a25278294c05e94a36852510bbc31ad031524f840e008d46035a0620061688b1f45830eec909ca3d671f35a13a8780a1d4a1ffe0e4f03a401f941faca5361f3752c6296b2eec879b54b1c77642536296693fc41f1e8eef5073149d83e44535428b80eef43e4268e8310149da4a6c1d96170e52a42960256fd28b821c41d8f0592430a256fd28b821c41c9d218281efc949e1dfd23bb90f808a270c4022efc160c06b2435a217a11a7c0d4605d7817600e08070013dca18a916f418fa35ac3cda57e631df46532329d0ca88655432401928192e0c9a0647832bc197406650673834b8195c0661033f01a44196c0694067514a250f5234761e6d525e29368d1d81d8e52804a6a825dd0978c1dca48b4ff10d44949e81f74bd6744ed8f06a93b0f9ad7ace89db1dcf31a3691121bd10dec8d3b035081ba0a2682c7e13b61e060ee0526707f3a83987ace89db0f110fb7691701f51351222ce51ad234ec0dd086ea7cf50b87292821dc00f8cae3e47dba2b5c0ad40fe743ea21728172c20e6083aa35a9a3b03b1c641a84bc5900949140f028f1b47c7a275841ccfcc20b228c274aba942aca09e0510691d22c980b740c1b58fc0c1e82002239d09689350021131fa85eb01fb809d052301dd90f8e98efad1d87c742b58322e64da15af41d60b248b47038b01e640f700f7aa23d0648067d83439452c68e83100100b42c822ef81776899a08008591451b028dc0a380a3a038a839b80ec4079807b301ed81edc0f770202810200b280b2e2902a13a8133c07ac456bd1bf87bda267809d051a803d6346fd0ad40f5e43d8347141eb6c70e28f9210f01134cd4643500c15513b63bfe184e8ffe07ff947604418844c444d2882919768441043b819200c940cfb068701a3819fe068903481476d0c2a058205db8a8f87ff03ffc0bac94aa11ce8ffe06532329d0c90064a065d033f81a3e067e068f14725088208fe443ba5df87ff11cd1552aa9be0a9305521c26a5278294c05de1b9e05e98473a14d119dc8678433ca1920192e0c9a0328832e80ca80cb711060113111be84910885077245730e97830a22c1c0b10062a427e31318251083983a741289e844d0a9eb3c3ffc1facca121ffc07f1039281d181fb40fe668cb83ab9a33004e8a23b0ffe60db0ffe046d509c87ff01270093c0a1a02870660d1974865e43240325c19dc0d1728c2944751fcc84ee1d5d514628bca2a7c0aa2517f68b2d14d83ac03a6c0eac0e9e075381d319d0545ac1d5e075503ac03a6c0eac0e9e038403a9c0e980e5703a8215487764c2d2a294516528b121ca00e923d080f9d0e1703970f4203b2d4539a2b4515e4727bbb29e84107190f94079ca04d0401423a2114008a20907024201d100e900e965d578d409170edea229860e2f039c8f42213d439181d0e0f6f1e7b0f9782c8a309d0a840550289b22e6c0b9c0b9e072303a1c1db407e003f7018680eaacdeda257512928990e9f858381611e7dc3b1c1f1c0739a25b0e4f27f88e1a83e1038bc84f68f36a04d503445eb0393c0e90077003d481f941d5ed02682c3198545732ea89b0987be87ff03ffc0fe207f2039281d181dbc07a607a701ee40f7407e207e303f681fb607ea686d215a01ffc50f00d0ab43d9093c0a1f0cc1a3ab91974865e465fa15c80c900c97032701f151f4e8d27068b81a602b22a6f61ffc507d07ff0a000785650750f8b050e2843068551ffc07c5683d9439c1d5c8adf1f6d04004473a3ff862be88df423821180108c0fb642b703e9d3db88455336350a2685bb4351099c050e283a5081a8695081a83e07c582a80afcc500050b9424f0c77d194c8ca7432a219550c90064a064b83268195e0cba067381a48195c06610348832d80d280cea2854506887ff106603e2c3ff8a164849c024f1426c75742678a14e8ffe283e8a00026869591a14d044002208119988ec53555e6c3ffa84eca00078561343456bbc8187ff0bb2c1fccd091684b83ab909443d0807cd21540a0761f16093d424a0c288c264309231792b24267e84743ff8790684ce0ef9040047ff02678a10c304e60e501008a10a1f161ffd41f62c1815f178850ffe1e840eae87ff0bb2d0f8a8551a0f905510f8b099e797f0659465ba19201934068a033c85645e40c3ff80aa007c56836abb2d833084316323503b4218813a0133c347663bf04004473a31f85d9684ea0a6a812f112eec1dc282781441a0b008fe42448532d0844119a11ce85914613a23a829048615062b8306d0b742ffe080088e745071411511d404920d17a236d15ac082e08b308e742c8a309d11fc85014ca78185418dc0c1b45ab0be6a0cc026780864308168188f3187856160c17613043d7e8c143014343cc61e158afcc9fe225694653a19280cc8160c7e6950104272813b813b4501f03980267a80e43b190ee485c97e11077e280ca10c83c0c1e05a02c0f07a02b4d441ef73d36280921e21f85c3e5c96603e7a09a04ff045cd03a180ed80f4707b703efc1fbc07cc43e2226788394160c0219103b857e63c2b1f34a286809cc31df46532329d0c90064a0647819940cc8067e1fb3a12f9d9dc10010b22cfc54252012940e58075e03b083b3c0ec88ec6421913f85170e099e7de5099e15f9825d90974a7d6027301dc91d6e8eba4b7c237d90df88dfa469d81a801a8c0d3a06a7837ec1b3c06b016550185158a2050212d4218a90c62146a11ce8c2766fda11f813be04f00278813c81ccc0f2e079783d181e9e08ee023c81860186e079a479ba10c80800b34f450f828680a1c4f6545c382f1c0bca4f8667c3ad1d87f5004bc44bba25589d2c852a0294815109d92ab02670a019200874087603ba233b81034bb460324a3ce90c940666025a226dc0efc84f9045d8263d556c86a00d8334769df3047447ab2f5296e7885ca0375237591bae86ec46ed234ec1a7c06a00350835181a8e06ae06cd836e80dc206e6038081aa01ab40d6f06d3836fc0dc8070406b3037f80db806a28f413476275e93be41eacbd4a425f13cc10c900cc70667033b819f60684034713d149ea404bc45352510cb3243ff82c1885c802e3034590bac064a067f81a409bbc4e54422002edc2a4c3ff80a54052903cf33cf10b9005302770217592dc43ffc0978aec252bf0510c15b4cee04d0a216940874259643503110820021645191e0caf0338033f80d10068a068f81a482c184f0c4295014a40f3c8bfe040d2231c166e84de043b016941e2cab0252cb2181010fc06a003092361c1b3c0dfe128cac4410a0409874b5b0ffe277e233bd0cf4864a0327019f81a3c066a025e225dd28864e5442200259c176f373214d48522171bce5482c8a3ffc0b923fa8025e225dd9dac4ee943240323c19fc068803450c7b80b043443263f0cee067d81a3814d49443029093b81088009675393040047ff820690c928c9b4325019380d12068c02c1345287ff814a80a52257e2764a192019dc0cfb06870ed1815f44ec5421e053e8647819940d1431ee0969059147ff03ffc19f60d0e034702be8341a29ee08008474673a217247f5004bc44bba25589d2c852a0294815100f3cab02670a010e810ec07744803220690c900649467701928768c0666079d212d1136e077e427c822ec556c86a0035c036784a52851a424ca6cba7468ac099c28043a043b029dc0ee88a6a49654e278220022389c064e8503ba291bd12ae0a76551704be273f829a90a4405210bdf10068677233bd0c90064a0345040190cfc3e0e429104d410ad293261eacbd4a6726211000a884e5442911397d19dc867a432401938191e068a0335058300978897743bf2c7b844303c5a14d4960c42e3034590c940658033883498118e0bfe026f221a8200220690c928c9b4325019380d18160c6d6504005581210e810ec0a772713a1920199c0cee2718a14a80a52081a4324a326d0c94064e032c019980ce20d2603460231c17fc160c026f012d04bbc29a92c1885c6068b2192819fe0689034803ff81ffe9352191e0cfe0345040192c18083e0295029a90cf4864e0335012f112ee877e58f708b7509f20f1642c0176e82c8a10f056048ca64653a19510c90064a064b81a2819b606780ac8891bd14ec05d4112b8a6a866d2336d0c90064a03450401919de1591770505914613b370d165e0b9b02e702e780c3c0742030d03e5d1f0e843204cf010019b944dd943240323c1974198318efa329d0c94067e26ee815250a54081a443b4dcd820021100533c4dcd10350ca6067d895a51274093b0cc1a32ed0c94068926e62a678335c852214fd0fff02c1054a867f233fd0c90064a0653032ec330695a68f96860a25cc931ec943736f6798d09fa080088e766a42205c08f80e8e04038203811d60738439d210c87a58099e0274839e908e885914613a18519acc86a0069f8357c1b1c06ca06db81b809ae6090f4358a1ac91ace86b4469d834f80d420d460352835fc1b3606f40354036181afc070016550ac8c0c548c56243d814690a040732426a135d01cbcb2350398335ed0c90068a069704b0d166e8bb60c410cce0677012f1768c0956073ba22ec4d7d32d93f7c100508d005841638011c908e284154427904690aca8d6e42aaa2ae98c8411d10c288d66035c0361c1b3c0dcf06f3837ac0e0a090f5365a11a00b080504043f0163986a4851a5576a18c8177c043c05e7a18f993da8e5e45d781ab9268eb1da99c2cd449a7f0ca666a18ca782e4c7d383240192819fc067e4fa708e74613b33a90ae80aea02bb03f1c11de047a03e4a10c8133c047453ec013a4948234761f2a025dd097884b124b803c7d99d807786679a10e89a22090f5294a1ac50d648d67646ea1a801a760d3e0350834fc1abe0d9b037a01aa01b0c0d7e16552b238200a233c9a0086a0069f8357c1b1c06cc1638011c509c2841544d3a20f811762ea61da307d0830a21af81b0e0d9e06f5837f80a3484fc031522c3856468bbe24efaca09581211005d4c345a1a292f8e112b4d10a08784bfe68bd099e1e63133901f36159102194b30a0d6a172455e43ede298687ac03e081f184fce099e264183bb9996a843a043b021dc99a628002fe30474442d067cd4ae6849003500243d1a7e0d5f0358a1ac91ace86b4469d834f80d420d460352835fc1b3606f40354036181afc070016550ac8c4fdec8dd426427c0823a213a483944cac4350035981b3c090f42822c06823a234fc1abe4c90442b852e991fc08e65429a243d10fc088f0358a1ac91acea958069d834f80d420d9b037301bd01b0c06e406bf0ac8c91ba8b0f57bd047463f801e0509f2051a46cda34ec1a9e06b106b70b2a8121ea6cb585d043c263e213a42974a81b44478a5603e0413a55e6c11d111fe0488263921724298687ac03e081ce13f3c100111cecc05440b81138113e047c039b03a38100e080e039c21ce9961c4c18028d210050a0a04322580039e9987a0e5e421e01cc155da8502043f131310d400d5f06c701b2811cc847142348420d106f24d20802853902230353861ea843e420d020e811cc86ae46af234ec1a7c06c60364aab4830a3308d0d4006b606f5837f81c0c443b4315216200bb04ab705e7a319917be4af1073ba2fbc984e08e64238a11a649a416490d5c8d3b0375319d8200a34fc1abe0d8e03650239908e28426084081055903e1cc208028d9b4367236791a760d3e0350034e80d8c06c906af92c0011cc8471473d2109808d40415426a4ad5a5cd12ffc298687ac03e08a9fc3e0410ca5fec110158151f4c9660cb3f0473a1649184e8ffe25e2a15d015d4057607e3811e8185e099e02749290468ec051a5f2a0366d0d9c8d9e425e225dd1a760d3e03500255809620d3a06a781ac41af606c2036301ba80d8006c906af8b2a87c86899a426521a29178c0bbb04bda1920131e85a4425f033ec0d1c043a02d2bb7c82c8a309d0c28899e20772afcc78560bd702f602f6c1f6ebb461455813a40978c03843ea2847912ac064802bf022dc0ca88670064b81a5018368509249d811c50f1086ae46af2357d1a760d3e0350037ec0d920dcf04db216390bf09b22146d28660802847442c922e1c178e05e5250e223fc09104b0d25bd228d814760a3f039b03d9c0f7807ae47ad210c881dc84ce0287014300eecbda604fb83d7d0a34bda34a7386cea5938239d0b24c7d325aa2215c086414c343e08267829748c8f464b21920192e0ca6032f023f93306044125948225d1ddc843a04fb814690d9c8d9e469f01a801aec06c006af8263d11cc85ae022d022d825852d08298687c103e30267809d22bf303c0a13e857fe851a46cda36791a7606a0069d0353c1abeb2aa8fa64b30659f213ea462c14691b3686ce46cf234ec1a7c06a0069d0353c1af606c203600357c59552cbe0f932976965a88b6918b04014473211c5084d2c4a099c043c112f4b000200a39e9961c051a46cda1b391b3c8d3b069f01a801a740d4f06bd81b080d800d5f0238a239959540469020aa1068106e1b16099904fa0e6104004473a13f80a224ab542270227c0e6c07384282810c81cf4cae195ff08b60e610614428112bb10d400dfe070309ccd0c548588063322f7c95e20e7742fc073082b48ed190a400cef4a268ab782c921a901abe0db7037001be808e288b702aa9138516f41822080284692569a1a801a7e0d5f06c701b28082a9081022d02399106e09af0e61040142c921851088c06a9035b01af81b0e0dfe070309ccd088a062a42c40319916b627b942df0265d12f6cab7020ab24d01a748d3b0357037b82138239a08b4087a123f08e742c8a309d1ffe47d325308530d1eb407c103e30267809d241ca23f82215c10bc14ba4647a1925192c864c432401928192e0c9a032b019d01a0c06840693833180cbc0d2f03410660c11fc957502882110450a6843a021e03bb90f808554253ca22fc08d40496478da160478f8862042b62316818ae08ae060da15710bfc4f2a0b2484724357235791abe8d3b069f01a801b6c0dbe06b581b000e04098f42d709ee50a0a105b45bd02dec79f60c6645673209c48fd2935949e0432252e03e6e50ed06b50b228c2745eb817b017b628ab027482678423c8fb7465324fe649dc239d9492309e11ce8c2763e9928ed15d4057607e3811e80f92899e0274810c868ec3e5404bba12f10a0449701e3f0614650fa3e6d133c04e902190f0ac57e63b46025e21f5112ac057e045b811c50d5c8d5e46afa34ec1a7c06a003c4237ec0d920dcf04db216390bf0c13e086441ad04cf3cdfa50ba28d80e6c0f6703de45b18200a11d10b248614429c924c10c4249c84282839e9160e49d824ef927ac121ec9ed4357235791abe8d3b069f01a801a740d4f06b701b080d8c0dbe036481b881b9e411a026a0163982320415457fa9ee511740b5b02d70136839841005927011ca0d6286b246b3234ec1a7c06a006a381ab80d500d86069f8b2e24c2d25c9181c063e4703a34ec1a8e06ae5971046a023a211181cf4846802348243d0d648d3e035401af01b0c0dbf208c8111412dc266a8fa6099e02749266d10ae0432042d052e90f820c8f464b21920192e0ca6032f0660c0a0a047464d3a1f01160e04680487a1ac51a7606ae037081b9811cc853902c722bfd11761e0608e884724357234ec0d620d6e0487a1240161c09374cf9821f844bd2610298687c103e310728579a2bf323f801e051ddc8977427c812c40a348d9b46cf234ec0d400d3a06a781b081abe2caa133508e74613b25a115d4057607e3823bc08f407c95a3b0f95012ee84bc42588141492e00f1f47d722c1c08d525b259ce8648064781a298f7430380c7c84e44afa0705a0e50f0ac768c47f642c8a1649184eabf31f34a12f117ae05ec05ed81f511f6e8956145582c1c63bec038432a21920192e0670034a0306d0a120788445d924ec08e286ae46af234ec1a7c06c60703886780d92063e460702de809a827b945ad84da845f811a809bc1e5258e0493442128213a45541005088c04154cf70866a4361225c8fa648fa442b810c808e887c104cf0216829748c8f464b21920192e0ca6032f0660c921a090f4358a1ac91acc8d67646e834ec1a7c06a0035081ab80d500d86069f835f85954cab20c2884900cf98225d10fc48fe435001af81b0e0d9e06ff013310a34862a427e097b86af811c9119c3cc40f03047442c932358298687c103e30267809d241ca15f98af3412ee84bc477721e05096241dc246e813e41e36890f428d2233c916a0d9b49b5a34ec16f406f8181f06144358a1ad11a760d4606cd81c012b3411d10c28899e027492308121e86b1435a234ec1a8c0d9b0380014690c5489f6246281f263fb5230c0f1106b61f8f226211ce8c27424812269914c8aea07e3823bc68ec3e5404bba12c41f5c840142340161086a486a0069f8357c58e00472420aa10948234899a435ca1a843624f0ac835abb4607dba1f5108d0058421a921a801abe0471445d878883e483e6de0343c1e0d6c100111ce844e044f81ce108640474430a321e990f6062a46fda1bf91bfc8700469d834f80d400d46035701aa01ade0d3f035a0b2a8121ec76323b2093784fb0730823a218510a348d9b4368234ec1a8c06b106fd81ba4121e862a641e11d8c2c74100111ce8474430a213f80a2205040487a1ac50d648d6646b3a1ad11a760d3e035001a841a8c06a50357035fc0d900dba0373037b80e0206a806c3036fc0dc80d3f06c7036dc1afc07001655018a918ac481d42270227c0e708432241e01639161e8502026a483482bd02bec1ceebb464290015a419de944d156d059242c40319916b627b945bd016f816f6099744bdb209808e28ace455d85558200a2b1808d20415640f82fd91175206e12bc045c135f47d323f5481984732107055fc239d184e853902230267809d247fb4575015d81f8e08ef023d01f250f82b4761f2a025dd097884b104ab01408132e8f1f44bda12c859ce898f4324021ed082c401a83943c2b23f82ed188fea0f9b79bf427e43ea2501418cc85f80f1114c343e30afcc12ee84bc60ee13458613a215c08e488bf0219013a4297487c103e301925192c864c43250325c1934067106978337c0c40c7d4078da11a83e042feca32410010b228a37028e01ec8080a04081f8c87ac8200211d18ec48817039b03a380e70874a63c422f1c0bca373c42e501ba91bac8dd74376237691a760d3e035001a841a8c043206a381ab81b360dba037081b980e0206a806ad035bc1b4e0dbf037201c101acc0dfe036e01a888eeaacaa23ce0243d8d490e1608028474430a223fc13ee051a6299a162018f6062a4587a31990c2005f402aa9138508d20415422d021e89b9c11d10c28c773447f91dec8b44c5a14310831d80c24a11b44fb810ca3bac14440864477542829159d0b1111ae1cbc84ce827d4712428211d8c8c0c051a44cf010c8827c84fc22d8018510c548dfb469d8b18d08d039ea0b0839ea0800847442c8b1bc5146c0a37028e01ec81eec0405020401eb11eb68f7b638711c448e24c72c424d01260161c093602c210ac008e2ac70030a31d010d400d9e06ff014690c5489f61dff0614469f8355c1af40dd7037d01bf056908c2646c330ae01a7c52ae0a908cfe467fa19200c940ca6065d8660c226518180a080474430a214698b604352615801a801a7e0d5706bd0375c0df406fc06132317c0c548dfb437f234ec1a7c2c6346c3024b808d0ad228c9717ce08e888ff0244470d85c3aa89830a310dd0b10470322d0a188418ec0612508da13e877fc239d0c288511063d9123188d606a00775a10f04f9c8441047f24019197686480325033ec19fe9f4e08e8c66f47b383f1c0f828fce635491b4911fe44375b9e217280dd48dd646eba1bb11a760d3e035001a84133c043203570366c0dcc0d5a06d3836fc0db83b3c62999436823a31ae1178e373c4375237591bae86ec46ed234ec1a7c06a00350835180d5c0dba037081b980d500d6f0382035980db806a202c72b2aa2e0518188be6843204cf0ecf10a08051a427e116c00c28862a46fda34ec58c684681f5d0588234991a908c9685841f5d04745b9e22e580dd48dd74376234ec0d4006a1035501ab81b3606d106dd035981bfc06dc8b790474430a223fc8cfa85e51b9e21ba91bae8d3b03500267808640d9b0380837f8767889f7028d231ec0c548c6645f50f07830a319d48b428621063b01849423689f78ce306144288831ec88d6077844cf3d528200a11d10a72044622d921ef01fcec5ea2324a16208c9a88ff23291168589188511223581a801a9c06b60372837f8161ec494232982399123e841a087d08b60f1106144310831d80c24c5b94237464b42c20fb7823a3166c487c11d10c28c5ec22fa118180a34c63a0487aae041acc86b44350035188b0c07000c550614631710d490d4006fc06132317c0c548dfb469d8b18d08d03ede08028592430a214e40c424586435001aa40d700dc606e781c140b1c8aff630422f180bb8063a0309237d91bee8dfa469d834f81a8c0d3a03750376c0d6005a4565502fac126e88ce020aaf2510838083716cd063e43008fb7830a214e41b3686ce46cf21b411a760d3e0350035181bf606e2037e01ba40c248c2642c72bece151c141008e8861462bca243d0c420d6643504586823a223fe21bc11d1178e05e51b9e22e580b9406ea46eb2375d0dd88dda469d834f80d4006a106a301aa80d5c0d9b0368836e80dc206e6038081aa01ab40d6f06d3836fc0e080d6606ff01b700d442caa22df816398b8288ff048f114cc28d411d18708243e08e8858822dd90dcc487d16e00a3484fa0f1106144288831ec0c548c6645f5078884cf45a9a1a687ae830a21884177c458643500c37161fab2828a440f7e43d703e79798c456122bec58da2114567a158112bc0c248c26625c113021e0c1ac50d648d66435a234ec1a7c06a006a3037d80dc80dd70380018494c0f0f0608643bb2427301e090f1c972b1d9d8eef82c9218511bae06fc0309230990c740600163785a48288814148ad40504023a21851121e86b146b321ad11a7606a006a301b981bec448c0380016394b2e309a08e888ff22b3110d61ff418510b100c7b22358f548777c11d10c288bc702f28dcf1172c05ca0375237591bae86ec46ed234ec1a7c06a00350835180d5406ae06cd81b441b7406e1037301c040d500d5a06b78369c1b7e070406b3037f80db806a21655114a50a2205040487b14cd0b100c7b03152319917d41e0a08e8861442c7310ed1236057e063b8281c0aaa1ed957970474428d3148c121ec37321c1858e827d0782823a30ea487bec4d945e381794875686ea46eb2375d0dd88dda469d834f80d4006a106a30351c0d5c0d6a06cd81c040d5006bc06c30365c1b7e06e4035f037f81b1e06dc035110d3489f8051a448d027de26541444595444f80282c43b8200a18510b100c7b031522c3d18ccc2d442fa02fa80b94061002aa8269c89b644e142348105512dc045a04cba247d10f425ee0802844602392b1c0159c884f10cd046a165c09c7a21e2162085a88474430a313210c420c760309237e942368d46048d027dc0d6008e6442bc48fa25390ac0895e0612461331300161ec34d8971061446e3a1b911a760d3e06cd81bf8852c146a08e88ac70238a24680a348d9b469d81ba81bf6981e0c288df6437e234ec0d400dfb06cf0abfc315410050a22434d2235912310d4006e506e7837f8161ec48f442b9125008e488e65300211a408b425571bed06ae4358234ec1a8c06ea61bb3c2b14000afce15d416490c288d3f03520357c1af40d8e03650375c1bde06fc03092309988fa862e88a106144315237ed0dfc8dff4380234ec1a7c06a106a30366c0dcc06f2037a01aa01ade0d86037243e182c92185188b0062a508d837ed0dfc8dfe4613234ec1a7c06a006bf81bd00dc80b0f52cb22ebc0b6296ea0b2485d8222521a801bae06fc03092309917ce259602d222c3d16fc314f1b8f06e506f583818161e8bcf463322f9c6dd8847445638132461d6252942460471a1a6c438830a2373c1bfc97f285a8c4352211c3fe82c92185115fc058e43732373d0dd08d3b035001a840dd406fc037b01849184c862e05f3869445e7c141408e8c40e02c721b991b9e86e9469d81a801a8c06ac0375037ec1abe06fc0368018494c0e051a4301024695e5c11d11236091e028d2366d1b3c8d3b035001ab00dd40dfb06af81bf00c24a60703012bcb830a218a957640dfb437f237f91bfe8700469d834f80d4006a106a30351c0d5c06c806cd81b980de406f406f7037d80d500d6f035e036181a7e0d8e06eb835f80d68b8c608e88614429c8243d0d6286b246b321ad11a760d3e0350035180d5406ae037081b981bec0d5a03720375c0e0043ab21df90b510c248c2657d98981c878242a30b1d0614463b0b0f8200a1851103e041203df21849184cc3b0463b02c3d0c548ac702fa02fa8117c11c60c28858e462f018a922d4b18e869a373c85a904744248023fc86c88bc7216a21649172c05ca21a6816910dd48dd646eba1bb11bb48d3b069f01a800d420d46035501ab81b3606d106dd01b840dcc06a806b781c101bfc06dc03510b2a886e6058e4282010050c28853921a9224dd0c42063e4467011a015fe8610020aa1558117408e6420e0561823a218510b1005840587024d80930055603152146908e2ac70062f827d83fd422fa08e8c2d461a690d79126c049885b50504030a30d410c424352435001bf0184c8c5e062f81639235c146a1b9e107a0b1d431e442b90d32194506b47ad410050a7242f4446710ce11bec8df7437e237e91a760d3e0350035181a7406e206e781ac0082a858e49ec08e682c9218510a7206124613218000c742c6f02d221ba91a7606ae037081b9811ccac5b0b1d0614429c818a985600dfb4473234ec0dc206e606fb2c5d823a216490c28bc2b140004fe085aa42f4424c0233c08d0092e186e21a800df406fc030930bf80c54860946fda1bf91bfe8b7e069d834f80d420d9b037a036181afc2cac0a350592430a21849184c8600031d0b1bc0b488dd7435030dc82c9218510a7242da1631a34ec1a740d4f06b701ba81bf6093743152b2a91abc8d5f4358234f80d400d4603710373c1bf4058e430930a94613411d10b10058405870126a169d0a447ad506b47c7c1851856004724238ab1c010ae3c2b140004fe08574c2bd0315237ed0dfc8dfe469d834f80d4006aa06fb01af01b0cb0c6857004fc02ec21129d9d90a447774185118be05f405f501469117c86ce469f0d56830a21ab91abe86b0469d81a801a8c0dfb06cf037e8560e18aa15fe86002e590c5e15ff0946072d03afc0ec40769076d03b6c0ee007654763a10c8133d0a5618be18aa798c2bf31e15909f82c182ec25f34b043c0a1404e618efa3299194e864803250323c0cca0664033f0fce17e6884be021e36598ac8c0eea0e303b1c1d8c0f8e18a283cd80e70426e43e3109c00f58079a07c3c266879783dbe135c3ff80f4c0fda07ff01f150f8c07ac07ad1072c133c329803e10cf6d0f8241ca0268109150d40425907c7afcc1eb3c182809d214d520f9a215c2974885a0647a1925192c864803250325c0cc006740663019781a5e19830abac243823a2f68430a4357c08e488e6445f8229c11ce84744613a1851842e0590437321ba51a760d460358837ec0da04225028d213f80a0805050487a18a909100c56047f2188108825dfe11ce84744613a27ac123405105e138243d1e36849004ff867cc11fca56a0c4108e7423a215e812364204058fa1b990dd28d3b06a301ac40da0090f42480141033e608fe428d227ac48bc11d10930090f4358a1ac91a760d3e037081b900f028614429c8f31111760469057fa1884587cafcc0978abcd04bba3bb9096241cc4350034fc1abe06cc06eb81be80f0284f920ee04d140a3486d046a301ba4163ec1d90b2131ee5900a24ecb58418510a348d9b4367234ec1a7c0d4f03610b2a81334863c0aab216115bdc3599e14c27683c0c1a315000864e064d94ba82a8906e0832a8ae7073f01da00ed40f3f07b301f800fc207e503f3106b43e5427781cce0ebe03b001e600f4007a403d281ea40f54079c60cc02678798c160c02190afcc78562ec260878f9a563be850a027303299194e864803250323c0cca0664033f3f3c82e482678086503ba0b24861460b0a2f580bdc0bde074783b7c0f500f7703f201fb80c44062503e7211d1133c04321d538f0ac2c182ec2607701fd1821e04ee17e8a184509cc0df646fba1bf11bf4878943caa34ec1a7c06a006a301ac41b8e06e206e781ac0163e859060b18243d161e891b7be90474447facb38200216457b343d911f923054d094804a5039601d781d9e076444cf010c9f794100111ce8ffe208fa205c11ee047c072d01cd80e84074547471051513b41cc2133c043220a0b04f473d41d297e6084d11d9d8e5e8274904d91a5c864806770ed18825839de2aea412c073baed1919dc86794324032680d140695537b235a4373237391b9e8d3b069f01a801a7406b1036301b241abe3aa30e61040042c8b0095146e051c7e3b08864d97047442c9211180b7c05bc05bd02dec13348445449710be8200216451ffe093a049d82858330696b0065d232ed0c90064a064f0329819b40cfb0342034380d1c36b242950297c0a52081a4cf982cdd15b48896593a015100a7ca5020d0a2510820021645184ebcc61e158bb09768c403843240323c0ca00caf065d0198819fc06880349034b80d3419830aba8c77d194e8654432aa1928192e0c9a064f832b80cc2067e0687834680d220699034a033a881248a0f02850273c0c180c1a2057a10080880052a022c029a90a420b37605a2a6e98072053a053b0316c3104239d11fca712443b814e848bc100111ce85914613a206908ca08760291029a90a522542059ba23f98138041942d621228174e40950a7d040042c8a309d105c05aa18e7829f90c408a860543863982002239d0b228c2747ff9018c11fc88af0220901e01034b154443b0148808328529059ba16a816ac0541460da2be918b406150288227f85ffc239d0b228c274295029a90a420b37601c8188180d00c1b462b8144109240495116eb1588473a164516dc05ba1c080a96820021645184e8877202b0206908b0044013cf8c73c166e8be6190706208473a1645184e85220535214a4166ec046020ca122809120541428822e9c0b52107c0c4104004473a1645184e882e02d502d58639e0541460da1881122c0c6e0a210bb64e55040047ff8329819f60d0e12b4a24e8127619834b58032ed0c940cff03448b8dc103499f302910a29c44b4239d184e8ffe04cf010c87fee8aea02bb030fc0ed20f6707df01f891f8e08ef023d01f2580200fce42770ecf5f98413a468ec3e542003a1a297c64864804eb8b39c78fd001513b43c1e097889775f1c21920191e221058f70287c1e0e8f1f5f07215a41f5cba940fa10c2747ff0ff751876077003de01fc578563fd407f3aed180fa88fb751ad21b991b9c8dcf469d834f80d400d3a035881b180d920d5f1d52078887ff0ff481e6e076503d703e691f2e3cdf07cf2134009dcfcc2080088e74613a3ff81ffe3f7b475f83cbc1e8c07a64477011e40c30334f450f8286868ec3f7e5fd4012f17f22868a468b21a310c90064a0327033b819f60d0e0347033fc0d120c9b1da30b8dc15f4081a443b0148812b4095744b3040047ff83339199e866a4324019280c9c0c8f067f01a200cfc0d0f033d0ed185c6e0afa040d221d80a440896429f21510535412f112eebe0e520ea15a40dcc8dce46e7a1e791e748d3b069f01a801a7406b1036301b241abe24337bff0f565ea5213b9f9ecf31878562bf31fa9012f112eebf6615e68bf45127619834b58032e91976b1ee032401928198e0cfb03330fcd1f9c410010b228c2742e702e780b2a3e9212b4a24ec330696b0065d232ed0c90064a067d833fc26a0081a4b0fbe8787ff013941434050a02748139830e831df46532329d0c90064a0647819940cc8067e1f9e23dbc1fb48fdf52d0a1345f984fce17e6884be021e361e8200220690a44244614d504004201014a82630603208e8861445cb017286e78907506eba2c7d0b2086a006b3037f9ece410010b22bf18451b81470166c0e6b079701ec8080a040815448f5b9f7f2139413b43f08021901cc0133c078807838fc301e6e0f97780d077e1e158a0000f0cf9a608008591425281cb00ebc0ecf03b22267808642bf312ef040042c8a61d0133c04321f78a1290094a072c03af03b3c0ec8abf312ed040042c8a3ff87ba63ebc03f881d140f4c07e207ed03e697856280015f98fb4c7906b081425f010080a540a6a429082cdd12ce097744bb22868095ca569529c866487ff013a4768c2bcd07d3a3ed90ef8a35a44cf81b991b9c8dcf4374a34ec1a7c06a006a303c3d1a7406c603648357c0da08fd2080085914613a13406698bd670350034fc1abe0d8e03650375c7bfc3e861f3ba1738173c061e061f016541f2e8fdf5e158a00057e604e9025e2fa484ad2893a049d8660d2d600cba465da19200c940cfb067f81a2426a02e371035040046532329d0c90064a0647833f80cfc1350040d211000a541526184e8c3a061d83f9d78563b4603ea23edd459ca35a469d81ba11bf606a1037b1a319f3383e791eac0fce1e158a0007cd284e603c521e597cd685027cd53b3b1df7134463432bcd18dc2fd182748f9881e6e07c91f193bb29a3b0f8647c643e5c12b4aaf358dc4239d184e8aea02bb023bc08f41a3a1f21a3339199e866a4324019280c9c0c8f067f088410cfc067a17612d67d10ec088e0803214a973bc25dd0978be38432408841143e0f075f07215a41f5cbaa30fa105914677033ec26b28b2604b3b45282002239d184e868a43462f3190c90064e02bb0333819dc0cfb03470b39c193604bc5da303c7d288607d047d7211a81034a35a441f17bc99a7a287c34743e0504bba12f17c1e2e645f07250d0677415a5f00c16455cc88679464d01a54183e8c1e45ab016e859bc19a90c9c067a1da303ce90f3cbaa30efd08e7447b811f00e840e8e039d21d2909d23de51ef98e5e8235047198ce0c685595406f4437b239e91a7606a106b701ba04d960b1f42c822c1de7dc10f00e609a3a073d2ea8c1ceebb4642b4833b90cf2a2c60324032681134868a069701a54143ea6f60802859247ff028ec0a3c0a3f039b03cbc1ece07ba440f81340669886a006ab8357c0dbc06e0037e0f6f00f7cbc2b1da33dac823a218510c248c265e868f458163e85905ea42317811fe04980853211c5135c055e117d0f5f5ed181ec508e8a5fb0aa9a2ce8290015a45cccc6220afc08b7157f0d6606e7837f8163e859051eb224d920d41001170e3d721ebb061d07b223d8f440b02679eb1c3ff865303f6e0800859147ff0267808643d755eb1a1290094a04a603af01d841d9e076e43b22afcc7ace84ba4268828680a14075a421e025fd2a7c226a09dc099e02e481dc9eb1c3ff8146c076207b701ee57ad484ee02e48f7b82e483ded09a0334c43500375c0df8f49e1ffc3d1c1e9b0f5680fe2074503d301f881fb4f45e7aa08742074303a387a6a84d1072f29f500878043272ab3d4b45cd03d1c1f7e0fde7a2f04d07a6b0f4f1d9d8774823a218510a7239370a028f3ed2aac8c264309234ec1a7c0c5e037081b9015fe8b0f448d82b1c238c13b9e97c61d0669886a006eb81bf07a4e3d2c1e95a17247efc9f503a5417241fce0fce07ab3d1782c9230990c24bd0d1e8b02c7d0b20b28a46fda34ec0de869520e6c0f2f07b383dbc0f783cc62c190614437321ba11a7606a106fd81bd80c54862e0bd50614463b018e8163e90080bd3040142c923ff80a843cf6428f028f80f3207b403dc01ee91ef404d079ef0474430a21ac41bf6405a4eba1ec60b24861447ff0f36917ac05ee05ef03a3c1dbe07a807bb81f900fdc07f242a903e390aa2099e1e630f3740fe895910219013a45b34ea5a09dc061149e706fc87ff0f0740fe2074503b703b780f4c0f4e03dc81f881f8c0fda07ed8f1ed153e14c344cf0f2fc1fcc84ee7977068c540228008200a34fc1abe0415422e08e682190172450003c2b787d040047ff03ffc1fccbc8b450d010c809cc306c54000f20d1e1e8f27420105830097c04f91e212329d0ca8864a064b819900cd006780343060310a420a6a429b214a01f6c8ada4583011a8155c1a5844cf814089b3c100517d60c2646fb237e91a760d46069d01ac1d4ac10010864306c5400010082c1815f11bd43c4287ff0ecec3be4164514d6ae9e429b229588bd4c7c860f440e82046099e0a2283ff80f8a84004200a3ff80aa2043214000f0ac2c183c3e07f32c205107c0402020aadea078848ca7432a257c50c940c970285013980cc806680787a3c9d08b805021e278bf41670c06fc4238a1a80119e0dcf0a0bb9379e0f016491ffc077c4c062267c09f205a502d2216f816f4136b42350fb682262226910ee043c3077040042748ea5910ec0877021e057c42bba893a1906a113108401433440d219200c928cc7066701928afec33b95b66958e1b9e0dfe5d9b047443732373d1a7606a003588357c121e88cf08e5043c6a53040142c921548780a84a8025481d800ed40edb0c3a228b80a240bbf09eb826590d848d86469d834f80dcc0b1f42c821614aab4a001dd94267878028551194c33db9dfd210c877f2879807b303db84e2e1ec20f88cf6e080088e742c8aeeb909ca0a2e0289013b813b409d70cc00cf6d77bc3bdd425201294129c075e07678b3291d7484ba4bb921244124e0cce49fc89ba8733bb7d9ded22b9c0f40e9f60800840142c92309d0a723bb6461f01e900fc00fdf43c9240e8204613f302e482efc2ad6a53642f42161416b4157413dca14e00b7c0b7b09d7221f8110e1772020aa25dd082c04b2040d2bbf58fdc1df850003bb243d4bb7a8ae7221d810ee043c2c1b329802002164567b6bb834252012940e58075e075f03b3c0ed0103a09f98ee590cd093f8464b824e80ca804d0044d210f076d41d6a0a7204ba44bb213a409cc0b8703b923ae91d6e9aab4ab025be117d405f61b9da13441bee85d9469f0de69d743b8182910a6a9dbf21f804e2e1f6676f68e7e74f905d614ff3b7743f2840e827e65742768884e902e48ed2510ec0877021e0ed3115ce0778481d04fcc09a2047442c9218514e2e25bc45df855ad27ae05e842c282d680bb0062a42d22416d1bf6870042df01a801a760d4609712356c1abe06e6035a014080b20890f448dabcb9da52ed1d4004ed1cb164ed142b848f3f74fd05692ba30ae774fb3b3a457383f39207413f31b9e06aad09a20778421e39559d888ec6c5000160c0ae12286809cc089a46532329d0c90064a067b019f814de04d01d942c2f87e7c1649207413f30acda57906e7805a443cb2178012d605020ab5a558c2f44239d184e89df079f83d59669eb54511e0ad2ac09a21dd210ec0877021e0ec251e7e0f5643ba213451e0ca00062e2960c10e22100111ce8a1a0507860ec0898977206532329d0ca8864803250325c197406620332019e011fc84d00c062148414d48846024b21600163e9aaa07dd23f3d38bc100508e8861444ef0279813d40e6703d001e900f520481079b2a0002c183ab407abaead51434050a027303bf97590843a021e0c5c51dd4883e02688419930e48d9b44af2557844d2d4a4194c8ca74775219200c9404d1067b019f820cc9aaa053781b390b208d3e02bd07bb5174c29fe7564570a09d23a96443b021dc087858b21ffc074642a90e7687ff3a7b838c2383d1c6e84a24e2f0e8f03d401f914004276808028474445d811c511cc84690235011a0082a84d40487a20dc09f426be09d2570a27f8239a46b488bb02353a8a871b21c711c3e870e4583011a81176ea02287811c6080284744228011441cec8e57473da2c18094404714a1e0b1f938b879e938b8fae938b8e7a83922154838c415a074ae8a9f1d2cae97074be3a621d328e9a4500e28001d350226973da850a6f3f0a1673a104004473a21a8086ce93e1ffc07a642a90f3787ff01f890aa41f261ffc074542a9073a9cd1a8b1872de226a29868738734704004473ae5e873463a404435010d81c5c8551044b23299194e8654432401928192e068a033f019e070d08520038d215b871bce71873aa334f1d1aa142809d432d642a88a01c1134a8006f3f39ed196b2e7fc4bc2ba0a4324032e819ec06800345034b814de05540a730239d0b2288fe4c9b0112533d68491024a0249c08ac0a471cd3a237d15ec065a432e219280c9c0c9f033f0341c1a1e06961c9682add2afa8b37460b016d19b74100111ce8ca6032c8112508e088df422b01154107e0491202704004473a285c2aeab2f64697234bd0d308648064b819380cb20c96065f811c111be883f0248ae4082a882269500e280006532329d0ca8b79f432401928192e0a1704f70335819ec0d2e066d819f80d22069404bd029bc537a38f5450b049e050b0cb590aa2398214038e7305000379f560504004cc1aa01c5dfa8cba421092c58473a309d0ae805760477811e80f8285511cdc82269093c0ea6456f8fae82c8a3299194e8654432401928192e068a033f019e02b2234cc429f229ad0ba80522059ba29588034291c08ac04704a270ab682a80e675143404ea044d28b1996b4e6381134865451630325c196c0e2e03cd01f0465ac847043e0215b81efe8455326d093a049d8127865ac84004473a8b18112c886a02200e60472f6a4355c7708e74613a15d00aec2ea61a2d22649403a8a48473a23d811ee047c1cb8a154072de089a5163073882748e5b1093c0e56456f8e7a82c8a1ce10aa2089a46532329d0ca8864803250325c19ec068a0697019f80cf0069405378e1a12b2215750290830792a7829ae11ce8c2757658df3913be050a050b0285c141c04f604f70e421724e8a9f02a80154433d80ffe07c70e4f41dbc07ba07ed8e4e47f34ca6043bc0ec71c618f8f87ff0e30c3e2c37d91bee86fc469d834f80d4006b10aab0373c310016421ffe05d404ad8150123b4106608c023fa11348ca64653a19510c90064a064b8323c0ca00cba03310335819d60cf6067f01a000d140d2e034d0327c195c0cdb033f0341c1a1e0cb60334019e00d0c38b71c8238dc87ff838fc0e800fbb6509073803e08100111ce85914613a188171e8886a0435810d871ea0b3745db0c7482a4c9bdc2c8c100111ce859147ff823f90b020441024b2c861176c0b3744bd017504c2604c0440d22d5816ae046002a0a22b80aa80adb055b8afa8613a1f040c4087380473a16451c5c0a6f047f2e33c14fc85d41c620b378473a23f97188059147ff82cdd4b0885d40523021fc15f446227184517267aacf6e080088e742c8a2dac0b6805b605b509c980c72881a4cf5b81087ff03ffc6ff0389d457381c781cfe076903d003d9c1f768fbf03f121f901f9c87c94783ad3316f8c055204ed82e98294c149e1b9e0d0a9b9dc100111ce8c2747ff03ffc0c408c671c3d2226c089c089e047b038381cb40e67039b039f80e808e8603a2a3a3c0e94873a446d815481cacb84d0573039dd294c149e02900dcf02824857a2a7504004473a164570983867047f229bc70d085220290867ac10348b37452b029ad0b6805b605b538119c28859182002239d0b228ffe07ff8219c086c0706038501c440e280e3b071fa1c880e488e4e0394a1c610aa4384d038d2148014fc8534429b21750cdbc15c5c19416451ffc0fff02b40e09d0a44052102900299814be0b375c182219c0e0c070a038881c501c760e3f439101c911c9c0729438c21c690aa414a60a7737fa82002239d11fc99eb040d2e0a429be60fe0b2285b8644b04004473a16451ffe380f047f2504914de0afa42ac029f90ba8097e059ba106460a419eb040d2295814d485b402db018e5124c1092080088e747ff03ffc10ce0436038301c280e220714071d838fd0e440724472701ca50e30853e42a9052980af4149e1b9e153a82002239d0b228c275bf68d1d910d40436047d818816c40c44a080088e747ff81138113c089f023e0236c6fba983c02c8a583012ee84bc453522dd8a5f416451ffe37d4059ba14846fa48536457d22d3855bc14a42c1829ae0b22853442a0a14a4a5dcd0b50aa2375b42b40deb96f5e37c51be1adda47e743ffc62b838fe1ffe37b603f623d586f70089a432a2325c0cf025d54294b7a5824f0baa03acc3ffc6f448ade05730b8ec628c22030ea5378d0e9537a403a503f380e520f56140035ed849d024ec1434577633ae14d26ed2378d6f1d07a11942212792aac1001194c8ca7432a219200c940c970647833d819b6067e033c0ccbd0a6c8a6b42910295840d4de0dbb9c100111ce8fff0227022780e808ae6072b2127828e411ba080088e747ff821a81c7eab0242b8832990ca8871a43240325c0a40068a033c0583029b43ffc6eda8ae603d08ca115000d7b26ebaae3b050d0a001a174239d184e8fff02ba015d81f768571057301f411d4c8520024f1395971d8a000ae74239d1ffc0fff1b4da226c11ec08f7023e038381cb40e67039b039f80e808e8603a2a3a3c0e94b735039d21548294c149e1b9e0d0a86e8089db0e6115604ac582c7d160c39ea2b2a164a0c28953a4ab022f3918bc05f62929370f044d23299194e8654432aa19200c940c97064d0335819fc068a068d834b819b60678067501645184e960c194302cdd0a520a6a44bd09ca00982897f4310229d8176c0a8f431b031a80c700b7744b7851082c92309d0938049e050f8142014340e5642770db650d148d16468ba19200c940c970653033681a6c0cd706978225912f404d01394013051cf4862045d30319c0e60b6eb1b59a1670180c25190c250592430a22e1c0b940b961b59216910a8c0a8e03752375d0c728d3b0350017f01bec0dfe0a66861182c8a3ffc2c183235026802cdd0e608b6702948b4880b248c27430a233581a5c097a1b592192819b627280260a1881174c0c671b59a2e580b4886ea46eba34ec0d4006e60380835981bfc2ecd5399ad57031545379b57c3ffc19de0685307d0c27430a29ca00982862045d30319c0c548bea04fb030991bee86fc528ca34f80d4032a5438109ccd0b10319a0b24861447ff03ffc6cca85ee05ef01898189c0c4f072701ca00e9207a803f2018880c4a07f247eba1fd1500034ea03e721548685c8474424e0127833068758465d232f909dc0648064d0184519f60cfa06fb21bf114de0d3b035001ac41bf60dcf058fa164120c4057a0487a14f90afc05200fab0ffe07ff8d9650e440f4707df83f6d0fd2a8001a7501f310aa4ca621ffc364b438503afc0ed20ede47732a00069d4160c1a94a1270093c33b64a6704004473a16450b248c2747ff03ffc6c3c88670435021ac086c08fa047d81c180e220714071d838fd0e488729558123299194e86480325033f80d140d2e066d89ca00982862045d301750166e8b671b1001c610aa41aef02d222e5994cc2ed80a521526080285925afba1478147e0f2f07b381ef9500035ed5b08b42e846d083990fb416451276049e028402868683a8e9e465d232ed0cbc84ee032401928192e0ca6033883378112c99ae545229e55170e05b6026908d784f361ec61ffc0fff1ae0a2b9c1e7e07de47e323f3d500035eb1a1722868ae74d3900b248c27444d23299194e865543240192819340c8f065d0335819fc0d2e03308336c19d4097a12eaa9ca012fe84c145b3814a409a0062058cb02ed85d72a72a03732373d69d28d3b0350013940dd406fc02d222e583ec0309a08008c275a9da2e1c6b16334f044d23299194e8654432401928192e0c8f066b033f81a5c0cdb033f019e06b2aaec25acf825e84baaa7280260a14a40c408a6a45db0148814ec162d0a9304004473a309d0ae80576029f2148814be081a422034b782c923ff81ffe3529438f039fc0f400fbb43f12d5207e7412701274093b050d0d60c1f9c0f56145215c282c9218511ffc0fff1aa92d56d13bc0712039a01e850f4cae3b45cb0172809dc05a45a3b01ba91bac8dd7444b21df91a760d3e0350021f80dcc070106c3035980d7c0dfe04bd8134053782ecd5399a18a90bca058848e328a44473a309d0ae80aea02bb0d1d8112c844068bd059247ff03ffc6a8a15c2438f039fc0f400fbb43f121f25172c05ca4a710ffe07ff81c480e6807a143d323cdd172c05ca02a9102d9a9421c480e3c28001a17224e812760a1a0cc1a4fe0197486480653033b819f608964ae72c020cd7471819364100508e88ffe07ff8d3c908a00451048381cd01cfe074143a32120009040e9654000d4001cec85521a8102269194c8ca743240192819ec0cdb033f0ccbd16ce35031a8221464670c1c601a098e578d551abd82729ba9824e012799cfc1508685c849c024f0660d1cae8cba4277011c50c900ca6044b221f809a0c3ae1ffc34e207e703d581eae0fe654000d38d69c8d0ba0800b4bc5a59a1100105c206a2c18a29209a0952a0b22b43b5a558cd3c11348ca64653a19510c90064a064b833f80d140cdb033c05830650c145c459ba13a009cc34c3699108e74613a15d00aec29fe1ffe326c43d003eed65561f2611ce85291936223bc08f434b7422024518613a14a4696e062045db32fb8473a309d15d405760a9108e74613a188111fc8917429e02a3d18d4cbe611ce8c2747ff812701274093b024f0286868de89de027901e855c7684ee0200213404b6e0f375a3b022590880348e434521a310c90064e066d0326c297e25fe0b22960c03bf2b4b109580957059ba401916ce052903240333819b40cee04bba130514d4896605d3014801e2c8f3a42810a039582c32990ca88648064b81a280cf0160c493b08e74613a3ffc687c85740575015d80f400fbb4753213b809a025b703e4ad1790880052a68832ea61a2d05830646ad14a0800868a4346219200c9c0cfb064d8932c29f410010b22960c059ba14a414d48522040d240190c92864803250333819fe097742dc0a8f83241006958121521258c329a5000160c15db15ce87ff01e980fc4308154000d0b914341983465d21920194c0896422015ce8e30326d89a1a1ce01c5cd0a6145ecd361ffe0f865a08a19a1192e06540763867b01f1c07c41a0da12719ffc3cbc1ece660e11348a9f02a80877867b68a2f028c81f099c3c100567ce11d267b4868a468ba1920192e0ca6032f0cfd50938049e0a638cfe8680233ff43d401f90cc1c3afc0ed2660e67f6855003e081e699e04530d9fc43d1c1f7e660e1e6c07c207ad337b844d21125153e0550043f03e38653019ec10ef03b1c67ca0f3607c7acf559bdc114008a211c608e886144577815e42bf087ca4373234ec1b5c0bbf0a9d0f36671933bf454f8530d0f82079a67a3049c028c8128841cc3a7e6780089a46532329d0caa8648032503268191e0cd60675833f81a360d2e034d0336c19d4cd2a1276ceae6734849c049d81278298e0f8e19daa3b9930e884ee0e993298079b01f081eb40e2f039c81f040f3430b542a80660d19748cbe432403268194c0cda033602259335c897a60130e5767390e5742770ce18238c1c2061681d42669e3379044d2154033d80f8e076381f1043bc047459c6a243866d6ce2a66d6ce2e0f84cdee0f84ce261e6c337b428c869747c7c1ab91abe86b0469d81a801a8c0dfb06e7837e80b20b28a163f0e2f039cb0b586532329d0caa8648032503268191e0cd6067f034b819b6cd42184e8d2e034d254785178cda166603f3e1eb40f8f44ed83c1c0e620efe07178cd6d19b6864a06538c77c61681e0a6668855012b4a32990caa8648064d0323c19ac0cfe0697033a99974239d08fc93fe0a3272b608e88dcf479d040042c8a309d650c0b375983a286c141e097a1394025fd0c408957025c825bc176c081a42200c56114ae3218431b0b7785178276c0f04870e616909db0f0932390b230f3603e203b1c0f840f5a07c7038bc0e7207c107c7a1645650c0b374cf60cbe0616a85501983a139409cc0f1b43c0a1001184e897a09a289ca012fe84d003102255c4792881a45cb04b4108800a5706eba1a81578410010b228c274a2e29c9863a405b404bd020694e500440031022a5963aa06380a210a2f028c9a5d87ff01125194c8ca7432a219550c90064a064b8326819740cd60345034b819b6066806750cb510f8a8f3607bf21f101d8e07c207c7038bc0e7232d507c7a2e5825a099ec294d25e21d3f3286654d08e74613a3ff8655484fe0507825e84e5004c14310217500a0008fe424403e3865848fdb46473298996025501765c11d11ffc0f5a03e2a3cd81efc8ec703e1038bc0e7204d005df868e84b78890f437a211101a760d7b0361025ec2664134129b4ca9d18fc328b5d97329a268704e92a8109db02fb05378184c8df6437e234ec0d4006b106e786201766cca6194ac13410b0416490b4204d033010f3607bf21f081f1c0e2f039c813404a6c99ec4aba813a4288418510c248c26463b259782ea012b026143ff81ffe07e903f523f5c0e400741076b81e881ed607de191e213940a143257421e327282ea0256c261413a009d2170342a88a0002c18040047ff815441134a56312eaa3299194e8654432401928192e0c8f066b0336c0d0c097a04bfa255c10348a56307d0fff03bd21344647c859247ff813a009cc04e903c2a1d510f22aecb03f6213e40a040b9602e5016910dd48dd7469d81a801b360d66642131ec4274aebc87ff8c8dd63b0a002166e937c297b0fff18ec322a821e012b00ba804bc46672333d0c90064a066b0336c12f413021ffe25631909051704c163e1a11ce859147ff82dd80b740a6a4535a18e50a44052004930116411b62b6a08008591431ca2a590b7208460a590fff0b060f8698d3851a856b157d85fd0c1b8473a25dd199c93f855f985dc90c9008ea0adfa21d8cf5c3ffc63d81dea4ad2abf30653212f10c900c8f63dd1756191f17e4424494cb856b0315c5f34660d0cbc8c97068bb1f198c70c1f87ff83e190aa2c6e2080090800b230fff18ed213941f0c855114000c7781ffe31e003f6256444ac6982e1ffec76e0aa095a6093c075444ed078584ed878587ff8c75d0aa23e1a500031cd2e070c27431a031a854b4164516d60b7612ef057c04f7891787ff85830637025631305a13a009cc04e903c2a1d510f2287ec52aa85be11bec86fc469d81a800d622ebf58d3b172849d024ec1434198349fc05775197486480677033ec601058b20c2885de0a4a218a9175e31a41bf70474449f01280487c47502f54976d291a059242f4a17a9175e0bbb0b490d4f4354234ec1a7c06f4037f1a3187ff81f791f9e84a210730ea7856bb179869d81b982c741645184e8bfb02ff018810be02cde458c05344677219e50c900c9a065d01a281a5c06950cc1888312b221575028629bd827508b185cc42e765d85075142b707529898316385dfb14e821d021d810eec43a1ffe07e8529b0f978473a3ffc0cb20cfb0687011c114fe848a15f504004473a10d010d4112a5dbeba7a0e948ade1cf50729456f0e3787e722b787d7416450ca0068a0bed842482002323c0d14081a4ac8a4db88ea0bcf830a237ac1bfc0bcf42ec018a920b6844458a3049e0ea5055002a88f7e8200232990ca88648064b8323c196c17e5103530554350038184af0b0f942c20162020b684fc02ec017d063343299194e8654432401928192e0cfe0344019f80cf031241389add382c8a148414fca50202d308a590ad414da080088e74653219510c900c970647832e8196c081a52a188fe859ba1484a4b494a50b08c3e60800881a4cf9a323d0c928c9b4248024e80c90064a0327032980cb20cce033881a30133cc36e0c288dfe03828c3d831541c144e6685050300966a823a218511acc06b606ff0c37158a2090f42c409770315418510d5c8d5f4358234ec0d400d460375037ec1b9e0deb1628837e84c0eb12e1bf4981e58a29cce11ce84d00b5801131124e04911868215a030f814c7427408df87ff8c318619607e9039030c59864266010aa41f32618a987c1c5f187c1f1d30c34c3e073998600c2fd30f83d6a30f83b1e6164c2f6355457e21ffe18700c3e01f081f0c8f36185aa693c7c7c3df9293c13422adb0fff0272828bc614c0f5703f623e791f9e05520a4f04d082c1a55b613b604ec1850258340f840f36613f0fff0f0b0592584ba2e580b9405a44b06861c026843dfa610a859142c9261c0208e86a006eb8c224166e85a502d222eec0bd2949e0f05059144b3025dd16d426fa4a6c1e3a0b228b4f05ab84bc87ff03ffc0fe207f2039201c940e8a0746076f01e981e9c07b903dd01f881f8c0fda07ed81fa91fccb06c44ed8f0f98272266c60ce8ffe021e146f98320bbf4133ebc720800859147ff0afcc133e077c578e224ec1434198355db25ac0103489571391a79582c9296590b38ac160b2285b905b50a6a863d862a8200216491ffc099e14000bc1c6032849c0513814540944188052b18bc711d5c86b14359235990d6884be0274034ec1a7c06a006a3035fc0de00df606c30375c0e002f5517b8a3e6908740876040d2323d0c900ca60663833380d08044c443f04d0d2c182ef35051abe5416b4099a42f00b97820023ff8600c893a049d828683306aefd49fc032e92d600648040d233b819f630080f8b095712ff160c0291249587ff0958c5e3884be179b21a801bae06fc17e6237ed0e008d3b06a30366c0d682feb45c381f155fde84e60793a3c3d0a04686a0800847442c8a3ff97f24100108e8859147ff04d0d2c182fd017e8856fd10ec19f3440d21240191e86494487a19200c9409f70667019d80a3489774281057cc5f463c9e493a95a61ffc04e60793a5be0787c100111ce8ffe17aa83e695ee288760cf9a206909200c8f4324a19200c940ca60663833380d080671033b0113110fc049104938bec1773c18510be81cc3560b0591430a23ff8170e07c557c6818a909f82f9517d1214081e4e84e65e3d0966166f2b89428d2366d0d9c86d0469d834f81a8c06c20aab01ba413348a970b2105924258816f812ee85a4427401694308660fe0b22859247ff014140b0a05e117bda1484166e8b6702d222d6c0c2285fc030103c9d09cc0966137d0ffe0535214a05eea8d3b06cdaf2f829c81b501b5c0538153d040042c8a3ff811348ca64653a19510c90064a064b8323c0cca0cf6033f034780cd0081a4cc10bd0928860b87025e225d90f8a84e6025a2148816ec29aa08008ffe15f9895a5194c8ca7432401928191e0665033f020695e848b8703e2a92750a440a6a4273244682c9218511ffc0c2643092bce00c54860002d2217d8787c3ff817d43c3e1b3c0ffe03e2abb992c18054217968146909f23c3e0800859147ff014081e4e84e60ae1221d810348c8f4324a19200c940cce033b025dd12cc578208008ffe03be298990878089a46532329d0ca8864803250325c191e0cd6066d819a01034897a04ab89c990a1425fe1ffc056809a1a2b980ae2160c075723e9d093c2edf2ba3093a0cc1a67cc19748cbb432401928194c065202212b0287ff062010d628d66435a234ec0d400d4607db237d81bae07004c0f26071f6d05390223035980db20dcf06ff02a9d766c100111ce8cee433c219e54ac68648064b832680a180c8f032a032dc11beae4c440d2124410ecac0a08e8aec70c290ffe07ff853285d781faa0b208b1f51eb214100a0a405a0a6c8a6b4294a57e836c837ac1bfcbad61ffe0c8e032287ec823a2185115dc0aef0b1d061447ff814e4088c07a203ef02a984bb605e942f522eec177c14133a350fff12ac07ec8677233bd0c90064a0803219f810ec05220a7d04005749217102b22868c540021938099c0c9b12fc020690a4414d208008591429b229ad0a4425d4440d216e4191e8c9643240325c1a4e0d2f0aba8c1e8324032680c9c068a0697019e40d2c1591059ba55d414d685b9183d226514d504004677219e10cf28648064b83268191e0cba032a032dc11beae67040d288197264b93c473c14a40a54975244c8a57a14d704004473a17102b22a5f903452345d0d188648064b819380cb20cee032f0326c11be853442910206908800460095dab0282002239d19dc8679432403268191e0cba065b8206911fc845408e108fe422a081a8200214d94724932e11ce847e074d2127927fc11000a5429e05605043002190e9f8218074e8200a11d111b42caa166ea13f80a220502028201350589a890f42440b87d10ae04724473211a5578c10010b22ae0a451b81470166c0e27073583cb80f640405020403d6d0f5885501544a9f5c1ef68c2652cb217d877fcb7dc0f820e2e039c01e681efcac0402a80267857e62dfa540403e3d184ca59642fb0781825e21e0512acb6960aa22de756f5016490a722dec02d222eec179e85d956c4873082c92b5a4398430994b2c85f60e61040042c8ab47c5bb484a4025281c240ebc0764475d2267809cc2bf309752db15404026780b8c05c816a20b731080088e742c8a10d010d407260a662b028473a1645184eadb7059ba34595000864a0278811e4186e24ff478b219600ce20d26050d02ff8137684de425908c787f3a30994b2c85f60f110648065d19838613ab6911876072607cda1e51133c04e615f9812f112ac0788445b09af96b1a18285acc2d9907cb83cdc0f1c899e027305709087887120b248c27429c8aa4d1e8c0618078b2267809cc2d8642d28169117760bcf42eca1df9116c23f402fc84d98200216450b248fff16b58169116ce0bbb059ba2f3d0d14868c45d3019200c9c0cce067d8343819360977425e212c849a6881a42b4821d808308d6e0b24877e445b013650b6226be11ce88fa1579071882002239d0b22ad54421a021a8086c0721023c01c610e52ab0252cb232990b4aaa6a0800899e16980a0005a882d4042d2896584a94879655f985ac009cc0977425e212c883ec3f7d184ca59642fb078682c8a2cdd59868b671582853780f04ad2a4294824e84ad2a563124ea29a909cc05201e3d0f564613296590bec1dfa12fe91ef097908e742c8a3ffc500008fe459ba32e90a520648067701a10c1f4239d184e85740575015d81c740ecf07df03f1c08f40c3603e4a3c7d133c04e6168583f39184ca59642fb0f0782c8a16491ffc05c91673a1920195e0670067f01a281a3e2cf04593016940a420bb702d222a3d1776052a05e7a4019174c095a053da12f1217619fa0b2292c3459ba2dbc16dc05b802a4226f90880231e08008cce067d81a3812ee84bc4a21812c812cc140826b30401423a2146959588bbb16668ad2d121e891a04fb811c511cc897b0213011a812dc132a4d962cbb096404ca8200210300e12077253eb0267809d24cda0b22a54a43cb21398133c280015f98ac0c59bcb2e1119c08cf12dd04014223011c958e0084e10cd0474429c82c7d0b208498057fa22ec238c2f3d256613320802847442230b28c088a841544972c708200a1094085011ca08e88446047f824b809340886162d0b24d1a760d470357011c958e0219a08028592429c834e81b6c06ea0703810550aac063e5638235791abe8d3e0350036ec0dc40de606cf0373c1bd6051a42c722f3d15fe88ba163b22d7816be15860b24853902d2217650b820986217527f108030592429c82d7817d60bcf46f521bd91a7c06a1037101ba015fe163a0a7206ae037081b981bec047142c7230990abc2bfe080286c246c3234ec1a7c06ae034f011c93e2811c60d7c0d8706cf037ad591c37ed20ceb1260c54ac3d184d0474437f21c011a7c0d4606ad01b900d682bcb45878243d1236163a0b24861445f3831780c5c058e45e7a2c3d177606e442d2234f86eb41be41a7e0dd75691061444cf0a000566286a0069f8355c1ab60d5f06bd036380d980dd7037d01bf057e62c0415e6825dd09788eee42588255858182bf14361236191a760d3e06bf8366c0de806fe12a3062a85df01414133486c2469d8366c0a3484f90f0304e9027303e3d1e3696f80f03047455e6825dd1ddc84b104cd21b091b0c8d3b069f0366c0d6450de27f084412ee50474430a2ae650a220502028204d1509cc2bac15e5aaf341ddcabde4373234ec0d620dfb0487aaf1c315411d10b1c8b1f4aab2246c1a7c090f436701ac50d68a7c0469d83518099006a506bf81c013f7c51711276aeda080284714473210982364164915fc05d802c7237390dd08d3e035081b000e0406f6063322f3d177604c802d2216c4262c10f0503684410a37161f86e3a1b911a760d3e0373055582c74100108e8859142c002c3d261406e449fc034f812ee84bc4359012c812cc090f459ba122012b416b010350474430a2ad201f1e84e915b6018a956f62b894587a371d0dc88d3b069f0366c0d64ac025702051a436721b411a7c0d460aab01ba42c7411d10c28863204fd0163920d0243e0b228592424804fe012ee84b104cd22eec0b488c0f02d282cdd12cc0f1b446784e482c8a16491bf686fe46ffa1c011a760d3e0350835181b3606e60372035f80d68051a55a5a124027f009774258813291334897b45dd813e40b488c0f04d38169409c40b3744b30f1b823a22c3c5664243e08e88592430a230990c24ab14158f0169117ce0b5e031527cb41bf686fe4487a34ec1a7c0d9b037301b900a348b0f048f058e830a21af81b0e0d9e0372837ac1bfc2b231399a18a9161e850403c0a27d828d42ef80a0a29bc45e7a4acc28d411d111fe05041589a233c119c2b140304a25b8177c266a3b08164a080285924239211c5106c0415442702669177605a45582817d845f4309918be146a0b248dd734c1096612ef08964287044a8487a27e828d4abed1ffe2afa0f432af9456faaf687ff838fc0e80abce1c6e0e7a03cf0a14d3f54aac953fc116820ac319c176c14bc4e67059144cf013a4112c8ca64653a1951458c864803250325c0ad20665066b01a281a5c0664066d819f81a1e06910334019e00d280e7744bd055d40978897744ab0ab2509582728059ba2f980b74306e1cbcaac60b320a6a82c8a3ffc0a520a5f059ba12d10b5409b702a0a1cc115f484f9045d83158556686a006c701b2809a826be1b3c935a080088e74205010d010d40436039081c9808ec04780717226780864089646532329d458c86480325015a4552a867e052f8940914b4192019fc0688034509c4c59bc33f80d109c4a08008591553fa28dc0a38040502040aa243d644019259429aa133c04320535233b90cf08648064b832e80ca8198344150401423a216450b24861454ce210e810ec0877021e0a67853da0f8703e30267809d22a1d442b811202974885a0647a32590c988c9b4cf9a1920192e0c9a0327012400ce40674068301a101a4e0d2f034101a302aea05540777295cd0d400d3f06af8375c0ddc0def02392239908d20415445d010781076045a022e0243d0d628d3b06bf8a8e4166e8b6702d222ebc16cc898f462f85fa87ff81694539c0c1f42b6229180802847442c92309d4ae686a0069f8357c1bae047244732169108d208a705dd810550ab8845a057b0243d0c408c674f81040042c8a267809d21772140005ac009788977440d21088108e0967025902cdd2fb885914613a24e8143e1983465d232ed0cbc864803250325c0cac0d0603420349c19fe0689034089c4914f40a7714faa2f5c0bd8306e0b228fff059ba155016ac08ae060fa15702b64a779127419834224067cd19748cbb4295019200c940cee067f81a2414d48a774e25040042c8a309d539e85ce05cf026780864044c4b5803299103486480295033f82a4c10c94e54309d0be00620427c147384cf29b582c8a3ff8166e8d164325033fc0d12069002a4215254e248581176f05692afb0bbe028284cc8473a16450a908549449324d782002239d0b228ffe0b1a811314ac616b0047f232991034864802950194019fc0d1f0535229dc0a9085494493016042e5a10920880044133e704005446a267809d22964449d8287c0a101983465d232ed0cbc8cbf432401928192e064e06530333819dc0cfb0342034380d1c0d27069b032581a2e06980a5d012f112ee88964cd72106052e68a6a429b215a40a88252f288705914613a3ffc0f8c0f8709a82510d0b7405b802a2830791836863902b6217c43104100151d4290907c38a48510fc044002208a5602974081a54a327598200a323d192c8648064b832980cbc089a53cba215c0d400d3f06af811c911cc8469020aa11703c0c16451ffe0539020b021785000256949fc032990ca884bc44bba1920192e095604ad032e81a5c0686034a02cdd4f2e957504b3016e80d401345060f2306d0da406ee13da215b117be0baf0557029385b3410010b228ffe07ff8a14c112ea81b0a5d03299194e8654540005dc80c90064a064b812f112ee8d2e033f034780d0c06940abaa86a82002239d0b228c2747ff810c85000256952b183299194ea49d43240192817360b9e06170323c19fc0688033f0343c14fe8a7e42900148815f4881a4475011000a549c4a0b228c2747ff02f5c0bd80bdb030e02c9c0b2c0616030c81f190864256952b183299194e8654432401928192e0caf0332833580ce00cfe068f8199019b6067e0687834780cd0069404bd02edc0978897743072306d0ad20509050b8a2c80bac04ae42002239d1ffe04020291012d10a8284de457d223a8463c12f80982a7784220014a814d48a760a930a1f050d0660d3244306e14d48544128122938200224ec142c1983465d21979197c8648064b83268194c0cda0677032580cd827ea04bd02259335c897f53caa10600a5229aa1ffe07e807eb026780800859147ff03ffc09d2282103bd2a13050a614ba1400022592ee40ca64653a195109788977432401928192e0cba0697019f81a3c0678034301a5033061575124e8a18126a0895a020c016e8183c8c1b42b6217c4155e89660800859147ff82069287484b205ab016a816ae17e4460fa150515ee15b2191e8c9643240325c194c065e0cc18897820023ffc10fc044002208a0f010348c8f464b21920192e0ca6032f0660c4ad284321f0d059147ff814e4088c0416042f0a00027f004bc44bba2568166e878544b3013e40f228502028d236791b3e86a0035089ed10db406f605d782a982f54a06d0882281d442f146e87ff8a0347c34a04933068cba432f21920192e0ca6064b052e844b4225d28b88ca6495914ba835025a88219051712be2093b0cd7089693fea8028ac8a1a312b98864e064da7ea87ff817247c34573110ec08772c39253613eb89f504faa27d613ec09fcc4fe885504fe505c91efd05c90f3505c94fcf0472441b047192d6a14440a0a1e0645e327c082002216c10be206a0f8c0f870a6aa26780d148d17434621920192e064e065301978193619830a5d256982e487c182e487ac82e48ec682e48e2e82e48738820021645146e051c051d278a820021645146e051c051d03bad099c2786449d0660d1976864a067f81a25389418510d6286b4469d835180de807004f41059242d2217310dd48d3b0de1040142c9218511a7e0dd706ef810550b4884b6029702eec13348b864361236190c0a0d3b069f01bd00dfc158e179f085b0295014842b229366134c0f1a5290011a928ec35980d709df20b228cba432f232f90c900c97064d033681a2e066c130a0b37829f229f90af40ba64d01089746532329d0c90064a067f01a201a5c067e1340a7128473a11d110fc04414e93040042c8a9d65146c0714079783dbc0f7807764267010f0113495cc06532329d0ca8864803250325c191e0cd6066d819a01034897a130989c9859bc2c18177e055209e4254c8200216451ffc270d42ca81658165c2741038601dd00ef88eb6077729c5c1ddea6d04e8d08fe536581220487c26780b8c089a4ae60958d24ec1001099c043c044d232990ca88648064b8323c19fc0688033409c884e4c206a08e8861446b30373c1bfc058e431522bf823e041ea08820581152d09ee02ea84c182c8a517112ae05b6097504004473a3ff810d40436038501c9108f00e2e538981c610aa40b060a4f04d08ab5c14a4184e8fff02a42152518de160a080088e742c8a9bd5081404340435021ac086c0721039301c31089484ce06532329d0c90064a03450336c0cfc0b3742ea04de026041645184ea4ff135fa2f6c4ddca6c51ded26c6131329b144da48b87077729b90133c15cc12b1a66382002164510ec0877040d2323d0c928c9b4324019280c9c0cee033b01a30166e8521053529b3452d494d84d983bbe10ec0877040d22678b5842679363c141008d00584126f0b070c5526c24ad30eeb4267010f011348ca64324019b8269410010b228c2747ff099e9146e051c051d01ed80f728f760775a13380878089a46532329d0ca8864803250325c195e0cba066b019c019fc0d2e066d819f80cf0097a053f294080a7c8ba60310215e84d2e8b87053507ac8473a94d81eb6a68043500357c4d0208c7047f213d815ee097f47af23bfd11760471423501e310f5889ff0535212e04dd411048274373c1bd6058e45e7a16000bb42a3e080085914613a999517360b9e05cf83bd9099c043c044d23299194e864803250323c19b6067e040d21301083029fa4c4ca6624c230b874c19040042c8a309d1ffc04ce021e08e6811348ca64653a19510c90064a064b8323c19740665066b019c019d60cfe068f8327c195c0cdb0683819a01034897a130982cdd17ae05ec05ed01864176e08e744ab812f10974897f426022e1c09688a0e027b094d809bc88fe47cda2498092222dd42a5214b114ec053c0298810650ab422be0800859147ff01fc40ef884ce021e08e6811348b3746532329d0c90064a06478335819b6081a44bd0175012b613021df4099e12b188e684c100eee50e205739493a226a2c183bba0b248614430923099180c06010f9085a4830a21849158e060109f5058e8234016102b2c14a808008ffe12ea22e380a60159143452345d0d188648064b81938194c0cfb0347019f01936081a443b011294bba19824bbf0adf0f8107c042b70f7f92810175853f415112b8427e848fc18511bd60dfe02f4a17a9177c563a4b22164608008591526982cdd0a4205364677233bd0cf0867952b1a19200c940c97064d02878191e067e032a01a54183e881a42d4821d92d542efc0aa417a6098a84c8179f087614fd061445df815483554059042f4a37ad283e86a0062f14c0830a2133149b8146a0894a50714fd061446cf037ac1bfc051a45e7a27d8f8dc1645184e8b9b05cf83bd91f2e84ce021e013052a7c95a618bc18aa0b248dd7037e01691180c184a099c043c0ae602269166e8ca64653a17500c90064a066b0336c12f491be08008591464781a2810348524166f059142908297c0a5495e60a54934e49a62cde1b9e0b1f42c82411d0a088f5a087419f34248252982c8a2cdd0d148648067d894092a9415f048bc8831113488762c6b051a427e062a8300862a8677219e10c900c97065d019504418089a422624f1410ee67ae15be3eea1a760d3a082b0fff03ec215c03aa43ff8194c0cfb0347011290bac932a177e055215350fff03f6294d87cf418e43104176009f82522212f045411b705914613a1104092c858105430940814fc8b9b0c41064a194f05a442a914a682a902efc293c17a61ffe0ed74958a15483b2c1645184e8fff05cd830b815f429ee0d820d9e06f58416d0bb004fc04c722f3d0990146a0bf8060404dd8f1a830922b391bec8d3b1b7d059246fb21bf11a7606a00375037ac0b488bbb179f04004473a3ffc11fc8afa432f21560192e0419289f05440537a296919ee864a0ced0c27453f218b029f4239d184e8ffe07ff8277813be04f0027881c480e68075e075f83cb81e5e0f3f03d0a3d181e8e07a647a781ea011dc0479030c030dc191c23bd074d2128848708a9f02a903cdd0f34899e497b04fc3e37087602910112920ba29aa0b7010920a34850420b7058225c70400434521a310c90064e06770326c0a6c85221035054414fd059147ff03ffc164c05290535233bd0c94067e06878347815f48966442e247611a9a9248473422644ac8810010b22945c124e8226944208876032402069198e0cce033a0192512ee84bc428821928095c8c17032c019980ce20b2604638137825a4329d0ca895f143250325c0a44067e0334029a90978852926a1059147ff814a80880044c465321955458c8648064d01940195e0670067f01a200d140cea02c1056440a208a9645352305c0a420b3742dc010911376119209ca04d0027483d5915cc91ba13ec0bea18cd043c09830fff027303c590efca443522f232990ca88648064b81a280d0c160c1228a14a8307829aa1134844c421e021f80ee884f90281014692e568d9b45cb02f1c1a764cee0cca221048032329d0ca8852203250325c14d4867e0334014a426a004b412ed0591521e88e682c18233a51300a6b82950110014d6844c4a2a160c826808fb148688adf0f3d242e44ed077e920809045473423a044c9099e1210013a40f34855102e4851700ee8a40b079ba5298293c21604a36958c85c381e6909d290660ad2079e51ad0f3a863d901682a8851700ee8a40b079ba5298293c156c0f3d2363420024c9008400a6b49660977910b8901844c8a26a4295239a82b481e791e74a35a4373237391b9e86e9469d834f80d400d46069d01b180d920d5f036801df9080284f9045d811c511cc908342130257820ac16491eac84ee057308f041e6e855004cf08d4d09cc0f1643bf28f49172c05ca02d2241d41bae8590458fa1a800a04107a458712e9829102e982a0c8f252df08a0609d406fc82c822c7d208e89360587107a830a25be10df886a006e7837ac0b2092b5163f149e0d4d86aad172c40b611b42362079ba154809d023b642a8879a826808e301eaca0e611d60686c293c1a9b0816a2e58a4bc15a0294c149e0d4d855b5205a856a05cb03ce92a7485e942ef14ee8677219e10c900c97080321950992c10010d14868c432401938194c0c9b264d05d614f70400465b019e011be884614d705b914b5059244cf02efc46de14a60a4f017a50bd08b8705ad051702b7e879a42d221dd110ec05be05bd817602be2144c4226234ec0f3c887e037302c18285e8a27163f040042b401e690b9215bf443b08d8d2be213240226229ad107e8816272210020a84055011a4a26791ab416450b6c0b6a13770afa0a830b1f42c821610160e501609d02353456b879a87ff03ffc33c0864811082195519340cea034e01904288489601e7484e8026808b441eac9a0a107308cb910ec079a429108cdd0c90068a04cf05830442e14da1ffe0ca60677033ec1a1c044a429a22be80a8814fa45b422de445f81e6945eea326432402678cf04100108028fff034404019107c04400231021181e2c879e42c10181045f4061246fb237dd0df88d3b069f01a801a7406c606cb036981b7c06ea06dd83678082a859249732140828ca8b67028d2269d09ac04d502d2229780a4a0acf42c4056285c3829ad133c885e0800899e110b867810c901006517722118170e29ae08008fff067f01a20200c84400231021181e2c879e42c101810152c861242ed067a437e4897c46fc1645152c85b825cd04ec078b2267833c0864803380401908c404b21375225f046fa8b00238418510dcc06f4058fa16410bd2863c02c214058653219510c900c970345019e113241001454e22b303cd28ae408b2882f452506564657219200c94068a0677a264820022118450888760225232990ca88648064b81a280cf022640f35040047ff8110045088876041781e6945248544114b2192819de226443452192019f60d0e45270fff033f0343c15f414fa0b22a281429a22c980b880cef433ca885d0c940c9a050f01a440d2a0be6183f045948032192032b410010b228fff043b020bc0a688cee4677a19e5442e8648032503268143c068a033f0343c0d2a0b374ac882be8183e85a90a83099e02e48885c535c10f02eb44f8483ac29dc2a4416452b220a6b429b214a48bd41965196c8648064b81950133c88420bac1506133c893e0a522cde0cb28cb74324032680d1406790ac88536911c232990ca88648064b833f80d100cb60274010010b228fff046fa11c108ac10064423011000b040a96497322c980b6850ea08008591444d2113110ec043c022004019103486480324a326d0cb20cc706670349c0c94064e032c01a3009d008df4cf02119929aa04bc44bba12b909b80b560c1d0f1643bf21408b95c33b90cf08648064b81951108415a015bc882e1134844c443b0110080346894473c1ec0d0dc22690898887702209006843b1a0c846fa476c33cc1001331a85200cd4a21d810ee16b0108f220690ca8852a064b819e0f6e410050b248a36051d81478147c0a3f038a01cd81cde0761079783d9c0f680f6f03de0207c16760b3f0d0c8878113b61e0243b821dd42a88f5a903d8f5a82c8a12f843828b8707ad21544133c04e810e2022692b980ca7432a257c50c940c970291019f80cd00678025e225dd14d48b7626a10876043b85870b16418511eb4855110af085b0437007ae42a904fd8a0b486d909f21e0208e88614429c8863c4330051a50cf234ec0dc206e606fb016390c248aff463b818a9280a86fe4497828181a7c0dbf037c81594304c11d10c2886b106fd8243d0a0c18aa0c288d9b46cf234ec0d400dfb037e018a94102184a0c28848810bda34ec1bf621720315214691b3c86d04350035180df806e90309216390c04057e078d2273909141b981bec058e4309215f8424489ce03d8a181078d418511b7c0dfb0315231dc0ac81ec60c288621027e0843842288c2646fba1bf11a7c06a00aab2141083d41548293c17aa08e88614507d0843511fe048810a18411d0d4006fc06132184918ec210e030a218a91bf68d3b06cd81b980a34859042bf0851427921eba424489ce268d08e7430a215480b1007ae508a0846c0c248c760315237ed0dfc8d3b069f036e80dc80b0f430203c69139c2122455fa229c133c211e4653219510c900c97065d032d811fc846111b70f5f42b5064d8133c089a4226221d8cd7418511bec86fc469d81a801bf60d9e210b05d810870309918cc8df7469f070285f50780823a2839d0c2886b1435a234ec1a8c06a5035d035fc1b3606f406fb01c000a348c264309231ec2b1c820208e889f7027e013e441d28588083d8243d0d628d3b0355036e81bdc0df6022f03099157e2fde08e890d7083d890f8200a16490a720446051381454145e093f0250881e9146c051e051f01c500e2c0736073781d841e5e079907b381ed01ede07bc040f8104816760b3f0c4021ac50d648d66435a234ec1a7c06a006a301a940d740d7f037a037d80d500d5a035e036181b2e0daf0382036380e00087b0d0c83d690c288551104422e1c133c04e80dd481dd9414685d8104aa18a9160e1ec611ce898f44ab012f1199c866849fc25dc90c900c970475011040ca813c533d706144223017880bb005e5054d018a9088a063e43008180811ae04d43a7f061446132184940f6a08042ec018a90c021ec60c288bcf431d018a917d47dd238c21dda11ce85924613a14e440468ae702ba02ba815d60576038f039fc1d9e07a003d903ef81f8e18804358a35991ace8d3b035001a840da206f406db8375c0dac053807f5a81050ae20b1a02c502c5c0f82855503e821fe11fde855107f7214800ffc07f647fd83fe80ff80ff707fb01fe80ff20fea429322e5816be17aa40780778501aa2a7c0aa2693e407085ca0e56a2c58ef7416490b488b963f97059142c9213380878089a46532329d0c90064a0345019f814fe8ba602ea02cdd16ce05a445cb1f688200a11d10b249da7454f8154816340b1602c607f650bca0b9602e5016910dd48dd646eba34ec1a7c06a00352835fc0da20dba06d3836fc1acc1ffc4433821b808700e0e070b01c480e2a0e460727838bd131c746e08e886144ff287c813ede1fe64fb8862010af00e3b073f01da01ecc099e0fa601f453fd486103db50401429c815812afc2afa0f8477c208e8861444ef027a80e220e67075f01e601e6c87a403d487818f12479e83d1e9eeb4fe207f1c3f941fce0fe5a1c441cce0ebe3e1d0867070703858fdcc7efc2c9438ec1cfc07683f73089b03830396cfdcc16490e2a0e6e03cc03d9831008d6643500375c0b488baf3e5b0401423a216490c289f0e04cf07e5d10dc04380243073fc3f4205a443752375d1a7606a006bf837d81bfc098e4309217603d4018aa0c288baf05e7a26391afe86c0469d834f81bf60df73e49047442c9218513eda05a44375237591bae8d3b069f01a800d5406d106dd037d81ab40da706df83598184c86124f9027dbc3ee2188042bc010050a721f4c03e8a2fb83e3e881b05278117855fc14e4088c087b351104014f898474839a03cfcc4042ebc3ece9f65439a03cfc3e5a62020f941f2d3e410474430a27cf50af01f5f42fb078482c9214e4088c0c2646fb237dd1a760d3e06d3036f80d4c06c006dd87d300fa28abe42d90149410f6263e0ad41a2f47d7a22fc3db285654302014a014bc87904f6e220f808c206784cf993e3830a27cb431009f2e0613237d91bee86fc469d834f80d400dfb0381037ac18cc7c720bec1cc60c2886b1435a234ec1a8c06f406fb01c00179e8c264309218e817ce18aa0f9468ee14bc0faf43021f1a85e7a2ef8315411d10c289880446b015e00aca3ebe106c105608a208a60208029780aca39ee08e88592430a2277813d40e2603d201ea40f389ef102d221ba91bac8d3b069f01a940d740d7f06fb01af01b0c0c264db906128653a64d90c940877057b819f82a0c2ebc3dda8d3e06fb9bd9835301b00f0347b9513bc0711073383af80f30789a3daa8e3b073f01da01e7e0f6603f001f9438c21de60ad405200a690faf4200a15910acc885614bd0401423a27b300c248df6469d81ac41b7c1e643c5f0592430a27ae80b489d1a03752375d1a7606a0037a037d81acc0dfe05e7a30990c74062a45f51e91830a27a7d1a7606b106fd87a98184c8df7437e234f80d40070206f587aa1175c062a430087990ee84185118cc79ee0c2885f605f381cc40c5498804300871c82c9218510de80df6061322d780bec0be705e7a18e80c54870046a301ad00e62070e31010592430a23cd80f841df04358a35990d688d3b0350035180de80df606eb81c00184c861242d222d7817ce1d00179f0592430a216703c461e2c0f3301f083be086b1435a234ec1a8c06f406fb01c00184c861245bf018003c6e2f3e3cba1e484433838381c2c0712038a839181c9e746e08e88592430a214e40af00c470ed4018491bec8df7437e234ec1a7c06a006df037981bd605d907d7a2f3d16fe15920b2486144f1b22df80c000c06073d862010d6286b4469d835180de80df6038002f3d184c862e0c550401423a218491bec8d3b0358836f83100845104531dc684ef01c441cce0ebe03cc03cd90f4807a90e308eea823a218513b801e0044f5038981cd41e1a46030f3e8200a18491bec8df7469d834f81a740d4f0361037780d4c06c00f0322f183c141dac082b040142230206c088a133208028539022302639098a883a10f70401423a2778110dc04380ef8818491bec8df7469d834f81bf60e070360077144c74301838e41ce41c5e62020b2486b1435921ad11a760d3e06a301bd01bec07040380018493b8a0b7e179f0592430a2773d1a7606f406fb0184916fc0600060302f3d0bb0062a4380235180d680e7b31010401423a21ac41b7c18804228822983b8c8c061cf705661cf7061445e3017600c5486000c7d0474430a215e01c7c1da80309237d91a760d4f0361036f81bbc0592422302eec3b58044504cd217080ac83ebe080284b604cd210a85c3430187d7c100508e885924d43a154435321b410e09874e108701d6c0ec122d9c0b381cb94ec9a57e10dd086a1037b1a1c8200a1649088c1cad4e61210400de88deb469d81a801a9e06c2037e011140c248bbb02e0899a8200a16490a7204460e2fa70d538ac15fa45d7857e01bd48deb4e56a34f80d40040e035301b000df8087b04c7a16c46134100508e88592430a214e4088c0b9602e50169120ea06ea46eb2375d2bf00d3b069f01a800d4a06ba06bf81b200de806a8035e036181b2e0d66035f037f83100897b42280114408a4040e0208021ec088a1d3f02f42263d177c04b0431522fa826cc18510bc405d804cd218a912dc860228cb0401423a2164939ce88670437012181c1c0e16038901c541c8c0e4f0e8e22e1c172c05ca02d22267809d006ea46eb271801a760d3e070d235fc1b0c6fae3a201c611c350592430a214e40b4886ea469d81bc81bec05d943170c2682c92185139ea1cff0afd017a50bd485a442ec01ba91bae8d3b0350037d81bfc0612431d062a82c921bd11bd48d3b069f01ba80d8005a44262216c04c741851398486f446f5237ad1a760d3e0350037ec0d8006fc04c7218490bb0730e0b249c7445b3816700b941cb94e6ca57e11b9e86e8435001a840df806f636930401430a214e4088c1cad4207073090de88dea46f5a34ec1a7c06a006fd81a980d8006fc043d830990c24898e431701800315416490c2885e942f52177016fc05d80309269a0315472c8396a1cae43831cad82670397c348262020c288539062384378afc472a0310086b1469d81bd01bec691a0802847442c8a226c08a208a6072d81cd01cdc0e8703a40397d0878089a4ae60329d166e864a0290817500cfc054142bd072080bd286f446f5a1bd91a7606a003508371c0df806e8030922c6d0c000c06161f059242ee02dfc16fc061246fb21bf11a7606a006df0371c1b9e0ace05878b1b82c9270e038be8b9602d2241d41bae95f80350035983100889b03830396c0e680e6e074381d201cbe899e02741ba98e1aa169438ac15f80d1d062010e0c0e5f42671c4f82c92373d0dd086a0035081bf00dec6a760b229a3a0c402226c1cb60734073703a1c0e900e76472fa6a1508781a66044d257300e788654459ba15a80a400c97029498858e17070d537126efa0b2485a4483a81ba92bf00d3b037a1a858200a16490a72044605c382e580b4890750375237591bae95f8069d834f80d4006a506bf836181acc1880444d81c180e68040e04cf013a010f66fae08e88592430a214e4088c090e04ef013d013d4071107130399c1cd40ebe03cc01e900f52062403ce26f91170e0b9602e501691133c04e80dd481ba91bac8eea469d834f80d4a0d7f06c306fad0874087b444d21058af8c1311131c895602f1012f10998887e2ee505924da386f5c0bd286f446f5a34ec0d4006ea037e01691184c85f61dfd040142c92176837088d3b069d0353c0d840d9606d3036f80dd405a442d286ef0099494aa42140206c09c20f1744e706ef81dd484ce3753053902231bb08200a14e4088c04b10dd32206c12d40f1744e70267837520eea4afd22ebc1bd48d3e035301b0010f6263a0878145c4ae6160c8200210050b228415452f0105837120eea4267010f0113495cc065322cdd0c90052906478194019fc081a422001091152c88bf0231016001e7c8f1743020acf8afd22ebc12be0dea49b304c582c9214e40d4a06ba06bf81bc80de80df602f5230990c248b5e02d2217651bac8d3e035e0361836e086041e7d0401429c811181e2e89ce0dae013292966887e040d821ec0988899e04ab011312ee40ca6425e219200d145832080285390223012c412dc881b0da5a21ec17dc04c444cf03ced12ac056a0a10a68bd08c24fe20802881b27d105e945bf06128d46230180c2486fc4350037acd0e416490a841aaa0afc06c450b3805ca05dd06a6d0de88dea46f5a34ec1a7c06a00358835ec1b5c0dfb0353035d80d8006fc0613218490c000c0602e081700362a0f3e0200a18510a7204460315262010c5c0bea0207021ec296084b004c7897b8200a11d110de043915370401423a216490c289ac845c382e580b4886ea46eb2375d1a760d3e0350035fc1b5e0dfe0d6b0267809d01aef0d6ea6bb510dc04380707038580e2a0e4607278161428b8062a4cf78e1a843381c18a534100508e89add4437021bc087004390707038580e2a0e4607278153928b805e204c70e1a8a532226c1cb60734073703a1c0e906b3613bc0711073383af80f3007a403d48267809d0145c0adfa21d810ee161c2c1b06144d5ea1890292e853906f5269981a7c06e2057f84fa458dc16490c2885390d55a1bd11bd48deb4d33034ec1a7c06a00375037ec0dc406fc02d22309917ce523234ee18520b2486e646e7a1ba11a7606a0035081ba80df806f60d4d81691172c0c2645af05ea82e502ee82f4c2b781f5e05924d4622e580b9405a446eba1a801acc0e7b038e03cf8c4043cf81cf6071c0d1d18808258098f8cf601f08d2ec16490c2885e942f5269ec184c861245af018b80c7452421bec8d3b0375037ecd10c17a934e2946d431701ba934ce309a0b24861442f4a17a90bbc149445af018a9184c8dfb469d8df682c921bd11bd68d3b035001ba80df805a445f58c26871783cd8d2ac14e40dc206e634a10db606df015542b2c1ce4d27c17a50bd48b5e05bf05a4857f8b1b8c4021ac51acc8d3b035001bd01bec0dd70ab0818510bd28c264309218e8a97416491acc9a3a435002e580b9450821cec62020d628d66435a234ec0d400d46037a0375c0e0005e94d1085ea8473a267809d008df432ca32d90c900c97065d019501134844c443b8110447f416490c288bbe05dd851a431542eec2f4c2678cfa413e428d41ef915bc1ec60fe88ade0fb90ffe33cb05914613a3ff80a7c8a7e457b02e6c0b54175a0aa0044108950f5642b88f3a82002239d33f6081a42170115808e08659432d219200c940cba033099e78473a323d192c8648064b819800cbc679e33cc67b2080088e7443b021dc809c17604c7434e91a76351e2eae3e3e0800945311cf06a006f585e98ca788fe82a899e387f322b787db4676d1eac8ade0f3d0ffe07ff819d01a6e064126ef19860cc2a127833ac8520331b19d343b922b783b3467411fbe8ade0fb304004473a1645336c844e044f0227c1d1c074a4237215c40cb2865a465ba39dd0c90064a064d01a281a0e0679055ba14d90a688b4e05b58b378cd4a21d810ee043c0b0e19b08a9e88fe8cc4066b4cc6c66ac200466a830f811322d6058b609d064da08008591444d25730194c8ca7432a219200c940c970647833d8193e067e033c014d90a688b6b0cc402cdd0b4c05a8053f229bd0a54081a420ca1158331407d642b70fba82b882b787cfc3f9d15bc3ede08620759456f07528ae208e782c8a5550613c16490c2885a205a302e680ba005d102e9018a00c520722072383a180e88076c07a383db81f7e0b3a059f0311820da9075037a237a91bd686f6469d834f80d4006a106a781ab00d620d77036101a981aec06c006cd01b881abe0d9f0c400636d0ad019160ca626374c87c21dc15ee0455122f099e0c942144431ec19270c8701d59093c18de07d3264f108e88539047f824d815fe2c7a08e8890f4244064d8113485510f8904004473a32990ca88648064b8323c19740cb6047f2237d08e08460022b081a8c90851a8c8701d5909d407f0456f07da89fd0cba823a263783238090f427d0f0e823a214e411fe0aff0c698b1e822a84708272814480a2818dc0c7b02678321a0756456f87da824f0642831023c9a11ce84744c720243d091018f30c6702c7911be84704230823f90fb4856e058303e990f8887cc422b01544b1ac10e80878098e1def04004473a11d1091c057e04c703e991dee843c0c670237d08e08461023101158809c11d10a7208ff0c4382c7915fe856e0fb504310f8904320f890590458fa15e80b0018840793263290a24634a09341332080289964266210a44b7432d9192e06540a340449823a2622c314a0756424f02738310e090f4978a1220091c091e02bf013f8131c0fa6477ba1338087818b542a818868473a2269194c865443240325c19740662065b023f908c20496446fa236d0882055928250474429c8625d11fe0936024c02bfd0a348471445d822e813f694b7025804c68200a11d1088c090f448d8239908e28426023622c1812dc0445132f0474442b810c0223c1d5a0b081f6a290c1f320cf014d20a0404cc4c3fa275878745c8423a411d125e2849a163f040042c8a58302c5884e90274060ec2c9a61420e9884a225630e9b425113658200216451ffe180b42a1015481f0c87e907eb81c800e820ed703d103dac0fbc077a4b06058b109ca0a1a0507813a409cc04e803f621e450f0a87544322813e43066983b040d2323d0c92864803250331c199c0cee0342019d8307e984345930a5a82c8a2cdd095c0b7612ed0fff0535229ad0a402b6a11ce887f09fc023f9197486480663833b8b34c100111ce847447ff85dc808988ca64653a19510c90064a064b8323c197406620332019e0103488fe441f0124030188521029b229a90ad005280423012590fb085800235018102edc8acf4250036fd121e8d3e0d6516380b23061447ff85d202fe28c8e028b01908190e064502f303f5c0f4407de03bd23e590fd8862a4274853541bf6961f069d85dc81afe04bc44ab098f820025d542d4c8f5a0b5802069107c04400bb903e381ffe17da1f0d046011bf040042c8a5354097889774a1d24e9c08440b562f1f0a57166f0591477721f081e6c0739071783b1c2efc17b30ba1a1398096404ba44bba16a0166e8b6b0be10239d2c6a044c447f23299118c51c611ce893a047f232e90c900cc7095d040143732373d1a7606a0069d0357c082a88ba08e304004473a1645184e8ffe0274853540978897744238108812ce04b203c0a2cdd1e3684f905ab027582f1e849c049d0287c2edc88fe42c0032e91976864803250349c19fe0690060da2a5918d62ede11ce96350226223f9194c865443240325c0cc40692069701a502aea0c1b45ffa14000b02125a163405890bab83e3d09d214d504bba12c80f028f1b427c82758bb7419a127f08c97049d14668200a16490c288502028d2366d0d9c8d3b069f034e80dd40dfb070381b00082a895e04c7a2f18175e05d802d2218a90c0c18fa15bc1f022a7611321ffe160c0b162286809d204e60274059341f2c87ce07cf21d4115cc5a920f9887c44b06058b114345936080096a40b5325ac01034883e022003d682e068eee478da4d141f1e87c2079b01ce41c5e0ec7027605c81170e172b0f0305b8176f0beb0b490474427c85be11bec86fc469d81a800d620d9e028d224fcafdc239d2e0413f8047f232e92c6a8648024e02868198e04bc4257216941ddc8f1b49a283e3d0f8407814276013e40a348d9b46cf234ec0d4006ea037e04b40b7c43ffc7c343ffc0920093a0226232990ca88648064b819a02de63e1a0c288612461321808180e5b4a0c288446077723c6d268a0f8f43e103cd81eb40739071783b1c09d816c3025e225dd287489560258816940f0284f90b68a34f80d500d8606fb8111413348bc705df02eec184c94de299b047442c921ac80d800dd60487a263d0b4892d0025081760180e105b4a740612827401e051d3e84f90251014691b3686ce46cf234ec1a7c06a0069d01ac41c0e0d6b036001b241abe598e11ce8c8f464b21920192e0ca6032f023f91274044108990fff0a618f968200211d11ffe160c0b1621394143404e80b2683e590e3207ca073b01e700eca07ae03c123bbd1f3c878e43a8213e40a0404a2028d2366d0d9c8d9e469d834f80d400d3a03588381c1ad606c003648357c2cc6864806530331c199c0cee0226259a410348649432501948088484900487a22d8123e955642c401808177c18fa080084210210029a912ec8521095d04004200a239d08e88c8f065d0206911fc883e024801055121e895e022e0247d131e847144d7a55590b100bc60270063e82002239d0b229635047f2110408988ca64653a19510c90064a064b8323c0cc80668033c020690a540a6a429082cdd095c096712ed0400465d219790c900c9706530325808988440103504004473a16452c1a95f10b0f81131127413f8047f225dd197495d5206f08e742200110481c4100111ce868a468ba1a310c900c970327032980cbc0c9b047f220691274087f0899160b48e98591820025775127415f10226221fc10348c8f4324a19200c940cc70667033b80cec15e3097904a1121f0baf05cb05ea823a2185115dc0aef163706a00d990591459315df8200232990ca8943a43240325c0a420c8f0334019e014d4881a442389778ac9948382c8a56700b228b374290829685354100111ce859149fc023f912ee8cba49cf21920108e096706771319829005368ab5a2c187dbc164523a6570a11ce868a468ba1920192e0ca6032f022691274093b11fd15bf449d024ecadb42269194c8ca743240192819ec068a033f029bcad64100111ce93f8047f225dd1974939e432401080194c225a0b22889a4a2e03299194e8654432401928192e0cf60332034780cd004bc49be2510c164c12ba0bd285ea42ef02ee8174c14952aa505ca05cb05a482c922d68a4bc16450b880b8e166f05d80c550b5a0bd114a40bd306144a79a54e909a20c5e030a21b991b9c8d3b069f037ec1bcc14d40c55041e149f05914613a307d183c85f202f882cdd17f418822958309e0c2886d4436b234ec0d4206e606ff93e483e022c180b2484d005df817a10bd2946345ad02dec2d24161423664b8a172c4b422a748c2646fba1bf11a7c06a006e782c7d0b0a0586023a2503030a42e78537c34eca4c411d10b2486144a36816910c5493e10380216411a8c093f025081ad0487c1001192c0d17040d2535490e45354243850ea23dc329e259432ea0b722cde0c90329a0c28951f0a89254992a5c12b142c8228b80dcc85ea469d818b8a42c11d10c288519049f812840bd4890f43171400823a2543d1b9e86a0037e03099145c525e0bbc058502f4a2c6d145c04d106e72373d1a7c06a006f301bf029a8309a08e894fe0a8401641145e093f025083099121e90691bed061443732373d1a7606a006fd81bf00c548c264517146d82c92185129e6851902c821b991a760dfb0315218b817ce502a0b2485e942f5251b416bc525215f606144a02a18a9127e0586282b06a00df90d3e1b7704f6022a82bdc08e08917432d21928330c1180212416491bf68dfe469d81a801bec0dd70613217d82d24421c2c8c16490c288539031081778179c8b5e0bb30bea0c551454166f043011b70ffe0647019187f343ffc1f0c8e9f45730f8f87ff01f150aa43dfa0df8309a12ae206a09582cde0ba8130a0b002a5a0ba82cde0800885e042d081a823a214e4088c048e10f70446035403618a53c17a5132c86f4469d86c2863f93fd837f062a82230289c127e0445099514a308e905d805d7949486eba4d090d40093f025093fb823a21bd127e68d3b049f812840d62243e177e17a60ba829fa0af429fe0b24861442ef02ee80c5485a446ff21a806ebc18a915fe0585163705e94a368177831542c183ed437ec315418c0177e17a2184e8ca64653a19550c90064a064d032e81a5c0ce606750403d0c4084f8063f814002884484c44d419200ca01092133e1df227f048720b2485e942f522ee8175c169210fc1332196e237e0ca811320a04271a09a4137a0a720b1f4373234ec0da80dae029c0a9a821e022690ca88c970334012f10958095728751434194d0c8f065d0206910fe23fa192c206a0cb4864a1a0f0614429c81b501b5c0dfb029c0508854d43ff813b43c3e08008c2747ff021d80830095a04ab938286e7a1a806afc1645194c93a7286b090f44fb851a859ba19203454323c19741052443f900f829c84eb91334853846c3234f836ac18510dd48dd7469d81a800dcc0dfe283105850c5504e809750dd70b490614437a21bd91a7606a106fd81ba00c548585163f062a458fa419c6fdc2eb831543299194e86480325033d80cfc4f8a0d6406fe202d05a445dd0bce8346220690c9c326e08e8861442bf02bec121e862a435a2351838041900310422e820ac3598487c1920693c192033843339259a4ebe0b0a05de09e40a9a823a218510de886f6469d81a840d620dfb0374101a857f062a85830f3e829c8111810f604b0098913b00b210c97264f0a6f0a7d0614437321ba11a7606a106fd81bd80c548bae0bd508ba15ff053902c301110163e86e6469d81b501b5c05380a9d06a006e782c7d160c1f72148c2cde160c1ec60c288dae49dc8daf82002239d08040876044b222691274093b0221223f90ca4864a19770d3b069f01b980de806fe02c822c7d0bd085850318062a899608e784cd22a6d0d8a8d460db106480647881a835010478200232990ca88648064b8323c0cd0081a44b38977865d232ed206e86480325021d8194c065202210896844d214f9194e864a0cfd081a4803219250c90064a0653019480884113211ce8cce433421920192e0cba032a12bc853f214f90c58175a1ffe07e84251075582c8a2cdd14de05aa05ab8a7e8473a309d13be04f00a21047443752375d1a7606a006b503598123e243e0a3484e446cda34ec6cb4427c28d434f8360411d10c2889e604f503a6d1dd48f1742622275c0d809066469f06ce8473a1645184e857402bb03ef8166e85aa05ab8a7b820021645184e887604ad01060166e8b9b05cf0a7e869d86ea82810f1a82810f1b827c928f87ff07c5830a2375d207486a00643019101bfc18aa0b2486c203750266912d61692080088e742c8a12900ebc0ecf02020203c097890370334223f9192e093b043b8195044d4206910ec226a080088470210825dd213c11320b228665067f01a281a3e1317059ba1484535410010cf4864e0335012f112ee894709872110025a43ff80a908a9645370bb782002239d0b228478049d0110413fc044c4653219510c900c970647819880d140668024b212f112ee88c604a382598103487d907db926e823a21bd10dec8d3b035081ac41b3e06e824e3047446b304ae8487c3ff819fc0d1f05db8a96823a218510c548dfb46ffa1c011a7606a106a30366c0dcc0d7e035a014690b20891e0487a1610964c16490b940f5a0b4906481975067a4327066a83240cee8933225ed09f23c1a0c9033fa0c900cee14d7059143450346c166e896602ff014a45bbc226910ee23fa08e88d9e06e781469123c164220f4863c0bd3098612f70648191f040142c923ff81ffe041404a7812a0095204aa03850385c1cb4072e075f81d800ed2076a076ba3b681db60ede43b801dc4103c041102cf0168023b2074c424f0491824bc04d00946126d837b214690d42367e08e88614493e818a91bf68700469d835181b3606e6035a014690b20891e0933090f823a21851161c063c04cb21b091b0c8d3b069f0366c0dcc06b2028d21641123c243e12b42cde0c288b1f4373234ec0d840dfb085d062a823a21851161c049a0315213290dfc8d3e1b0d05110513043c008e886144926231ec0c548dfb4380234ec1a8c06c8037301ad00b20890f448d9095830a22c7d0dcc8d3b06fd814143154239d184e853902230315809a011ed427f01444086012014373237391a760d3e036101b501b5c06a606b581b000a7010c5075b210f8099c043c0274047fd09100afe048fa229c241c8648065d034b811fc862049088484824361d9612ae12f20a040bbf075da153908c2087e046da1125211e32da0b0248420b00050209058ebb8653022690aa23b1e11ce8cba0331023f908c20496443f01104132e8bbf0ecb0590457f011d10c2891f4058fa1641237a0c5e0487a1ac51a7606c8212d04744373234ec0d620504121f0ccf43250cdb823a2477423c08d3b03588243d237a0b1f4374a35180da0051a44fb075c830a2366c0dcc46d213f40afe23610c9a196f045615f5053902230466523a289fa219b0d3b0de905c602e40b37823a246b123948d3b03588243d09a046f60c28844606a381aa80d5c06c80373016410c640c5e057d81360117c44c608e8849a049b046dd0d4206c40995061446cf81ba0217e146a0c2886310318014690b2086d046a306e9823a21118163e86e646e7a34ec0d4006b1036101a901abe090f426804675125e4626088c1189423a224b8265411d1225c914148c004274163e86e646e7a34ec0d4006b103520357c121e908802230219823942259194c8ca743240192819ec067e05378a7f823a223fc22d08a2602f2042748bcc148459bc1118163e86e646e7a34ec0d4006ac070381a901abe06f1031f221980b988472430081808236411d1088c115146e72373d0dd086e9469f01a800d420d460360037980d480d5f037b01b4022a8108e42461131823a21118123444c608e88614458fa164118f6091b048f014691b368d9e469d81a800d580d9606af84250238c11d10c2884460315237ed0e008d3b06a30351c0d5c06e6035a02c7d0b209130448d82198473411d12178243e08e8861442230446c0c548dfb4380234ec1a8c0d47035701b980d680b1f42c82219808e488e6424c101488822443d0dd086e94350835180dec06d00268018510bd290e321e30474430a22c7d0b208c7b031e0247809a0051a42f4a42f46cfc11d121fa0b1f4587043f1121e84d121af04d021d90474430a214e4161c063c0487a1ac51a7606f2037a017645e7431e828d411d111fe10a6085c8b1f830a21b990dd08d3b0350837ec0dec062a45df05e9823a214e4123c09f702c8237390dd08d3e0350837980dec05d90bd506144358a1ad11a760d46037301bd00e000b1f481e05e9857f016411b9c8d3e0353035ac0d80109a42689097830a218c80c620590480405ea8319059082c20acf835086f682c20ece83250ccf85df0996830a214e4088c06e646e721ba10dd28d3b069f01a841a8c0dfb035301b001bcc06f60368018a910f6423a08e886144587024d80c54851a46fda34ec6cdc423c33442c1c767422d8116e2fda087c091f445b075c82ec04c5826c075c84d7875c830a231ec160e0c760271046c864b8654830a214e40a3484c4063d017642f4411a076741714171e2cde0c548c7b0a35051a44d7a26fc26a4259809640b3744ad081a86370c1b82c207b1830a236781bfc051a4319062a82c921b990dd08d3b035081ba80dec05a442c9218510ba005d10bd10d3b0d6306b1469d86e6823a2185113cc09e70a350474430a224180b0c07ce0c550654464b8678823a218511acc0d9e06ff0243d0c5489f70282851a820023ff80edc07b910350c2742a8014f914fc8548431601604310411d10c288d6606e7837ac1bfc090f458fa16410bd28afe031e062a827284ba823a2409430a423f908008cba432f21920192e0cce064b012f112ee89471035047442c92185113bc0f3f07a381ea00b4886ea480f8dd7823a218511a748d3f469d81a800dcc0d6606ff02c7d0b20858502c3018a915fc243e1236243e11fc881a432f2325c64b4239d1ffc07a603f108fe8647017a50b2086f6435086e882002239d191e0cba040d23cb80f6423fa

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19011 23106 == neg 8 ||| neg 20 ||| pos 23 ||| pos 26 ||| neg 32 ||| neg 38 ||| pos 43 ||| pos 84 ||| neg 87 ||| neg 96 ||| pos 100 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 20 ||| pos 23 ||| pos 26 ||| neg 32 ||| neg 38 ||| pos 43 ||| pos 84 ||| neg 87 ||| neg 96 ||| pos 100) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19011 23106 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 15] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 15] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 36 0 [37, 38, 52] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 63, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 63 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 63 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨(sz.holeEC 9 (by decide)), (sz.holeEC 11 (by decide))⟩⟩, ⟨(sz.holeEC 12 (by decide)), ⟨(sz.holeEC 13 (by decide)), (sz.holeEC 15 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 16 (by decide)), (sz.scStep1C 9 (by decide))⟩, ⟨(sz.scPropC 10 0 (by decide)), ⟨(sz.scIncC 11 1 (by decide)), (sz.scIncC 12 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 13 3 (by decide)), ⟨(sz.scPropC 14 3 (by decide)), (sz.scIncC 15 4 (by decide))⟩⟩, ⟨(sz.scCapC 16 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 20 ||| pos 23 ||| pos 26 ||| neg 32 ||| neg 38 ||| pos 43 ||| pos 84 ||| neg 87 ||| neg 96 ||| pos 100)) (b8 : f 8 = true) (b20 : f 20 = true) (b23 : f 23 = false) (b26 : f 26 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = false) (b84 : f 84 = false) (b87 : f 87 = true) (b96 : f 96 = true) (b100 : f 100 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 41, 46, 52, 65, 77, 86, 168, 175, 193, 200] := by
    by_contra hno
    have : (neg 8 ||| neg 20 ||| pos 23 ||| pos 26 ||| neg 32 ||| neg 38 ||| pos 43 ||| pos 84 ||| neg 87 ||| neg 96 ||| pos 100).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 46/2=23 by decide, show 46%2=0 by decide] at ek; simp [b23] at ek
  · rw [show 52/2=26 by decide, show 52%2=0 by decide] at ek; simp [b26] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 175/2=87 by decide, show 175%2=1 by decide] at ek; simp [b87] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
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
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u3.mpr trivial
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1 extraU2 extraU3)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b26 : CertH5.Sinz.extAssign p w 26 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (26 : Nat) = CertH5.slot 25 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, true, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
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
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b87 : CertH5.Sinz.extAssign p w 87 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b20 b23 b26 b32 b38 b43 b84 b87 b96 b100
