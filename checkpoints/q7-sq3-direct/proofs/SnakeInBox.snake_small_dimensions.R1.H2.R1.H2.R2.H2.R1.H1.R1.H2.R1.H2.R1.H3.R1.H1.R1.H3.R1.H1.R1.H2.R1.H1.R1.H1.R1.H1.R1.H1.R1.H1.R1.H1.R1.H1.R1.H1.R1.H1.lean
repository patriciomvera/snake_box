import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^562-1)/3)).log2 / 2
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


namespace C5Leaf
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 9060786307)))) (.fork (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147))) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 13087432835)) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))) (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))))) (.fork (.fork (.fork (leaf 20341837570051) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 8246941245443) (.fork (leaf 39033266823171) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39035280089091) (leaf 78624276406403))))) (.fork (.fork (.fork (leaf 83022322917507) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 1122313) (.fork (leaf 22541666164741) (leaf 40133852209157))) (.fork (leaf 40134925950981) (.fork (leaf 40134926082057) (leaf 84122371432583)))))) (.fork (.fork (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))) (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117))))) (.fork (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017)))) (.fork (.fork (leaf 118482109704489460334379140) (.fork (leaf 118482109776547054372307076) (leaf 118482109776551452418818180))) (.fork (leaf 118482109776551452888604806) (.fork (leaf 1138699) (leaf 14844279480323)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 85221748859011) (leaf 1155085)))) (.fork (.fork (leaf 42333143932933) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 86321394720901) (leaf 95117487743109))))) (.fork (.fork (.fork (leaf 95118293082253) (leaf 95118293049477)) (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269272494218)))) (.fork (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 43433863667727))) (.fork (leaf 81604190059559036492267526) (.fork (leaf 81605370651179753903570950) (leaf 87420906365063)))))) (.fork (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999)))) (.fork (.fork (leaf 96217938911367) (leaf 113810124955783)) (.fork (leaf 113811198828687) (.fork (leaf 120295719893919480815894662) (leaf 79724190736521))))) (.fork (.fork (.fork (leaf 114908697059469) (leaf 114910844559503)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 116008879808643) (leaf 1220629))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (leaf 46731190509573)) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 99516339658901))))) (.fork (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 122109330011298504329281668)))) (.fork (.fork (leaf 1237015) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))))) (.fork (.fork (.fork (.fork (leaf 47832447049751) (leaf 84022336846697872777953286)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 100615582834823)))) (.fork (.fork (leaf 1253401) (.fork (leaf 18143619768341) (leaf 13745439023113))) (.fork (leaf 18143619768329) (.fork (leaf 48930482233367) (leaf 48930482233365))))) (.fork (.fork (.fork (leaf 48930482233353) (leaf 84626873552489231146975240)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 119307280490633))) (.fork (leaf 119309428007049) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 3959660571)))) (.fork (.fork (leaf 6107144219) (leaf 3959676955)) (.fork (leaf 6107160603) (.fork (leaf 3959644179) (leaf 6107127827))))) (.fork (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 10537361555) (.fork (leaf 12550643867) (leaf 14698127515))) (.fork (leaf 10671579283) (.fork (leaf 12550660251) (leaf 14698143899)))))) (.fork (.fork (.fork (.fork (leaf 12550627475) (leaf 14698373275)) (.fork (leaf 1286173) (.fork (leaf 51129505521691) (leaf 15944730714125)))) (.fork (.fork (leaf 51129237069845) (leaf 51131384569883)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 121506572230805))))) (.fork (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 1302559) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 52231030431771))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 1318945)))) (.fork (.fork (leaf 35736342749209) (leaf 35736342732825)) (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677861009))))) (.fork (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 1351717)))))) (.fork (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528088969221)))) (.fork (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528357404677))) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))))) (.fork (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))) (.fork (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (leaf 56627600613383) (.fork (leaf 56628540203047) (leaf 88859811084653856798556166)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 127550160255335989672951942) (leaf 127550160291368085226799238))))) (.fork (.fork (.fork (leaf 1384489) (leaf 57727112241189)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088)))) (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128152926073696271925018760))) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 24741897609229)))) (.fork (.fork (leaf 59926403964965) (leaf 33538124849165)) (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))) (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238057828838834188) (.fork (leaf 90673421238059478307602444) (leaf 103915460010125)))) (.fork (.fork (leaf 130304812884133) (.fork (leaf 130303739076749) (leaf 130304812884109))) (.fork (leaf 129363770408741611182047396) (.fork (leaf 1433647) (leaf 91276186993368266130636814))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 91277957943849737030778894)))) (.fork (.fork (leaf 131403384938639) (leaf 131404458745999)) (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 35737416622121))))) (.fork (.fork (.fork (leaf 35737416605737) (leaf 106114751783057)) (.fork (leaf 132504104607919) (.fork (leaf 106114751766673) (leaf 132504104607917)))) (.fork (.fork (leaf 106114751733905) (.fork (leaf 132504104607913) (leaf 132504104607889))) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))))) (.fork (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995733) (leaf 99517816152213))) (.fork (leaf 103915996881045) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220))))) (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 1499191) (.fork (leaf 65424633258007) (leaf 93694038668630720082395158))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 105015642841255)) (.fork (leaf 105015642841239) (.fork (leaf 100617327796375) (leaf 105015642742935)))) (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902))))) (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))))) (.fork (.fork (.fork (.fork (leaf 106115288719541) (leaf 106115288719529)) (.fork (leaf 106115288719513) (.fork (leaf 106115288703145) (leaf 106115288703129)))) (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (.fork (leaf 132990990575935767857922200) (leaf 1531963))))) (.fork (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691372719)))) (.fork (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (leaf 140200686117023) (.fork (leaf 4362592317) (leaf 4362592313)))))) (.fork (.fork (.fork (.fork (leaf 4362592305) (leaf 4362592289)) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921)))) (.fork (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543137))) (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985))))) (.fork (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))) (.fork (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953526449))) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042086981)))) (.fork (.fork (leaf 46734412128261) (.fork (leaf 117111478853765) (leaf 136617030250594996665729156))) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 47834058006599)))))) (.fork (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56630687948871)))) (.fork (.fork (leaf 47834057990151) (leaf 98531217785703672605851654)) (.fork (leaf 113812943986823) (.fork (leaf 137221566992414602499211398) (leaf 137221566992417901034094726))))) (.fork (.fork (.fork (leaf 1646665) (leaf 44535120453701)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754527523827993837576)))) (.fork (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 137826103698209809360273604))) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498)) (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 59928820162629)))) (.fork (.fork (leaf 51132727140365) (leaf 59928820162573)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))))) (.fork (.fork (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 1695823) (leaf 44535523139655)))) (.fork (.fork (leaf 52232238784587) (.fork (leaf 61028331806795) (leaf 44535523139599))) (.fork (leaf 61028331806735) (.fork (leaf 61028197556239) (leaf 61028197523471)))))) (.fork (.fork (.fork (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)))) (.fork (.fork (leaf 131405532684431) (.fork (leaf 139639713815582235803861190) (leaf 1712209))) (.fork (leaf 44535523156041) (.fork (leaf 101553901350691461298454544) (leaf 132506252353743))))) (.fork (.fork (.fork (leaf 123709085573265) (leaf 132505178595473)) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321)))) (.fork (.fork (leaf 132506252353681) (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506))) (.fork (leaf 1744981) (.fork (leaf 64327672045651) (leaf 51132995624981))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64327135158341) (leaf 64327135158293)) (.fork (leaf 64327672045589) (.fork (leaf 102762974726248130400632900) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 134705007239381) (.fork (leaf 121510599237781) (leaf 119311307415701))))) (.fork (.fork (.fork (leaf 121510330671253) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 65427317907539) (.fork (leaf 65426781003799) (leaf 65426780905495))) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)))))) (.fork (.fork (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882133)))) (.fork (.fork (leaf 48934106603545) (leaf 66526426882121)) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426865737))))) (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526426767385)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337)))) (.fork (.fork (leaf 119311307448473) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (leaf 136904298930329) (.fork (leaf 142662397276985583665217688) (leaf 1794139))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 51132995575837))))) (.fork (.fork (.fork (leaf 68725718491165) (leaf 105181121531399715726983196)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 143871470688569400049107100)))) (.fork (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 52232641437727))) (.fork (leaf 69825364418591) (.fork (leaf 69825364353055) (leaf 140202833862863)))))) (.fork (.fork (.fork (.fork (leaf 123710025097375) (leaf 140202833862815)) (.fork (leaf 123710025179345) (.fork (leaf 123709890961617) (leaf 141302345441489)))) (.fork (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968))) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226))))) (.fork (.fork (.fork (leaf 6913040483) (leaf 7181475939)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307)))) (.fork (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067))) (.fork (leaf 6913024035) (.fork (leaf 7718396003) (leaf 7718330435)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 7718330403) (leaf 6644326435)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235)))) (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363))))) (.fork (.fork (.fork (leaf 15504007331) (leaf 16309379299)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107)))))) (.fork (.fork (.fork (.fork (leaf 57731139264581) (leaf 57731139264549)) (.fork (leaf 64328745918563) (.fork (leaf 64328209031205) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))))) (.fork (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 125909316706469) (leaf 1892455)))) (.fork (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311))) (.fork (leaf 57731273482279) (.fork (leaf 65427854876743) (leaf 65427854876711))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643239)))) (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))))) (.fork (.fork (.fork (leaf 127008828350631) (leaf 1908841)) (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289)))) (.fork (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561))) (.fork (leaf 66527500509225) (.fork (leaf 108807456308923179341512744) (leaf 136905372803303)))))) (.fork (.fork (.fork (.fork (leaf 132506789404873) (leaf 132506789404841)) (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388489)))) (.fork (.fork (leaf 132506789388457) (.fork (leaf 128108474212521) (leaf 136905372803241))) (.fork (leaf 132506789159081) (.fork (leaf 147498100659037338362216648) (leaf 147498100627510491568734376))))) (.fork (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723)))) (.fork (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 1941613))) (.fork (leaf 68726792429645) (.fork (leaf 59930162339885) (leaf 68726792233005))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110016824881924623630630956) (leaf 139104396091621)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 148707174039094307952623788)))) (.fork (.fork (leaf 1957999) (leaf 69826438291535)) (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 110621361578709332567834702))))) (.fork (.fork (.fork (leaf 110621361578709332567834670) (leaf 140203907735783)) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759)))) (.fork (.fork (leaf 140203907735727) (.fork (leaf 149311710744885116767158446) (leaf 132507192107241))) (.fork (leaf 132507192074449) (.fork (leaf 132507057856721) (leaf 149916247450678124873580752)))))) (.fork (.fork (.fork (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112)) (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))))) (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))) (.fork (leaf 66528305913909) (.fork (leaf 112434676543674628493180980) (leaf 151125025727869210456785108))))))) (.fork (.fork (.fork (.fork (.fork (leaf 151125025727869210456785076) (leaf 2023543)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223)))) (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 65427854778423) (leaf 140204310323383))))) (.fork (.fork (.fork (leaf 151729341059218685667492022) (leaf 2039929)) (.fork (leaf 66528440393833) (.fork (leaf 66528306077753) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825339064) (leaf 122)))))) (.fork (.fork (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615731) (.fork (leaf 8389615723) (leaf 8389615707)))) (.fork (.fork (leaf 8389615675) (leaf 8523833459)) (.fork (leaf 8523833435) (.fork (leaf 8255332459) (leaf 8255332443))))) (.fork (.fork (.fork (leaf 8255332411) (leaf 8255266907)) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))) (.fork (.fork (leaf 16980599027) (.fork (leaf 16980599019) (leaf 16980599003))) (.fork (leaf 16980598971) (.fork (leaf 17114816699) (leaf 16846315739)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16846315707) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))) (.fork (.fork (leaf 70926889607261) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 114852675792886373586534460))))) (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149)))) (.fork (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 70927023825007))) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578824415)))))) (.fork (.fork (.fork (.fork (leaf 140204578824383) (leaf 154147487882384119948886206)) (.fork (leaf 70927023808577) (.fork (leaf 70926889590849) (leaf 141304358904001)))) (.fork (.fork (leaf 141304358772929) (leaf 141304224686273)) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 141303419248833))))) (.fork (.fork (.fork (leaf 4235779) (leaf 4268551)) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4366867)))) (.fork (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4309253))) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4210967))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))))) (.fork (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4292893) (.fork (leaf 4325661) (leaf 4210975)))) (.fork (.fork (leaf 4292895) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4309287) (.fork (leaf 4227369) (leaf 4260137)))))) (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4292909) (.fork (leaf 4309293) (leaf 4358445))))) (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4210995) (.fork (leaf 4243763) (leaf 4276531)))) (.fork (.fork (leaf 4325683) (.fork (leaf 4358451) (leaf 4227381))) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4325685))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358453) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4358455) (leaf 4292929)))) (.fork (.fork (leaf 4211015) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))))) (.fork (.fork (.fork (leaf 4342089) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (.fork (leaf 4309325) (leaf 4342093))) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4227409)))))) (.fork (.fork (.fork (.fork (leaf 4260177) (leaf 4292945)) (.fork (leaf 4211027) (.fork (leaf 4243795) (leaf 4276563)))) (.fork (.fork (leaf 4325715) (leaf 4342099)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4276565))))) (.fork (.fork (.fork (leaf 4342101) (leaf 4211031)) (.fork (leaf 4260183) (.fork (leaf 4276567) (leaf 4325719)))) (.fork (.fork (leaf 4342103) (.fork (leaf 4227421) (leaf 4243805))) (.fork (leaf 4325725) (.fork (leaf 4211043) (leaf 4243811))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4211047)))) (.fork (.fork (leaf 4227433) (leaf 4260201)) (.fork (leaf 4309353) (.fork (leaf 4227437) (leaf 4243821))))) (.fork (.fork (.fork (leaf 4211055) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4358523)))))) (.fork (.fork (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4292989) (.fork (leaf 4211071) (leaf 4260223)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4424073) (leaf 4456841)))) (.fork (.fork (leaf 4473225) (.fork (leaf 4424077) (leaf 4440461))) (.fork (leaf 4505997) (.fork (leaf 4407695) (leaf 4456847)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871))))) (.fork (.fork (.fork (leaf 4555175) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4407731)))))) (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473273)))) (.fork (.fork (leaf 4424125) (leaf 4440509)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))))) (.fork (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4407751)))) (.fork (.fork (leaf 4456903) (.fork (leaf 4538823) (leaf 4424137))) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4407755)) (.fork (leaf 4407759) (.fork (leaf 4407763) (leaf 4424149)))) (.fork (.fork (leaf 4440533) (leaf 4424153)) (.fork (leaf 4473305) (.fork (leaf 4522457) (leaf 4424157))))) (.fork (.fork (.fork (leaf 4440541) (leaf 4522461)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235)))))) (.fork (.fork (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709)))) (.fork (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424177))) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))))) (.fork (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4424185)))) (.fork (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4407803))) (.fork (leaf 4489723) (.fork (leaf 4440573) (leaf 4407807)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456959) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))))) (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543085067) (.fork (leaf 11677319179) (leaf 12080021515)))) (.fork (.fork (leaf 12214255627) (.fork (leaf 483339) (leaf 1531915))) (.fork (leaf 1138747) (.fork (leaf 548875) (leaf 1597451)))))) (.fork (.fork (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555))))) (.fork (.fork (.fork (leaf 1925131) (leaf 1138795)) (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160)))) (.fork (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))) (.fork (leaf 1990795) (.fork (leaf 9663832080) (leaf 9866182672))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83572547584016) (leaf 9663963152)) (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 94567664025616)))) (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232))))) (.fork (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 109960827043856) (.fork (leaf 113259361976336) (leaf 116557896908816)))) (.fork (.fork (leaf 9664421904) (.fork (leaf 14698020880) (leaf 123154966773776))) (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 131951059927056)))))) (.fork (.fork (.fork (.fork (leaf 9664618512) (leaf 16308633616)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075))))) (.fork (.fork (.fork (leaf 11543928876) (leaf 11677319187)) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796)))) (.fork (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 13825064979) (leaf 13825630286)) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 1794067))))) (.fork (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))) (.fork (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099)))))) (.fork (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 92369177608216) (leaf 94568200896536)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))))) (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))) (.fork (.fork (leaf 113259898847256) (.fork (leaf 116558433779736) (leaf 10201292824))) (.fork (leaf 14698086424) (.fork (leaf 123155503644696) (leaf 10201423896))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15771828248) (leaf 131951596797976)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11274616867)))) (.fork (.fork (leaf 11275624488) (leaf 11543085091)) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))))) (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363)))) (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))))) (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 14227767331) (leaf 14228414548)))) (.fork (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))))) (.fork (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899)))) (.fork (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 94569274638376))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))) (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 113260972589096) (leaf 116559507521576))))) (.fork (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 123156577386536) (.fork (leaf 11275165736) (leaf 15771959336)))) (.fork (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248))) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 11543273516)))))) (.fork (.fork (.fork (.fork (leaf 13087637548) (leaf 109962706092076)) (.fork (leaf 113261241024556) (.fork (leaf 116559775957036) (leaf 11543470124)))) (.fork (.fork (leaf 123156845821996) (leaf 11543601196)) (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 16308863020))))) (.fork (.fork (.fork (leaf 98967723868206) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 13087653934) (leaf 109962840309806)))) (.fork (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 11677687854))) (.fork (leaf 123156980039726) (.fork (leaf 131953073193006) (leaf 11677884462))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16308879406) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 12080341044))))) (.fork (.fork (.fork (leaf 14698315828) (leaf 123157382692916)) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196)))) (.fork (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12214296630))) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478)))))) (.fork (.fork (.fork (.fork (leaf 109963377180726) (leaf 113261912113206)) (.fork (leaf 116560447045686) (.fork (leaf 12214558774) (leaf 14698332214)))) (.fork (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 131953610063926))) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923))))) (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))) (.fork (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 14227767355))) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033917536) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))) (.fork (.fork (leaf 16107044923) (leaf 16107659376)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))))) (.fork (.fork (.fork (leaf 1990843) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13825065027) (leaf 13826023502)))) (.fork (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 745539))) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))))) (.fork (.fork (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 1925315) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))))) (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 13422518344)))) (.fork (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416))) (.fork (leaf 15772221512) (.fork (leaf 131954818023496) (leaf 13422714952))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309092424) (leaf 116562057658446)) (.fork (leaf 13825171534) (.fork (leaf 14698528846) (leaf 123159127523406)))) (.fork (.fork (leaf 13825302606) (leaf 15772270670)) (.fork (leaf 131955220676686) (.fork (leaf 13825368142) (leaf 16309141582))))) (.fork (.fork (.fork (leaf 14227824724) (leaf 14698578004)) (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 131955623329876)))) (.fork (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 15033172059))) (.fork (leaf 15034179680) (.fork (leaf 876635) (leaf 1925211)))))) (.fork (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 131956428636256))))) (.fork (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16107069552) (leaf 16309420144))) (.fork (leaf 113) (.fork (leaf 97) (leaf 17))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xffc0fff27f92139814fe05400929ac3399ac684c81fa49402c0e420e4e039401cb00e5c0e5f439801c8113ae0b3b0723b3fd439541ff89fe484e6053f8150024a6b0ce66b1a13207e924a7f04eb03fe81dee07c403ea81fc80ff4076143cb22cec1f7c8a1e02f708efe558c1ff89f264a6a4575929c094f24fb14284014f814fc4d6342c913f549390c2c92070a868143280b37059d82b58281e9b23653f83fe81dee07c403ea81fea7c7c3ff89f2204c8028a13f200ff0071603a503bb81efe07d007ed911c875f41ff84340a19427dd26c8d94fe0ffa071b01d381dee07c403ea81fe899dc1d861ffe4f91071f01c841c9c0728039801c0488e41c820ffc0ffe07ff93e449f2a0458071f01c841c9c072803960396d1cbe873003809360c9b608aef02bd016489f30cb0967c893e54166f3e169f2642c92538c0e187ff12e0074b43ff89f123bbe1ffc4cd20ff307fe2062903850f188b3725d30fd783ff03ffc0ef8ca7f0e4507fe07ff8132024a64a6a4575929c04340a19405b382d9815ac4f7643be215f039143ffc158c4d7f271630ae00af80e3e0390839381c9e0728072d01cc00e02072a472ba15249e80842c117ea21b811f63aa8435a235b90d0a8d6a06b7819601af406ce036801b581b3606fe069f0a1782fdc8a17050d81c990e4a844a4318214900a84c03f452d0295c096c0c864269027dd0c90137a1ffe4d7f2765a12489e2886b4435ca35a80d7406c906ef8488809a0899f44af93cb1142e0a1b039327d24392c2dbd1ffe4d7f0a38aa1791a7c8d3f435021a850cb00659032d032d819f6069a0333019f020d4cdb10393227783e9204c526db0725820023ffc9afe4ee50a38a17a40bd8285e469f234fd0d4086a1432c019640cb40cb6034281a581aac0682034d019981abc067c1d54241a95f104db10393227783c5e4eee0392a18780c58b32445a7010542c2c10059afe08cf02921397d11fc88e72768a12e0413410051ffe4d7f050b8286c0e4c87254f178233c0a4808fe44738209909704ed102682266d24448a070f9b8ddb8365236590d6c0d6f0368836bdfcac3ffc9afe4e51275aa285c0e4c9e2f049b07a7d11cc285e462b023f91a7c86a0445f819600cb40696033301615169e41aa9d6685e928e3040147ff935fc126c1e9f542f234f91a7e86a04350a19600cb2065a065b033a80d2c0d5603410199819ce0d5e033e041a95f1015e10392a13b89cbe86c94365236591b2e8d6a035b035bc0d700d9f0369037ec0da20dfe06d7837b80d884e71273ea23980a581aaf047f21509104c89ea02150504862fa18c11ffe07264278018980c58861a061b813e118ec8525992304014318335fc12be04b8025b0209946e6847202908111834f688fe45fd827b809ec0610432612098200a3ffc9afe04d044cfa7d24097009770393220990c4c0986027f2293c39242dbd1ffe4d7f035a21ae51ad406ba0364837ac1bbe1222049b07a7d09a0899f542f2257c1a7c86a0432c0196819d4069603330339c20d495e10392a12e4096c0b9b51b9a17980a4204460d3da2fec3084241916de87fe07ff935fc1ff40e3603a703bdc0f8807c503ea81fe81cbe8fbe47eba10e40a924dc90d5c217a450bc8d3e469fa1a810d428658032c81968196c069606ab01a080ccc0d5e033e0be209be086b4435ca35a80d7406c906ef81341133e8977049b024592bc20f57427707d2409720f6b45cda1898130e04fe45278f3ea6f5235a89bc286c4435c0365e6f4c1b2409a0890643ff135fc126c1f77048b257847abc24190ffc4d7f06cf824d8122c95e107abb0afd0ffc4d7f036521ad80da21f7726e5023f911cc04f007b5a13e90c4c061a0c594d7f9b7307fe26bf8285c14360f6b47abb36e03e9286c946cba35a80d7006b403620239811fc846935254d7f02f49f3585cda187813cc896f051f237383134a7683ff03ffc9afe4d63453f0150020268caf2535237ed0dfc8ffa071b01d381dee077c03e201f140faa07f207f301fe81fec0e5f46b5035bc36468af6036101b241adc4d8948590165409048481665e01e3191ad2e860ffc07616164a287c0b3204c888e54d7f02a0829fc9afb29aa1ffc4ced0fa307fe07ff935c999a404a90254086501c7c0721072701ca266343ff81ffe07f803fc81c580e940eee07bf81f401fb60e5b64e430b71129e04c89a4b07fe07ff03ffc9a3407f607f703fbd0ff007f9038b038b80e940e96077703bbc1efe07c003e801f441fb60e5b58671272185b8ca6a4264015e41f8ecd222692a10e4122e4b5f05b7a18c196b886c246c32361d0d889df806b501ad81ade06b806ed81b541b5e0dee06cb8488809a0899f4d4927ddc09740b9b4250817980a848610464b052687ff03af9143f29ee1ffc0508028a01444144c0ebe43da308203d4d29f497004cd22676933a50a100a7b2535329c0432821a0667f01ff81ffe0e3e0390839380e50072e072fa1cc00e02057a0395333fc0e40c2bd85930474995707fe253f86c8d1ff40e3603a703bdc0ef807c403e281f540ff44cee03b0a145099661e32843f03160ffc0fff03eb329fc394c1ff81ffe4cd8071f01c840e440e4e072781ca00e580e5a0397039781cbe8730038093242584c1ff894fe077c03e283fd89987333a0ffc0fff07fdb29fc398c1ff81ffe4bd4071f01c841c9c072803960397d0e600701961307fe023a132ad94fe0ffb03be01f5a5ea410050ffc4cb34285014301ed68f574473811a4413417b8995c8540253525b4d0d052f5114f64b2894d507fe07ff838f80e42072207270393c0e5007290396039680e5c0e5e072fa1cc00e6207010657932410a100a7b028a129a94330a1a0605cbff8864d0c8687ff92df01caecc45251da494d13b404ea04eb828781c8e8917262413181164e040145b7a18c1158c4c62435a235ad0d728d6a035b01ae80d8406da06dd81ba81bd63e4946f50377c0900b819063b8c3841074140f48150307d18348b8602f28153855dc3ffc309f311e16de86304240a1b091b0e86c4601b12ac11ad40d6f035c031dc1bb606f406eb837b81b7e381905938503d20541688460fa179460d52f565d9c1ca90bdd2aca1ffe0aeb10d022bbc0af4072a459781524974c125307232245c9842846c25f80317d1ffe09360fc927ad450bc8726469f21a81142e0a9f0313019600cb4129846ab0357816b42f88063b230dc3165302c090286c246c32361d0d889df806b501ad81ade06b8035a0376c0de80de606d78375c1bdc0d9709110267d95de13421ffe042c117ea21b80d688d6e46b5035bc0d8006c206e781ba80dfc0480446bb2fd07ece0726450b8eaa13baa86854a38285e83183032c0a4a10710b69040147ff823e808504bda4575815e80e548b2f25d30494c1c8ca2fd435a235a80dac0dcf03750245c127e04a0253b8542a51da275c2f4886b446b54aa68ba806b483ff129fc1ff40e3603a703bdc0f8807d503f903f980ff44b7c07ebb2e1d975e925344eb028780f2ccbb225dd210e81f7c8b2f02f70eef5fab44c2d976686b446b501b080dd43fcc16d71eea08030aeb0d91a2cbe5d2c1ff894d48aeb10d026c8d165e054925d201e31143c05ee94e50439048b92d7e5ce41005133e84d0442b8108041341ff8126c1f9242f48a1791a7c86a0432c019680d2c0666085e257841eaecb89436221ae01b2e1f7709a1048142501ec983ff01d85818a8a1f02cc0132009d9115a0ffc0fff074f329fc71fc1ff89642ca7f07fd038d80e9c0ef703e201f540fe407fa25b401d85818a8a1f0264013b088e4ca6a42cc9b23a59fa13b0087229304575886813646891725ada1ad11ad406c2049f0481a53d218c10d848d8646c3a1b111ad406b606b781ae01bf606d506d78375c1b2e09360251016d10b540c86429701509968485e902ca9f7084cfa13413eee80aa0ffc078c450f12cd50d848d8746b5035bc1bae4b28620f04016597842c80904848142351938835a235b91ad40d6f037501bf8964ca1a0605c9b2383ff0c38468ba07e6605c8fbe831821ff81ffe0e3e0390839380e50072c03970397d0e6007012584b2c01958a89da0911329a91bbe860e060f01ae83bb806b995cf0fff039030b2d143e04c804ed111c994d4859988494ac744ed12ba10d848d864362235a80d6c06b8035a035ec1b2e22fd0268277e008028ac694e70b6f4f6b87b600b688b9b63358179830852b9845fb29ea0d688d6e435ca35a81ade06ba06bd01b240da806d6037f0377c122e0ac6256b221b822542dbd0c6084824240a134111ac093f0250015093dea05264643225bc17368609355b063047ff83919143c4aab251db2a8d13ae0c770723b2ac0956e86b446b501ba80b622dae1ffe4ab303952613e53d4bfb0777a05957ead06c246c3a35a81ade10733d5b0fff10d0215e80e54afec2ecd0d7a0361100fc241418c11ffe4a3b42730275c1c8eca8a42d5032191bf686fe46b5035bc0d8406ea06b7129e916d6842c0c27816c00e548e5642ca8bfb11acc16d90dd48dd646eba35a80d6c0d6f035a035ec1b0e403f94f509db02be4a6a986289d7e5354165a239469b8200c3ff84ebe38ba819616d2153e0b5b02380591841f0896a0011680859b940f83ff03ff81ffe0ff647f7215f072f42dbd0c6087fe07ff03ffc947685c902e502e580bf00641032101c600e34074c074d81de40f840fa607ef83fd90ff80fee472f232bc0952111646f5a35a80d684a3f078bafd240ec090b22010a22980b240b3b0e74028780fbc85ee8049293020bc01d8188e61f7a1ffc0fff2511215047e843f4343ff03ffc09523ffb471f01c841c9c0728039481cb01cbe8730039881c048596c178039521664143f0b3a8f8e49b824e4326ec9382c9c506579282c942c8edb03dd106a0783c3ffc94224a0e43a112820394c3ffc1cd64a080e4541a820afa39ba50441dd81f3e41a80f13040164e8b28050824473924dea2cee3a4c100516dec9d6454302a38151e0e1f03a001db80f700f9e07d381f600f0ac0c203e52241993c04668449b02cdc1f348a1e02f70490c0a9214cd021702459413e8465022201548a5fc14200a240a2707afa1e910bdc464d20f303cd9114e3e5e8e7241a8239291621167726f60802c9c72070afd240f0a473924deae259388040aa858527020ec8bf491d4f0401440f8104083501c260ffd26fa1ffc0eef8ef3077c8ed7077020d4078685b7a2e5c0b9906a608028b6f43ff03ff81ffe04c82478a2a18151c0a8f05cd0387c0e22074003a101db80f7007ba07cf03e7c0fa28fa703eb21f600fb2081b040f01710171e07294657923d091ea8439206101f2992c485e924b4326301ebe8a170921925d6061c245c158c4971425b0291c2a028d6a06cd1030d0a580452025102cdc0a8484d206d721b650d6c06ba06cf01ba01bb4427109bd08a6059b83e5d27fe3e6a158c044c46bda1af90d6c06b806d7037580dd253f60f488a1b049b1030d2d220b371f354668459b816781f348549249d01e911436061e249cb25250dec8dee46f7a1ad81ade06b8036301ba01b2c06d803760134112ec844829fb0c2643093249c17f6060404cfa134112ee095f249f026e83c8428f85f5c142421901af5a495924c51bd68dee46b5035bc1b1c0d961b07099f83093249c133e968a06c7013904c7d23f8184c8612649021b291b2c86b606b7837981b5e0dd78c61099f426821308096c367f2487857e911cc052c06b5022980da406f40eb8812880a0a93c83573052404679240c0a848dae46d7a1ad81ade06d106c3813e5140c23fa140e0501047f213e54a56361a158c06f646f721ad81ade0d7b06cb01341096cd96a8f903ada0a10051422390eb6980901ff81ffe47e823fc3213c1c7c0e3f039081c881c9c0e4f039401cb01cb4072e072fa1cc00e62070120bc01ca990a64855643a08bf491aa85e94695040147ff922a091708deb46f7235a81ade0ddb06c38365825dc099f426821c99353684b80210025b80e4a84824723a1424147c0b37072ba24d8122e2fae421b0c264309322c91ad406d60375426e86ed8dee0629886ca46cb21ad81ade417406f3036bda9fc2dbd170c487946b50376c0de80dfb244f905d2447410050dec8dee435b035bc0d820d8706cb0267d09a084ba025c8209910ae0481447f2245c98b418c1158c0c2643092bfb87c8ab14c4300868d418348b37036523659193e0650035b035bc16d486e806d7909105abc2dbd0d920deb02682176461342dbd0c6086b446b5a35b90d728d6a035b035bc0d7406d6037501bc81bd60dea037f0377c244430f31c4d830990c249a351a9fa2e1818348c9f032802da90a84849a29550fff2239872087ff814200a28427a0e410b6f431821ff8900e85cc0613830bc0c300619063f838e80ea00752077d83e381f5e07f407fb818f01ff6c80d641601f8110ec05f6059d816681d8c8fda450f908f9144c051107ad2d5e47b7511cc1d8c8514021c82cdc1fb48549211f217a4903e8d6a0375043b1bf1d2049142e0a1b07b723d6990228469025c013e90da286b606c3024f847f50008a40c10050d6806d209838826a3cb83b1988e607e0443b017da109d098182f0473907db81c481dbe0f76074303efc0f920e8703ee01dc0526047c81d6f0ffe07ff81fe00ff2071603a503a581ddc0eef07bf81f401fb607ee072daa4c08f903afa1ffc0fff053f0404d85020dfb437f235a81ade06c906b7037788fb00e960777909f072dc1ff81ffe0caf07fd038d80e9c0e9e077b81df00f8807d503f903f981cbea93003b0a287e22b410050ffc0fff02c911df58f2ac7ba42090383c0ef88efe0391232be3cb41ff81ffe47af07fd838dc1d3c07d607f30397d52600b2e0ec3040145b7a32bc8f3e8a8e054781c440e8407ba07cf81f648f4442f70f9547a002cb0eb6828a4668980903ffc8f34073120bc39cfa3cb31e5c165c3b1a0a29030e8e731cfe0ffc0ffe07ff83fbd0ff20716071701d281d2c0eee077783dfc0fa007d107ed81fb81cb6a930075f31df92026bee6226c8fba82cb42dc87ff11d588ef042c21fc9878a87ff91dad195e476f438881d080f740f9f23b4072987ff906a01c8c87098eb107fe07fd81f5a064c100516dec758454302a38151e076e03dc03e781f4e07855fa483ad920b0c668428440c1a0d403c6e3a2410050ffc0ffe07ff810481c1e0e6b076d81dd81dde877c4391232bc8cd08508053b014f0122f07fa8e4a41a8073711620165c1d5282f042e7074381dc052600b2e1d6f0906462fa15608e148a2f028c014640a340a36039f03b5c1db40f6f03df01f040f8c4725549811c910b321d6283503c1a52600758450f822980f78c71513d890d1c1e3c9c4213dda184917f60604022930fa828883d6d773086814341219600cb2085b0342834fc50bcef6e08008b6e635822a1c0a88054502a3017041c3c0e7f03a083b780f720f9b03e701f481f5c080e05bd91ac509902f8c450f81664114c0f9642bb11b39144c051107a3a3d798db088da0294012900c4c0b5b216aa34d91a6e869c432d032d8196e066c0337034187b02097f0a0108df0313016410d32869a432c019640cc006651ae0902d93d88c038868e0f1f635f09eed0c248bfb030211b080acc85a66fc70d17432c01a38113415ca18be85e902fa088140ab49af10342a72451134065805ff86c111ab694aa83501e1208008906633f2102808b408b7045d0243c0e680e7b074783a5c1d3e467f549801cc90b320a1f045301d1150de842c23418556c868e0e6f448b812880942089f09b7815093fea9fe34fd5a12e0153e468442f4817d039228bfe05ff8cc9182ac5e98965c14440e788a9f03133055a0d407368200a2dbd8c5c84aa04ad812b80e0c0edb077581dd80ef4077e02e2817200b2a464203b22fd248ccc3a9e0c608ac603250c07849b0245e0dd519751bde86b8037604161166e0ee7450f017ba323418a4143c05ee232602fbc184c861251af2305c0c6092431fab01d99180c0c864b450dfb821722fe8378a35bc1bae1058459b83b9d0a92400209ff022983b9518bd0a28043904cda1b250d948d9646b501ad81ade06e806eb837b820b08b3704530245c09444f0685f0309a88e63a9e0800890662c82102010fe044002208110809120e06070d81c501c5e071c22c8a13205260291817c521664143e45be4513014441c2e870c6301288143414b7bc035a235b90d728d6a06b781ae81bd606fe06ef830990c248bfb0302068d59115176c6f78070a4453038998bc08dee46f7a35bc0d700d96037301bb020b08452070b2293c139c0401459f22a7c11be062602bf049680b208afa5b40a3499107c065904cf219e412ee26fe184c861245fd8181008a4c88a0bd2122244530377d1c4c86ba02bb01ae408a40e164200a2db9153e1243031304b998640089f02ad22d68104c854a0447817090e14860604bf0273838b90f4e18be88a613d88c038868e0e264385215d88b32459e4911217c41bb686ee422906bc41ad406b6070b270f10d920dea04e702fec17fe099b4308a25dc0c080c1a4270a3268d7d430990c248bfb030202a7e144410b0440a0612430205fb9153e285e48508572a0d40708a2bc106a01e2c0ec703c401e241e0e0e6e8b0b19890cfea286c3c0d15e58b04850873b508a60ca6a42c90d688d6a0375037ac236289177f31447381c304004200a2db90990452a44ab0255c0958095a073501db00ee80eea077d0a4c01d4c8599050f822980ee2c54d42f4848890be8220506efa1ae80d7204520443822681d9cc54e4513014440ed0876a45279154039c81d96139c0a3e285f1af137d537bc03b2a221c113445354513014440ed0876a451f02a7c0c4c08df04ffa1a050d048d06432c01964196e2e67469301a7008c869be4f6227bb430922fec0c0826f94675219600cf0045217420ece82ca9148c8a368e7e07bf064a489b21d66167e074903f806ca5601c8508028a109e43af5143d0e900fde07f38be1d52600a1f0453114406f78085b517305e984df048e148c0a4c08a0a85e91102914184694c4d90ec544d91d7f37bc2270a1420144c0511216081d881d7e07554757a3ab9147c08a603ae215d818be8a9f03130775524b4285e57d7034f90d4086a1432c01968196c0d5606af01a505f100afa0316216390c3894aa4f62300e045309eed0c248bfb030211361143f0ad20ec40ebf03aaa1d710aec0a9f21cbb13102ab6426e46b5037ec09440b6a45ab012840a84851e0ff1a13c623cc241916de8c5f4318210b034148430035a235ad1adc86b946b501ad81ade06ba036481b580de40d8f06f501bf81bbe353f4d1a82e180bb20756460d21339139c0c9a03280263d126c091702a130e150a3c04f122482297c4626a85e469f21a810cb0065a068b819981abc09164d430c768296111e508581a0a46b5a1ad81b4c0dea044d01148127c1d7103ab2283912ee09c6433c219e50cb006590342834fc50bc15720800a34a57cf8221c5f6a88365f310a1f84f50b6f43ff03ff81ffe446442e501c681fec8fee472f232bc0af84178216407de8200a1ff81ffc0fff18091115908220e96474f238fd195e057c20bc10b44743c3ff888a4c2d103fb419987ff03ffc88840eef03e88396d85b88a7e0809a37ed0dfc8d6a06b781b241adc0dde84f907fe07ff910b914fc10134657837ed0dfc877c03eb01fe81cbe8fbe46b5035bc844606c906b70377884124af60ffc0fff221501f5a17b43ffc863242e421739108d3646057a0e55040045b722dbd0c608fff20bc01dc01f76072a616f012a4114c07da61a30c0384f62434703c8b0e30872e857e21e52237c0f60844521e8a10b0440a1a0a585e09eed0c24c2d3035a235ad0d728bfb0302035a80d6c06ba036481b580de40dea06ef8d4fd346a0b8602e7017641e6e8c1a42e121339139c0650031202a9c12ee0542428f0226887b686580330033a8136c8419023e2b4800a62271a0cc8435c599eaa494469084600330ab4b9cc0417852840316e2ab643b24563048891bb68d6a048b9cdda1d78556c113443b242f4848890be805f10d788376d0ddc84520e48a35a80d6c0bfb0364837a80c22899b43020306912ee0c9a39ad27bb4309257f613742db9085822050d052c2f0576627bb435a22be81ad406d603790d4fd0b9c05c2431202a9c0b208699434d219600cb206600332a348a1ca2881485d69eee20b08b3e4372a37391ad406b806ed8365c982c13c4869207b059e810e150bd2357886c30b6f431829eed0c24c2d321b6268290d688d6b435ca35a80d6c06ba036a01b580de40dea06ef8d4fd346a0b86060d21940122e13fc0a85155b2137211481ad40d9f036901bd013be1d71049f014b0282ce5a86370c35659e08c71a195c24190cc80692034c8245915f50b562496432a46ab219600cc80692149282be808f48590458fa1184154ea6f611be062686771cf26f790a26028881e950f6088df031310cec0f22b7bc42f48c7a2198d0bcc147c0b6e43ff10cc5118c2ece1a64ab6011876b5b64234432a46ab219600cc829250463047a848328f8d18b68d5f5ac0214e0196e0b5b023d2333d471434f90d408658032d035581abc1a56240d040145b7a3ffc151c0a8f03dd03e7c1f4e05c40394a1f290af804a902fb0f99d10ec0abe42cd01b791b7c8f9a435b035bc1bcc0daf06eb837b8184cc2f84513014440f48b5791ebf2d216a7f05f67ccf0e5f425486c8e130411900c3c0a3e1af0ac731094a2d56577baee18d0521ad11ad40dcf704f0fff072d30b7c3ee41ff81ffe07c54727a3ddd364705e209521b23523107fe07ff03ffc1fde8e5b47dd22bddbd5c2d6c11b62c7a0dfca66b3e8107fe216701fea0ccc3ffc8582072e83330fff1fa48e469fa4a19883ff03ff81ffe0ff647f730b0472f43ffa13ec12a40af90ad209a0c226133f0fff0513014440e4ac2080e4d0ffe07ff81fd90af81cba16dc8c5f43ff03ff81ffe427a45bf017e00bf205fa05fb01c641d34077a07d381fe91fee07f643972276c195e428242cc822980fc885762146228980a2207aa47b52237c0c4c0a9f042d9098557660549057d0e5542c84c038153e0887044d015c90944068e45b5219600b4ce34a7e923c5a0ffc0ffe07fda32bc3fccfd243c54682835d64af60b320fff1bd621cc1114c0fce42bb09efd0bd2bc8616d48c0616af220546950b6f431821b240de404d058a6217641bbc8d6f037f0d4fd180c04dc241338d1755107fe07ff83fe81c6c0e3703a703a781dee077c03e201f540fe40fe603fd0397d819284c8149801d85844485922121a14206f5807fe07df21668841e3f5e0934150a143e37ac03ff03ef90b3508b20944422846b501ad084340b6a4200a1264113e04a10413220f809a09a910365215090d6c06e8819704a209c4a1ad11ad406ea21120b6a825c812e0d4dc1284fddc1ffa07241ff8842e41bb1f7d07fe0513014441eaec2081ed70dd746b78365895ec156010ec1bd72104848a11ad406b42105105883ff028980a220f575abc8f6b9eb2040185f51b5682cc8858d50bc8d3e4350219600cb4066003330216d4964100516dec1ca42550256c12bc0eda076f03bac0ef40efe040d010380b9007645fa483a9d0a24051620f281dc10bdc08a60b698772821717fc831822b18087408a60251048a816d686ea46eb2375d1ad406b606b7837d81bf60dff06bd836781b7c044c426f23018190c8aaf031402afd1836194683500f1b038403c681e2c0736078303b1c0f0807880cfe903858378bef7712d078642ccc19985b7a1ff81ffe419845cb81730184e0e3a03a803bec1f1c0faf03fa03fdc1ff6873160d303c6d7e9240b8803f0401606183b19165c419903f0221d80bec12cb46b501ad009443d6416d70a1f6f5907fe07ff905701c7c07210391039380e50072903970397d0e60070120afb05d00b6c8b6b4cb2816c009400e5660bc01ca90b2a417b517e812053f2485e933730fff03902287e0bbc1561b1443ffc0e54885b614d0fff03752375d0dd88d6a06b781ae00d680ddb06cb037bc24440c2658a6210b045fa310b039021ca9143e0599614d0fff07232fd260634128816d686ea46eb2375d1bb48d6a035b035bc0d7406b406ed835ec1b2c0dbe036c904c0826e413a423a103157e920a1f03b201c201e2c0736078303b1c0f083ea203c32166410b6c2da827088a681c1197281c30a8603b701ee01f3c0fa70453103487cbc100516dec0c3208922a18151c0a8f070f81d000edc07b807cf03e9c0fb00eb644530287c09420f9742a1304540abc1acc03e5213410b3205e93563042c043b0deec3e54100516de87fe207e212a812b604ae038301cd01db40ede077581de80ef8877e0753a9d6d133685f6050f810b06f761dc216de87fe045306828601c0ffa071b01d381dee07c403ea81fe80fcc876157dca6b30133684d045e3817a417368bea07df21664fc9410b010ec30561f7d401f0ea904aa076d03b781dd6077a03b921d917e920a1e0753afe810874042c1bcc877083c2afd24143c0eb65fd0210e881721f2a0c608ac627e907fe03c6303148149007e0ffc3f490f1904397f41043a244f0dd746b7836f8114c0f97605c81f290874157a0bdc5d9a0c6087fe07ff9029118fe0640038f01d481df60ffb4398affe1195e189d42c902cdc1fb48549050f017b8a434c0480ffc0fff204d229f8195e0e9e07f30397d45e065360ffc0fff203e90189145e0e7e03b601f1512340e4f60460662433fa850c1e8d040142c902cec166e0f77450f08b1c104e1957436b235a80d6810b20413210a4ade410051ffe0b3f03a483ba80f7c07ce03f803969365286ea46b501ad080c88592059d82cdc0fb887e942a4828780bdc124309ff0589c7e348f0d0a1065ca0ffc0fff2013038f81c7e0721072701ca00e58072e072fa1cc00e023ff85d93a15600bd2403d459b901010b2a0a1e02171012480828d2a08d00b5602db21ba91ad40dc6057d81124c68c8b1d185c165601542b183422225a1ffe0e5742a482c9880548a1e2001403386c3a35bc1baec3861ffe140f4af005a01104e39470392a289c148e531a1ffe0e47427402879200c1238115f008a7e0038ad70c10a1e70bb1989050f199a83ff03ffc1d4c076143af01d641d6c0ec603ad01d880eb00732075f83aec0e080e6603902381c195e3ff842be01560764e85e91ffea10b00b2a0a1e20003ffc85b72fd5462fc490c77b63efc0eb905954695385e0eab0fff0254012a4390418c10ffc0fff1ff681d851d8c0eb74390232bc0af43d8a712d07fe07ff8ff2c1c7c0e4e039601cb81cbe8731038081ca9195e057a059d8ec9d2fa03d0f42f48376d1ad40a1e036101ba80b6c8b6b42d60ff310a240a271163a1c990e4a849230f104a0090307fe0d918fe981ff40ffb077b81f100faa07f203fd03ef908740b3b0d28065350ffc050802890289c458e8f6b47aba609c309485b65872a2d581a7c86a051e4219600cb4061e06ab035780c4c0b27696b0caf1fce0fe850a10184c458f3f9f049f130b821d03dd80fc0e4de167607e0050f022bdfcbc2519166c245c458e50060a84850213df07fe07ff03ffc0fec0fef43fc838b81d2c0eee07bf81f000fa007d107ed81fb81cb68ebe44a78fdbd14fc1013437f235bc143c0d6e08590fdd81f748af7329b05ee02ca83ff834a08aeb02bc877547e3c3ff87ec68af702bc83ee91f8e85ee050f1766835a235a80dac052c0a8537ce42f4828787ebc842c70bb0ffe1fad03ee90874e1761ffc059509218ef6cb33c13a11d241a151a1e8658065b034f81ab606ac17c408f8d0c5c94a1061d1ddd87ff03ffc08e8050e1f9f22538094c396e1ffc0fff0381212a47174c04808008906431821ff81ffc0fff1f792203c081004090244012240e028e0603830386c1c3e0714038b238bc0e300e36438e038e813b60caf02be0eaed0bd23f1d442f0f6283894fc450a78053a1f8c0fbd8389440a91bb69bd746b5016680dd41fbb6fc73ef942c90fbfc0e14bf0048152376d1ad406d60229012841c2c8542517f01c3146f405101c2f3aa70e2512431f7d8fbd03894223ddb3c10057a2c73927dec07124deb902a82cc8490c77b608a61c4d0ffe07ff8fb4c0fec07f803a503bb81efe07d007ed8396d10b4fb6a08028dfb437f235a81ade0dbb06b7037783420102a0b44265142b042cb81ffc30bc18728e00d139e04520f3d040143ff03ffc7d368b3f074781d241dd4077603df01f381f3e07f003f883f991fd40feb072d232bc0af809db0d94a1ba91bac8dd74376235a80d6c0d6f035c01ad01bb60db606df037bc7d4a842c042f01f714a36888f08150fa89104c859a0228ad479f500fa886f761f723420102a73190592182b01f710b3438810fd3040145b7a1ff81ffe3e5c454302a38151e074003b701ee00f740f9e07d381f500fac87d803ec81ca5195e057c04ed821687cfc85921bdd81f290b3438811f353e7703e5216587bec38d11ded822987cbcf99d0bd23d9707cd22cb872b63dd9185e03d7d0f48b8034288013a0139e07905f190f36855da36ed1b7c8d6a06b7837ec1bae0dee02db2d174122ee54e123c07fe07ff8f8a909540734076d03b781dd6077a077b01df10efc0efe03912c324195e057c042d3e4385630373c0dd40b570b6d0c265ca206129cad82cb873f00ed6585e0c3b01dceb0e503b82f7647006876942740273c0a2007664767a291c14ae0542436b21b651ad406ba06ed310883ff03ffc7c0c845a073501cf80e820748074d03a6c1d3c875103a9038fd195e057c04ed8ec9d0bd20b2e042d0c13c72b63dd9185e03a1d1cf48e775c01af43d0a2004e804e78376d0e70bde20e7507fe07ff8f75c1c7c0721072701ca00e58072e072f0397d0e60073106578216872fcf7d60b2cdee61ffe3dd90392af7787bc08fff1cad82cb80e4cb0bc02880e00d09cc04e804e78f43d1c8e872446eda291c14ae7cde1ffe3b660e550fff0575815e84340bdc90e550b2e1d063ce783ff0f72115d61b2350ca086810af8085e07fd01d381dee07c403ea81fe80b2ce52e0ffc3d964809a32bc1bf686fe47fd01d381dee07c403ea81fc80ff40d6a06b7836ec1adc3dad42c90f6c90b3439f81faf07fe07df221780bdc300b256107fe1ed483ef910bceda208029a101eccaf684157e8560442b02a6841341ff80bd20b2e042d0c2f07006845204e78f3e83ff03f5d0b30e7e279023d9305973d8d831821ff80ef20ef7477d8f63076fc2169eb9c276c7ae885f01e87a376d0ddc9bd74453035a80d6c059a7afd0529046d8226c24f41ba81bd60dea02510114816d490ec463b819281834184613b6f5520ffc3d4c42f48f5b113b60ffa03a73d6883ff0f5405e423d5903e201f540fe407fa70353d5d0413210051bae8d6f06df020fc2b0410051bae8d6f06df11d19eaa23e381f5e07f407fbb81a9d93a1f796c92bd16342107fe03a601d390ea0ec9e080089065e69a276c7a7488b6045b82438121e0e86474b81d300ea008f65e87a6f5d0b3431030e8d09065e9623dbc1f3607d207d303ebc0f92bd0f4deba16680f98b1030a66bb11862faf481184e0c6e0637818e00ff80fbf5e87a6f5d0b3431050fd93d1807bb03edc1f763d1a02290f3784e78c2f1c01cf438271286b4435ca35a80d740deb06ef844582054ec9e16de8630430c018641f1c07f407fb82e3879f2b97a02002f3e9139e2319023e2106413348cde432c019911a4411403d04100572f408270413235ad0d6c0d8f06d30f3940f40bce707ad2e56c1edcbcdc452b8144008d81416118c396a08f909be118c88bf8131c08f747b7211b00a0c8a76141f397a047bae5a879ae84e84a3d07a04797a3db979543d6a0ffc0ffa03a701f100faa07f203fd0e5e8797607fe1e5f83dad72f807fe1e4301331132e84e804e782599e56c100145f8213212e909979e4e0f2a011ee847c446f81ff81ed687fe185e0e00d09cc04e804e7823180f2c8f3e47aba291c0a20af7e16dc86604663a84c846320658065b833681ab60d5a0260a2efd1f1c100116dc87fe04bd012f8084c30c0079f2ad9811ee8f6b427481709198cb96a065b03d5d0ce205100d3c01e59148eaf7e0ffc04e604eb0266909621e5a0ffc0558042f0f1c509d209db07fd01d381dee07c403ea81fc80ff40f3e42cb0dee51bdc100116dc87fe1e162255812ae04ac073383b5c0ee8077803bc83bdd1df40efb0203016f8764e85e904cba33790ce28672432c032d8196e065e0332019e00d500d5b066301ab00d10292502cb024190c6087fe07ff811f111eebbdb0d248237c0ee28916444f01da908c2076851f1ac3d9240c92000523814400c420c8706078f0bc0a8486d646b5037ec1bfe83b6149c0a5704e38ece82002ed95080a0b6e462faf069184e0614030a830b818dc0c6f031c03a7c0ff83b2742f48165987042db918bebbdd42fc017e40bf40bf605fb818e40c740e9707fb816e40b780c661d93a17a40b2c38d11ded8827d154c3be0433021985198c8cc7432c01964196c0cb7032f0199019b40678034601aa80ce20d5a054b024d8120c8fff044f024597680844404b3015a5169e0c3e0317231690a640a6f03130138809821332152c23484a37bb8b82002201dded415d9203cef250bd23011469f21a810cb0065a0330019980b2c09064d248ef2d120e04844691111a081b398384832317d76f2848a028c81468120e0485031a016585e7e0a96777904e8477f04005dc5a19600cc80cda034081a241a7c3b981dcf0827d1a1e8688465b032dc198c06ac033907ac07746047c420c8266960b88a6f375d053805370316d0998862409830a9f02a9015842084896718123b96846f818984ff43ff860b8b078466fa19c50cb20cb6069d81ab00b528c3a76f904004330033780d0a0d56055baee001334841912dba2c6c47b429b814de08f7458d8c5b862d218b91636c032120c8c5f5db3216800b4205a205a30121818ce063602cb0bf81134c040042010e28461381f8a0b32c29e08a2deda0b2cc13e0ffc0ffa03a701f100faa07f203fd0ecfd0b2c37b91da6aecd50cb0066003428100116dc8a96020c8259c156e847c42f00c98d492c100116dc87fe020102a5871a213fe055ba1f990bc0303043ff012f1d96411112b84ecad0b2c3b35432c0198019bc37b902002133114dc974a0cc80d3e180881ff871a223484b3308c640fcc88a71e7d0596185e0c04472f8265e08008b6e47ff8ebd87576895604ab81c141c1c0e67073501c8509523896076fa28787628859202cb3b019d812ec3c76003a9a524a1a49702337bc045302cdc0eca87714773213a00aec0a9f02f701524132c946e0ab53b001c9a0ea6842f022980ee2857602f70265d0ce48cb7054f81a202ae4100116dc8fff0543815100a8a0e1e0388039fc0e820f6f07cd81f480e5084a91c4b01f25143c05ee1d700eaf10b32eb4a0b243ad203ad22298166e0f9643e624ff90d0a8d0f432c032d81ab606ac298f0906442f02298156e8f964342a1a191a1e8576032c01964196c0664034701a30198c29251214011f1122c8927024a0ace8cfe875a848323ffc7546887e024401c051c0c0e2f038e012a4712c07125d550287875568596754d19fd1c0f0592050f3aa682bb263b9867870a9bde01c2909d0e14e18be8fff1d43a31b818de0638071d83a7c0ea2073042548e2581f7eba9042c90bc84143c08a60bb28fce9d442143810bc05961790822981f9c857671a939340ec50fff1cc1838f81c7e0e4e039601cb80e040a1e07ff8e8a01c8eb89b1c53825381ffe3a6542c90e9c50b340b3b1cfc8e5787ff81ca974d68fff059b8e9983904503d5fd4882706f5a35a8a6042179853c3ffc337205b645b5a1698748a0720459702dbd1ffe3a485cfc0395d7398345d5cc6a30990c2486fe4216018081ade30bc06ef0c39470068b9b44e78305839243ffc0e54885e61fb0fff023a0e8a47472ba1d05ab01ca9458e04a00240abfb008588c2e1ffe0e575d0681ca90802afec1d1608d290858230b449781201085045121ffe0a270c0c872587ffba2087ff813a0740489471d0921648743807205d09a3ffc739e97d0731b2925423c023b811de06645c118196061ca0cde34c50b271caf3a0607ff8e7e9741807204be839dd9492a19990cb406a0042d0c395cbd43ffc73f4b9fd02cd0e5787ff8e75c1caeb9f742c903ffc73f48b3b73f30fff73c50720442d388184a70e780164e0fff1c4081c8173c839e647ff81448144e07264392a8cbd09600a3e1ce3b0e587ff8c505cf143ffc2fa0072a57f6399e82160e76510b40fff03902c505122e8b1e1ffe042e0e5539bd42c9025381ffe39d11cc6b9cf87ff8e7380b2a1caa1ffe0b2e73610deb46f7a35a80d7006ec62110d3e4350219600cb40cde06750339c099484bc0268acd587ff8e6bd5fd830e54395216687368842c04a7398d84a703ffc731ab0bc0be8072087ff8e6604a3c232f039328de80e4a85101cce8e679129c29791cc6a613c0e4088f7446db7d687ffb98e87ff81668166e072a5827872087ff810b07322859a059b81ca910bc1c821ffe094e1cc6890243954d4090dd48dd74376235a81ade06b806ed836f81bdecbf209523012024739418223016a024b4c395165cc2f219bcb0540ce30b6e429c029b8524ab1c64332219990cb0065a066f035580d40099a42662316d174c8de616dc8c5f43302331d0cb00cb7069f0356c1ab42f880d2b08f8d0c5c8c764311123385970237c617830e51c01a84c8f3fc1a65623a1a6a0c608ac60613218490c94394445abae0486fdcc2f071a20a9f1808855c830f05279119c51220c6085b648560b6b9c4b0e4790b24393b428701659c6642419726c890e039922878cfece4d0143ce40e120cb7bc045306624143c19e10cfea6669120e048503de23c790f44842c08592692d0d688cde46b5019600dd40664234d0b6e462fae3c072000a1e1c662e40d6f7808a61c82217e417ec063a03f221e5533fa8576059b83f590bdc054909ff21a190cb2068c02228acf9c6438b683ac03afc1d76e22e120c890e048783a191d2e0732445301d110aec0a1e0cfea2cdc0e8c85ee02a482a7c986c1001120c8b6e42870e33110bc08a61c6da22d8116e0e9703a2223d90aec0660466321960196c0d3e06878c044d2a4317d719e8639031d01f910aec05ee054f8e3442ae4345c2b441a1560a8343e716cb7bc187b8f1e87bb03a181f6e0fbb711707585bde03c7909d008a603de2e2fc1eec843a6fa338ba0cf08662446b2842c33350b3702f703ded477e4ffe7116b8ac075da67f51676059207dba17b86f78385e1e4f38a242cb03edd581405940fd106ea4376235a80d700def6f7137bc7133057610bcac0451a7c86580342a8ba835a2c349c1f43c9d09d0388d5be8ab028342086b446b50373c0dd40deb1c138c2687dba17b922f4e19d1bd68def46b501ae00d6806ec1c3b2229870fe4162617830e5620b059204578def06fa2387703c8a13a010b4df6a10bcdeea70e037bc1be8841610b24385d70d3042c0859068401d6e88a6082c21649c1fc1d5509d0e0ca184c86125c2e267f5166e385d5c1990b282f708d9909d09006122ede9a706008a61c290def06fa20755475ba13a00b2a05ee4813042c1c220e11420b086ea46b501ad01bb60dfb0d08068d41d6e85954a9b12296f7105921c1c2e0f834200eb742f722c986b721ae51ade06ba037f0377dbd441d5509d038324d082166870541ad21d6e85ee480337e242160e091342086b45605035a81b9e06ea031822b18122edbbe165ce0721a7c86a0432c019680cc00666149284799c082dee5868cc2f1872c18c1158c05b645b5a192816ae907346b50dcf8f6c891685b7a18c16fb60791460301808617830e51c01a273c1e6e860c060b2fe285b72dfc44690866046632331d0cb00cb6065b8356c0ce20d5a17c40133147c69200031722efda39c2db90cc88ccf432c032dc19bc0d5606af8133147c6920657c402efc241818ba09442daa6f7808a61be882168165c37ba03c8a13a0617830e5128f06924120ca51e0258869c02d62266a0802b659440bb73f83ff03ff81ffe07f607f703fbd0ff00716071701d281d2c0eee07bf81f401fb60e5b42530ded5bda4223db38c165982b48e256178c0461bb60dfb6f512fbc0803088e6ce10ffe1bd481e2952600ebe450f8dead0b32085b60ad0ffe1b140fba826437a586132c58830948b1cca6c28781ffc3796075f28b1c329a842c0859210e861e60fba47e3a16540aec05ee2fdd0ffe1bc6024d8114c0fc7442d03ff86e880fba4413b6eb87ff010b0114c0fc7449b03ff86eae374407dd268410d688d6b46b721ae51ad406b606b781ae81bd60da6037f0377c184c86124d1a82fec62c4060403cf21e51139e089a0250824f8165c090647ff011140962265e048b219910cca8658032c8337819d406790265269082c6809771ba087a987ff03f1d6e880fba4d0821ad11ad68d6e435ca35a80d6c0d6f035d037ac1bd406fe06ef81849346a75c60b2c30bc1808a14b83da2144050742dbd6e06b72d0613218490bca091e16050245c0c608ac602ba01288155e8db746b50373c0dd4dbba08028b6f431822b181bd686f646f7237bd1ad406b606b781ae01b3e06d206db81b440dd00da706df01bb0111c083f020f020f80ac08b3b059d01668123c08a602510d8ad0942093e05b5217a0179c2d4645abad92d0a7806496c9b04015b7f830996dfc37ba6ddadbee1ade0dbe041f8abe8200a18c1158c088e041f82af90dbc8dbe435b035bc0dd00dd702510d5305b541668244a2afe0802863047ff0d9c1146e051c051d028ec0ed807b903e023e181f1e091a063f03c1d6d38b6cd42cd0d700104cb6ce055fa36f91ade0dee0309222680c08db0210ac10066d420612430201005113436c0041321ad11ad40dbb08e90c4550ae8477a08028b6e442b0114408a0042902150c4550f348d6a04e781b480de80c1a4eb882edc141e07ae4285012f0149e09c6433c219e50cb00659066f034fc0b848967187289968200a37ad6d0a8d6a035a172d8200a2dbd158c0c2646f5a1bd91bdc8d6a035b035bc0d680d7b06cf036d81b7c0826442b01131157e8abe426f21668176c153a16de8ac6037b2d9dc6f7437ad1ad47d0616de8630518721920175e0de7461fa35bc37d41ad81ade0db606df02af90bb0153a39d0d9aa158c366a437b21ad81af61ce86cb50c2643092227c08028ac6041321ad11adc86b946b5035bc0d740d7a037f0377c62c409170899040145b7a227c104c86b446b5ac3cc1ad406b606f58c4550db857ae0a2004f013ed0a2e44ef8a0f8200a2dbd1ffc0ac6074d82e1c0b8c0fee488b212a41bd686f646f7237bd114c0d6a035b035bc0d7006b406db836d81b7c06ec082c216686c56082642a70215855f41005102e083f6b3f040145b7a18c11ffe04c802fb0d835172c05fc074d817181cbc9116443b037ad1bdca7bb46b5035bc0a2206b406c70365835bc099e4215011484c7cd82c123cd7ee08028ffe07ff81d240eec07ee472d212a410ec1b29528da1ba91ad406b418b02114480a43ff81ffe359e03fb01fe00e2c074a074b03bb81dde0f7f03e803f6c1cb68876025303ff852600ebe450f8d6e50a220a2603da21ea5165cd762147c31cc5770a2368660ab4be432c027e819f6b98a0ffc0ffe022901e79149e08df0313023186992aece061d8c9a10cb0066006ab011e90a702925462da199517bc865904bf32b49492a14c835a21ae51ad406ba06dd837ac1bbecbf24f7688a613d88556c0c2489170200a18c12596936f02508227c1ad40542435a036dc1bb61305464b020990d988c86441f81ae80c1206e005578abe8200a2dbd1ffe358144ad812b8081c05c80391212a410ec099e4364a1b291b2c86cc46b501ad81ade06ba06db837ec1b6c0dd706f701b8068ba061248e824f7824735768357235790cb2065a034d0349c15f42c7e11be061e023234e984a703ffc627e35384216021dc62168876035a235ad1adc86b9471f01c841c9c0728039601cb80e6007010390235a80d6c0d6f035d01b580dd406f206f5837a80dfc0ddf061321849346a345d18b10395d1c8e8a1f02cc0c389aa5c19285abc2dbd0c60b105588c8d4fd170c0c1a464f8194016d48542424d220d831822b18180e9c50032501509128c2daa1ffe314718b00c4ec6a0434f1072701cb00e600720472ba165018be87fe07ff8d3bd69e20e3e039081ca00e5c0701072b2395d69683503461d030dc664808c717670d43808f4a9254332a333d299a8659065b82f790d340d5f6a0d0c5f43ff019816206865805ef21a641ab60aa7063b22d682c8c231da7cc166862108d6a06dd837ac184c86124d1928069a2ec3ffc69d234c9472ba18980e4c85110fa0345d98a121445a7543ffc0e40b34c58a1213f0144ccbea16dc8c5f57670d3250c480c461a6ba19600cc80d3e06ad8a4940b848c76423d22a5c169c1e5d0cc30b6e462fa1ff80cc00696023d2a495638c8ccf45ef232dc0ba00d5f091c05859a62011e90a702925509c862c83302331d0cb00cb706ad83569a5ac2419690e09165a46a333d0cb00cb706ab0357c5f1018b21ffe046c19ea0d2b566048a2618a132ff8200224191ffe30c11984acd31628407264392a7d0011b6345d072bad1d8684a34791a438d220691a86580330019a01aac062c429c0be2108f88d5f420a032dc5c960ccf122d09064332024590a980b4f0b0b0b1a68fb0906434b234bd0cb0065a0332019a8122ca92502222e4b82c222c1d152e0b4e66490c3a061b8cc91a36c23a811d6046253a10b6e462fa34f81ab605c2461b0c7685b72317d1ffe3459432c034f81ab60d6617c40d1741cae8c3a061b8170918ec86056859063042cd016d921702dae0800890647ff819800cd006a406ab0d120122ca925023e210505c960496472ba16980b3416da16dc8c5f43ff03ffc0cca86664667a19640cb40cb7034d0359c1a4e0d5f17c408f8d173e0bde45538177068580c76461b82be81cae858e42cd016b05b5c3ffc19340b5a0327229380a541dd20e49090645b72317d0ffc051e029a029a814bc340746470d02c122c86644332a333d0cb00659065b81a901aac0d6706af8481918ec862a05cfb38487ff814841c8e852c35150400448323ffc67e0062c46ab2355d1ab48658032c832dc0cc80d2e06638245908f884950417016140a580e5742a127cd98844241918be862406230cf990cb0066406ad82459148c31da080087fe07ff819800d2c06a406ab011f10c5c882e05ef2209c598805ce08108395d133e9412621104f119810cc2566988906462fa236c118c33a6431203118678233bf451f81480122c8c764667a32dc6afc30ec0c38cc92120c8b6e462faceb10cb00664033d034f81ab6091644ef017095f100c7644f3a17f80b500cfe4cff0c8f8200233ec13ce84f444ef21059695cce686736861e19c0833ec1aac09e74316227795f109ae019ef334d67070906462fa1ff814d40a5e051f81480122c86644332a333d0cb00659065b81a901aac0d6706af818b147c68c76461d87c605ef4cdc066f48658033d0356c13bc2f8804f3a504431642db919f60d56027a2279d0c588c5a42e882779194cccde080087fe07ff030ec0c383337199ea27780cb00660067d8345c1a7406a406a7013c90c000418041b0105846909a701365a96dd0cca866642d482f790cb2065a02b4a2a9c0d340d2702b611ba851f334987ff81c81660c3abe088a330c1991230ec0c383324199b82778667a8658067d812d027942db918be8692034c834f81ab6cca616dc8c5f467b233dd0cf88cfa432c81968196c0cb7034d035780d420695063b2170915f40b5a0553858e85b724abc62fc1ff865b686580673019e81ab609de17c4012d013ce867e467f219640cb406a506ab819d80c58862e4d3da189017fc2f7a0c3c3305432c32db87ff839590f628511628506641492812d177a43ffc09f832fe046f872094980cbe98a1430993464184a120cac0a195601cc81d7e0e07075d81d880eb00eae475d23abd0c3c0b2703130cacc0eaa8a3e196d211c0119c32db432c019901ab6091657c4015300c5895e154d78d57867db2c2844382419659685310299014a00c588d5646aba19600cb2066403348245908ccb92e119c32c1432c0356c5f10062c46aba19640cfc04b409e90b6e43ff033ec0d480d56027a231690c58896a17c422f790d5c85de5ad106820a011ce806132184964aa8d6a06ed837ed8b14c985110e10584e740164808a432a018f18ba98646e32381937329584832317d0a300519028d03ded0f448f5b56230119011beb1c263a80400594203d780f4287b243c7228f863688464030f0be14620631c6023d2236c105c57a611be326b03e603c991e9c8f3a4313028f8139c08c6193a8846808f48538108e292596c02b5d9094a292555daabd8109a8c8fe16dc8c5f42fcb23b82002c6d1082ac5be16dc8681069f01709189cc9020ccc92aa0b85063046132184917f60604192aa35a8648a859202db22dad0c94b11e08028b6f4364836ec23a40abe48ef220f810ac05e504cf22abd09c8098f46dd21ae83644376c1bf61a3518b10c88991dc25f82804a4950cc8865806752f2a98f18c8dc646cb2170e8d320a0fd1323358fe2c8c07adc3dec0fd80fd663870906462fac7f10a32051a07b781f040f8c2c46168c8237c0c4c0c5a488e09fe82002241910fe0440022081c291c2e870c470b228f8149eb3d208008906445b022dc08b80e6f439ca39d90e788a4f0313028f80c3cb1be120c8c5f42d0016840b442f5156ac211900c3c08df031302c1d163e91fe0d2d0b6e43ff0c7c111be31ee57908c70d0b7205bc03d522f7908c8bb3a1ed407b6638708df03130c7a00f5407ac18cd3105823201878638c0c5a57f8047a820022db912ae095a077323b390eca876843b52237c08c80a3e0527827ed58dab98a5e4207ec547b81eb10f6cb10302320237c23d41001426431c6023e211e9082cbbd20a702925509c862e98cd0c6d00f980f2647a721ec961780a3e046f8c6dc426408c611ed2bb04252811856c04c6ac0f42878e423201878147c2d2b1875827784f3c237c0c4c2e4a047ba1981198e8658065b819e80d020d5b06ad0be200c58ae3e430f0293c3cc4bbe808008906420a81050082c082e18be8c621299a15e018818a49408f488db046f824592bc21e861e4c8f4e43d923ce9139c0a3e04db2237c42340cea5493047a98b983c991e9c87b2479d22738147c2f60046f8a4956c04c5bc0f42878e451f2f85846f8b9285cc2847a4535029780cc08cc7432c032dc0cf4068106ad2e3e85b7a59303184100516de86ea46eb2375d0dd88d6a035b035bc0d700db706ed836d81b7c0def0613218493464859a08e811e185b7a267d09a0a52e02ec8b9b828403ffc62823142050f872096052dc2859d866e5897c843c61e6310b188f3139859d866e5898cc4910dec8dee435b035bc1b6c0d9606df312e828a02cec2e9a120608028b6f45630209c104c8556055f21539176c042a133d2fee46b50209c0802882642ab311582cd30e1832c019640cc0066552590fff02888acd111be1c9a16de8ac6036d036ec1bd60abe455fa30990bb0059a0a9d0401421c0219c413416680b6c960016d714cd11a421981198e8658065b8356c1ab4531e1ffe072a57f6304f83cca2268110eb3d2518a3c1a1dbe8ec754628765835a235b90d728d6a06b781ae81bd6a4b650bcc13e19f6867e432c019640cc806615a350b6e45eb02f682e1414856ab416c05b5cc2d918b48d5646ad21960196e066406638a3d00f588a26028803c6934ea1eda1ad437ae126c0917478904e8481307fe07ff03ffc1fde89db1cb707fe07ff81df113b61c8a0ffc0fff03812276c71bc87bd85f411b8426423de0f0485100f030d3e4350219600cb406600333234885b72317d614c8614030a831bc615c85e9541f0c5a46ab235690cb00cb703320331d1a4417b9827c241918be8fff18090c1590b400b46063381cb1114cbf7a6134a31960af040043ff0c21d1a7c9ac3432c033780d0a0d1706a703558413e85591845018003d1215a612ce30644537099a85b72c1610cb00cda034c82a5860f0209f42c721a210c480cb702e1219c812cec17208008b6e42a90170912ce305c466fa19c50cb20cb6034601ab060c88538062da18b9163605d2047b220bc2b4c100116dc847c447ba20bc1636056942e90c5a8f580265d1334b05009832fdf04538f3b980e304f892d0590832c032d80cc80cc6469108df3cff0b6e454b04ad90aa43040432c019901a7c0d5b02e12be2046908cc7465b83569818c241916dc866006ab069c03492091643332333d0cb40cb703500357c0b84af880dab920684832c09034e01a49048b219910ccaa31f032c0196419bc0cdb603b0660466328c640cb00cb6066d019c40982265e120ca85e469f21a8156cc8658032d0236c0cc006663d59088608030b6e45eb82f6c2e141ba94f5e375e0a7023de08008c5f47ff015d8357c21ed0d5a21a150d0c8d0f454b019600cb20cb603320356c0d180d3b06630a4945f10047c4d38018b9118e082f11eb056a8663a32dc6ad4376c1bf650d61ffe05ee1c8d0b6f4318230990c248c0603010305c0c140c86500d0b9b92a30f27866f1eb083f1215d8517289a6054b0bf3d0bd205ee142f21e211a7ca7bb432c02fec1a2e159a08008b6e43ff06af8356886864687a1964196c068c06a783318159c856644178180108f885d2029c062e8413221ed45601ad2094204a202a127bb45b5c2ad90d0a8686432c019640d1c068c51c10c5f542f218781a7c86a0432c019681aac06b006af0be200c588c46063b22d3955fc10010828041617cc01d510f028a27329b293007572a179144c0d3e435029eed0cb0065a05fd833a819ce69ee0f08a9300eb5070854980e078ace8c5f83c42a4c075dc1001120c8b6e462fabc7508820bf7179d8bd4d11d60827020a010585ee004d14673219d10cb00cb6033403339774c27385ec02f67061322fec136c8cee465b03359774c2419158c06f6435b035ec08988492490106644332a1999199e8658032c81968196e0cea033c81a801abe2f3e136d0400420aaf4f83c42bc447dbc10015e76047a4330219850cb006590673019e01a7c0d5b067581345139c2f3e020a2f2882010400862fa2ffc349ebc9e0a620a6e1492a19910cca86664667219600cb2065a065b033a80cf206a0033a013455e4e04004222810584db42db9173c05c242ee017781134271a16dc8c5f45bf831b9507c241918beaf0242d0016881f360fde03c42216c1f6eae3a17880b98c7a7c2db908c8061e1763a2c1d0cb00698434c834f8196e2bae0340017090ba213d25dca847604758bbe45df8885b5ddb085b170c2ea382028400842d8bbb408008416030f013d119f68cfe432c019680cc8066a5dd304004204838bc5c741c4a11b60906448b21115725cba9508c8085b175302db90ffc2ece030f0bb1d0cb00664033d0a49408f48661432c819f85cc484f444ef217445d7685de17bd06a4435321960196c066406630a49423d42db90ffc0660067d81a901aac047a427a214e00ba2062c45dd0bde85b721ff80cc0866146632331d0cb00659065b032dc0d02067e0353035680c3c04f442e882f79177405004299062c8403040097490216c0f4a878645130556c4f76a7b105fd81849110e089a169aa18100a48054245270139459e83cde0800855802028ba145d140f1603840b985741cb709144c21ef43d50385d730c105420042738270c100116dc8c5f420a010585cce86580332034f81ab60d661492811e95c0c8661432c833ac58a489ae45cf02ffc14de053002e1231d9177405dc02d7064e8330033a808f48a6e135d0a265b85061e13cf040044832317d5c94047a433021985198e8658032c832dc0cc8067a03408356c0cd20d5a020a0b92c122c85280aceae3e85a78496829c014c4524a86644332a19990cb00659032d035580d040cf70313018b113fc861e09dd047604758aaa05c5a2e331717a237d70bc1e211e4ead23446fad58846f8236d7034b8a80f1007085c312e25446d8237c5ab02e175c0d27bb569ca9ec417f60a4e03092221c1134060402728b3d01e760e16046dadbc82002241910fe0440038421c310a222d3953d88b4954f768a4e052b8184917f60e1643022cf482002241916dc8c5f43ff0b6f05b828bfb16e8219600cc80678033d01a241ab6091644ef020b80888041605a7812590cd2866a466b219640cb40cb6034801a9419fc0d2f068d013c85b8a058542b4aac2d0ad48781477fa1e09173e0ada056d81440148e0bde55ef81778186e0780463b214a84e3c100119f6041616e283bfd0f049ce816e3814b16a9c14405b861e065b84a1ef430f04f48250ad398613273a00f1c8eff4288a7bb82002100516dc8b6f43ff02698088a2d8e45fd82e78184c8deb437b237b91ad406b606b781ad01bb60d7b06cb036f85b288658067501a9017bc8827020b02edc104c89ae45cda10a810ac045004e702af90f008bb6133d0906456301990122c88270249044c8200224195b048658033202459082c0b4f026d2125919dc8cb619ad040046752c5085b7211e90cc08661432c019645ace867e02e882e7c27a42db90ffc2d6645cf0b59d0cb006600352011e917bc85311492a17780cca96190a012d5d16dd2d62023d229b85a5aa49616dc8660561021960173e0692034c834f80b848afa575d078842888f6682230129408c4b4ca111e09bb02a121b591b5c8daf46b501ad81ade14c006db036f823a0477a0c6086f646f7a1ad80d7006e8036c01bb00a8484a205b524624192e46ce10ec155b02a12126026de04a20250a90485a7811f1092c8661432c866983322471026cc19e919ee8658032d019800cccb46a0e10870a53dda556c1376530e0cf08679432c019640cc006651492847c84832317d0c608518028c81468146c0e1a076b812140c680f7b450f8b25511bc08df07adab2e459e20f06443b014443e8027b113dda556c0c248bfb030201148110e089a03ccab3d01e3c8c0604dda34b84e70452d23a613660ffc2cc205ed02f5820788d3e469fa19600cb2065c0330033a81a2e069606a703558197c067904638153008f8853805370b3110c3c07a2566a81801669c12c4088a26ba598a0f1e45238af7c0f32888707ff820dd099209bf42702227915bc056e159f044509b3062c458d0584828801e890c3c046404f3a2f6817ac0cfb4a38103c84758b2d90a22b1a210b40f0653d889eed0c248bfb022901810110e089a03ccab2a50c3cb22216dcac9c42ef0271d0cf08679432c0196419f609e703d12b14851c23c7a591089e7467da196019b40678026009c79627ab1b058ee085a078329ec44f76861245fd81810110e089a164081e8951c20f1e5629219640cf2114b579b046404f3a33ed0cfc8658032c819e00cc2047a45372bce842d03c19144c051103d123d6d08c8062604f3a27f9223633ee16dc8b9f1633ab11810b43c1a0c3c07a2442d02db90ffc0f0653d889eed0c248bfb03020221c51c2089a078f2b1490cb20679035282f790bbcb0de08008ceb020b04da85b72aff5177405dc02ef0b0c1588aac4658170c9f23670a2620f30bd6030f03c190f44a7bb45fd8221c51c2089a078f2b0d90cc08658033c0271d5e6c23dd11ec8a6e02c08136523aaaeba582a0bd6078329eed17f60887160c01e8951c20f1e5610023dd0a700a6e0316248d426cc1985198e8659065b833ac1ab404d94537862c8232023d93418279e17ac0f064513014440f448f5b4232027f911ec9a760d030bd61e0d063042cd0add90b5429934d0821ad11adc8d6a06b781ba80dfc107116d70b6e55f4023dd0cc08661432c019641a7c0ceb081e22e780ba20b9f15e601e8917b40f0645130221c51c204da1e3d0b6e429c029b857bc05c2469f219600cc008c711ed0a5756450b6e45cf01744173e2bc9432c019e0579807a245ed03c19144c27b1030921810113404e202290799823202799341823da19d40cfb06ab026bc13cc0f1e43d1218c10c588bda031303c1943de0f5b443b06a554f769f40052d030186434ad9856a6aec60d24ab641a4f2b5f04832aeb55abcae445b742db90a7005341492a19910cca866646672333d0cb00659032d032d8196e0660068b8347c1a740d56035801a681a4e0d1606af823d915f42b8f02e122ee81776164216dc863047ff01740173c0b9f15b8216980b528c8715bb2166817b4062c431303c3d0f648876028889ec43e801eb2030923219193e2daa0b6c86ea46b501ad01bb61a1053230400462faac2d191e0c7645ad02c79105e056a456b8569869f21a810cb0065a033001998524a23de0800890645b72255812ae0b7702df0a9ec11ee8660432c019912b94100116dc87fe15992acd112ac095704ad02ddc0b7c2a7b047ba19810cc28cc6432c01964196c0681033f019c40d4c0bde4265214c014ce09fb03b5214400ed0846409e50b6e5597aa5485b72aa9d55502aef42dc01740173c0b9f1590823dd11eca925457f819910cb0069655f910190a8509064330219850cc48658032c819680cc80cd7034201a240d320d5b06b301a301a5c069114928245955f22b0755842afc83ff03ff81ffeabee5472317e08008c5f42c8aabf1169c0c76452b01279084a0555456f9b1c846385858577015842b34317d0ffc0ffe07ff82d6c0b5c0aee02b0831d9169c159a120c8b6e462fa1ff81ffc0fff156622bf80b020580047b219810cc28662432c019640cb40664034481a641a7c0d5b034601a44122c85c245dd02eec0b228b5b02d702bb80ac20c764322856685b72aaf811ee85381492a19910ccc8658032d035580d4005c245dd062c85ff8c8f848322db918be86604330a19600cb20664034c834f81ab60d2e048b2170917740bbb02c8a16b818ec8b4e0463815302c2c101020041001120c8b6e462fa1ff854a8895604ab82568080c0b7702df0a9ec11ee866046632331d0cb00cb6065b819900d020684034c8356c0ce206a606ad0245917bc84ca4537814c013f6076a553ea18a8186e0590458fa31d916bc155654e68c460c5907fe05370a4950cc88658066f01a9009942f7a18be87fe033021985198c8658032c832d81ab60d2e0358819c40d4c0c7645ef22d3809948b0742740299c139e046403b2a323d1d9c8768452382fec14ae0c264f6d854285b72a8dd17742a4a4330219601a7c05c242e802e7d49242db918be88f75492a19910ccc8ccf432c01968196e069603500357c0b8485d005cf82c19169c0c4618ed0b6e5512823dd0a7029254332219950ccc8658032c819681aac069a035001641177605c245cf862c848322db918be86604330a19600cb20664034c834f81ab60d2e048b21641163e8bbb02d70170918ec85d005cf82d385834241916dc8c5f43ff03ff81ffe05c00613818500c2a06160617031bc0c70071c071d81d440efc0f8f03ec03fa80ff805ba05bd018d41ff487f84398232bc095209db02be0a4d41f7ea93c450f8a3dc52dc299542cd01fb1539629ce14cf2a74011ee86604663a1960196e0664033c01a100d3206a806ad024590b20a66245ad824ec14de29830aab0906446da99c823102d3c536211f20ffc29c144758a699169e0b074697219640d4a085a17bd040054da0a6b9535204004483219900d080699048b2164116b608460aab046205a7811e9160e8661432c8d2e82002a679534c0b1f434ca19600cc0041508f50906446d823ac122c8664432c01a580a981612120ca999048b219910cb094c6349288db0330247f858fca5e434201bd7082c2100516de86ea46eba1bb1114c0d6a06b781ae01b6e0dbe06f785a2123c0184a080087fe046f016410aa80425042703f39181e09c648ad06b446b7235a81ade06d60375037ac0dfc0b6b461324e3830941ff852b4866046632331d0cb00cb6065b81a040d4c0d5a05ef2998910b40532147981eb10a2007b6446f89fe83ff0a5081e348bde4513014440d4886a5435321eb10f6c8658032c832d80cc80681033f01ab05258a6624299029a813fc88eb13cf085a047baa3cc0f588510046f87b683b122cec526019890cf0a3c690a181eb20ab0292f03b12a4c00bdc3c6a087251ce08e80a1f522706fe441d09065492811f111ee8461046d09168a3788eec4834231c0b088d2e432c8198434e009064463811f10b0884a40d548696828a89ec443e61a0a0d189eab8200a17b81e34a8f403d6228984f6227bb43092209c10b6290304132114451c2a3123fea150a1adc86b946b781ae80dfc0ddf0a1a8a34d0c609a9546030194064342419094804a551cb085b04630a3a50cc28cc7432c832dc0cfc0d5a04f3a29a83164241908f89a700252014e0122ca1394cc50461122d04a1352b27b113dda184917f60604044d015a915ce85a602d602da90dd493141baf07fe07ff03ffc50de28c443fd21fd90e5c879542be0276c088a285d078b217b92a341ff81ffe28b947fd21cc11f9c8f2e44ed815d851589efe152c98ee0ffc0fff1454a2bac0aec0792472b21f9913b628ac02228a1744a8c96560bdc25954222a84f820022419512c85ee142f2494c4b2a8d3e43502a1750cb0065a143c819800ccc04440222820bc1e3c953e0ffc0ffe07ff8a2251efe87c4472723c790af809db02228a1744a8c3c1a08008906543c2132024a6285d543c86ad10d0a8d0f432c032d80cc80cc60d38020bd2a7c1114793c241918bea59551c4a1684168c0486031b085e43f141001120c8b6e445b022dc1d2e0e9f03a2223d90aec0660466321960196c0d3e06878695123e62dba509e0f2e078f01e541e4e079242bb02a5835628b6e42f6017a80b84a6f71a7d0b6e462fa9c810bf20bfb05ff82ff84fc487fe07ff03ffc50668e3b03a881df80fb00ffa43fc21cc11f9c8caf02be015d84f7e85e913dda289809681eb20ffc0ffe07ff89fe0503e870e039f03b680f700f7f43e223939195e0827025a01e89144c091702508227cfd5c3ffc152c04b413fe8a058356885ea140501cb12ae4241918be86864687a1964196c068c0663069c04b4685a005a30ace83ff03ff80bd205ea12ae21c540e900eeb07cf03f6d0fe4a1940657a7bb8513087bd1e9e1ded42f5255c83ff03ff81ffe0aeb02bb0389c1f9e0fc747bd03f180e8a07e503de01f881cac877207cb81f99195e27cb4513012d03d341ff81ffc0fff13ab89ecd15d6057605638389c1f9e0fc747bd03f180e8a07e507e701f881cac877207cb81f99195e27c913dda17a51b641444144c07b143d3295c0422c88c6046d020dd4f5240c216dc8c5f430a018552e7c30991bd68dee46b5035bc0d680d960d0512bd854b095c13d4437ad1bdc8d6a06b781ad01bb60d960d0513058a37865c848322db918bea79813b8a1680168c0ace468ba1a310cb00659069f01a180b8485ea35690b6e462fa1ff81ffc0fff0613818500c2a0c2e071d81d440efc07d803fe03fe90ff0873052e7a32bc0af805e90613237ad1bdc8d6a06b781ad01bb60d960d0504c15144c07ac451f0231813cc8837467fa32d865dc2db918bea767432c034f81ab605c2463b217a80c446ad6120c8b6e433001a14356885ea02e12974435041ff81ffe070242be0e378200a2dbd12b604ae099d090645b72317d0ffc0ffe07ff81460146c070e039f03b680f700f7f43e101f110f8c0f8e072721ef10af80caf02bb02a584e5885e902f5030990b848deb46f7234f91ad40d6f032c01ad01bb60d96032e06828106e93054463028983d142ae9357c0686432c832e819d606aa041ba26b9118e08c605379cc5848322db918bea6511387a1460146c07c103e301ef109b48576067526c390cb005ec02f5220085b72317d4cbc26f545fb02fdc0c7207e442bb09be519d48ceb4677233bd0cb00659065b032dc0cc80661034f0346d294c136914ce13620cb006854c77090645b72317d152c26911374a1680168c0fe7129da15a50bd897d218bea6c81365218c81f9c8576136b09b450cc086614663a19600cb20cb70673033ac1ab41a7b453526628252014e014dc2662491a25458483211f1118e26cb432c019911de43ff8d7c42db923e49ad6120c8ffe069f21a810cb0065a032e033a81a2e0d3a03330339c0d140837448b269ed118e269c02911af69351a19600cc00cea034283558156e8aba42bb09aa90a686a0e11ee9a4908182333d196e0d5f058da3e384832199019cc06890d8b824594ae28ffe02bb069250ac20661432c833ac0d180d3b0d3da99d82b4c241916dc8ffe05bd017a84a762669432c0199019cc068906ad824594cea857602b0869250cc28659065d033ac0d180d3b041ba69ed0ad288c7029105a9862fa6ad1357c068651f1a19640c440ceb063b21488d3dc35bc1adc682a16dc868506ab02add177c1b1b45378c5b85b72317d0c2806150c590b6e462fa14844ca809b6426d2273817ee04d1531d0ce68675a19640cc269c2120c8b6e462fa98a1120e0484131c8990d17ec07e442bb02a5834e0a601159f255c47e7215d8152c1a704663232d81a1e0a9f156d06584c530b6e42de02de80bd42629432c0356c152c1a7046632331d196c0cb706878356847dc2ade0cc069c24b9c040044832317d4c348518051b0106412d6103c469f219600cc00cea4b490b6e462fa3ff84c008bf6031c831980fc885761305219601a2e0d3a0567a15a10a9216a608008906433202459152c0419025202b3d08f8a2bc0d19090645b72317d4be485a005a303f9c0fc4a53b42bb017b00ad085c24a380d1782002241916dc8c5f47ff095710c280615030b018c81f9c857612eba19600cc80916454b010640948047c4330a19640d180d2e069d815a90b0816a60800866006ab018b10a70041908f9065a033323bc8d5f0c5a820022db90b780b7a12da01ef00fc425a302f502a5808320ab745df096dd0cb0066406ad840c147c684a406ad211f1196e331e0cc00d560a91047c82002241918be857612d0a1460146c05ea0d5a21a191a1e8419032c832d819d60cc60f4304d982002967048341001120c85ea129d86ad10d0a8d0f420c81960196c06640663254f862fa3c390f100eff478301cd81e2c0f1a02bb01114152c257c42f501540357c1ab450f4048b90d0a865806ad88f8d0c440c7643222365848322db94ab8257012b8a2ff80b8486a0432d01998126c245a4a7295ba08c0211134e10b6e47ff095840b8485ec0d5f06ad1358e8686461b019640d180d3b35ed0ffe069f26a090cb0052235f10400448322db90832096b02e1234f90d408658032d019800ccc1a70023e2129048b41d710eac875443aaa17b8139c0a1e471504e849eb0906462fa199419d6068c026c22a58146c056a42d0091683f1215d8d8ac2db94a5e85ec02e1234f935048658029a01980118e11f235866bd616de8bc702f30612835b06d185ad0c768200224191ffc09164252011f1083408c70567a2b3917fe16a6198c8cb603389a628200a2dbd0c608fff056301d240fe2091b063d839690fb89b294375237591bae86ec46b501ad81ade06b8035a036dc1bb60d7b06f3036f81bde1a10081508cc9184c844c4603a205c107e0b86055f215d0557c1001120c8b6e522922b5849b0840a040b022d8116e090e048783a5c1d3e08f6433023319198e8658065b032dc1a7c067106878356809989a7802e122efd20341001120c8b6e523fa2a1c0a88054502e083dbc1f3607d207d70203816ec0b7b055ba1a150d0c8d0e4687a1a210cb00659032d032d8196e0664066d019e00d500d5b067581a300d540d07066301ab00ce404cc44cd2692c495089a7026a015a5349209164252a429848321ff849342485422301354122c84a41247823dd181e0937046d012712434241918be8bff026b031d9491e09164252811f108c40c3e31170906462fa129014ac08f7429ca2368126e0c9b027104c18483213650a680521047ba236c48b41001120c8b6e522d091a512ac04ac076b81dd013348cde466fa19c50cb00659065b0199019d60cc611de211180a4226ba16dc8c5f522e811140962099a466fa196419d604d842fca40187ef240185b72317d17ee900616dc8c5f430a0185522ac229c79fc12c4133492370ce3245051970fce920f8910c488e8672465b81a20489085762d0107714845040045b72133112ae908e0800890645b722a1c0a88054507b783e6c1f2c8ab742bb01a150d0c8d0f432c01964196c0664034701a30198c2428048b21118094a0ace424a047c84832129011ee8937049d057191ac81ef00fc807e2470d0400448322db908140816045b022dc1d2e0744447b215d80cc08cc6432c032d81a7c067106878133134f0055c42f005c2820022019200c2a7c2ae48f8d18b68d5b4653019611eac8e28477e23a3054b010b8088a04b1055ba266919bc8cdf432c019640d120cba0346034ec1a8c23ed106f0bbe47c7090645b72317d47c885a005a3015a517fc05520b85056147c30c5f4ace8c5b848322db918be8ffe02a908ee40b848bfe05d3a15a5092806460b530b6e466f01aa41aac1a4b0d3c013310b8485e005df82add18b48549187d07fe07ff8395d33fa3f5e4588878a0ffc0fff07f3267f472d41a21196e067247411a49122d04a40252891685b7210b8088a04b1055ba26690aa40cde466fa17090cb0065905ff01a241974068c06a302e9d0ac2083742c1056991cfa34f90cb00cde02171a6285b722a58085c0445025882add13348552066f2337d0ce285c2432c01964196c0bfe06ad833ac0d5809b6429112068217235991bc08e1845901e4a0ffc0ffe07ff813a046b20fc7472b21f99095209db0657a369918ca36d91b18c5f85df85c287ff08dcd09d0235910d00fc783ff03ff81ffe07944723a15f03cb48c7d1a4424d8122e2313400f0401444308d902eca1e4a0c8c18ba09d08d8634408631465b235e11aea5d947cbc5d943b943ffc466c2358072b215d919bc1ff81ffc23350bb283f3c1f8e87e643ce28cbc4632231f11a308d203ae46b202a1424d8122e878a120c9a493d5919b5459b81f8524860549055ba15480962099a466f219c50cb00cb6069f01ab0d72c8c48bf34114919a45d943a2c3ffc2eca395a222c0b6f456311b8917e1a6382bb1cf585b72692d34408cde4338a62790ca40658065b030ec1a7c06ac02e12188862dc19910ccc8658032d033780d407ac20cc08cc6432c032d81a7c06713d6122c445cf06884258832dc0ce4266a16de8630456311f1917888c0109440fff050b828780e4c8e46429608bf52b2652aa45ce85b0414122fc34b722cf08030c5f466f219c50cb00cb6069f0356c0d581a61063b2311cb3b41285166c1ff81ffe1013465781bf91cbe876146b7835b8859418c10ffc0ac61164a8b49128c22d3485921ad11ad40dcf0375037ac16d68b6a459b82d5d18f411b10d5c07e687ffa2d087ff88b344590395a0864086e104d10b2435a235a8094452aa0eb885762fdd0512051381450c0c43ffc08e821ff115788ab10a1022b2115d8e56832c8661822901e71456e21901e1d1fa204e781ec50a201fc70f4d08a610a1a12c86b50d7683ff03ffc195e8806440684a207ff88a1514ee0a7a0929a276c09d409da0287039590e489fa20393210050c608ac60427824f8087c8d7646bba1af11ad406b606b7853013f7086d103740375c1074083b04fba2dad16d4864902c30b5787ff8128445029c491cbd0401431823ffc109e093e111fa229808ac0724513003919087c850e0fd1035d91aee86bc4393235a80d6c0d6f06fd87ee11bcc0daf06eb837b80a848b6a464b8291c190c8c174119210f05b5289711ad4890608028b6f431822b181b6e06e103710376c1bf614c042b1048881076143546f7237bd1ade06b806cb01b60099c8542464b83219182e0aea42f40aae86bb0209c21e42db916de863047ff839592f4a8d6a06bb01b500dac06ea06f58150916d485a6064b8287c441e9a0a5102835b90d7286124613235bc0d740bfb037f0377c190c93fc43048291c1736879242e702a58088a12b642a9017091a7c86a0432c019681a2e068a02b085698413887b86ef9435831822b180dac0dcf06f58150916ae8c96184d1a0a480d922283ff03ffc2560397e1a7c170a120c85760d5a21a151a1e8658065b01990198c091642528287c96641ad11ad40deb088b1a078288828983d0c317d43d01e0846530191431742db918be8bfe05ff86ad13bc259fa0c6087fe07ff82b1843908fdf07fb231e81cbc8caf02be0276c222c9c49437b237bd094406b6035c01ba00dd80b6b45b522d5d166e1bab0ec10fff1086a142014f60a7e10c7a2bac432821a050db2852c4330851110dc215f042c61c9a0ffc21631ed707fe07ff886bc4330851403b0a15f039041ff8434e857c03b0a1448144e0f6b50d08f5787ff81c810a240a27039321c95085c5fb60ffc0fff10cd8397d15de395a0ffc057c02bc07e683ff03ffc1c8c857c0f1907fe07ff81fc90af81cb23562853a120c8c5f50a5085890b4205a205a3018d80fc4857610be214500a220ebb47b322a7c11be0b1e4d61069983c4285e442663aee0ffc0fff042f06ad10d0a8d0f434421960196c0cb7032f01a381a7c06a80663019c83d601e850227015c515cc85500c1105763bdb124310ac8857042ba851442b521330ea904c8109985d943ae43ffc35620e5650a703c3910bc213f03d8a14400f4ca0133f950511109287b18230847a82bb1ee987ff822980e58212c4264084d510bc0fff0921884e00e4ca13203130237c11ee8538108e1a758a0f866487ff81440402a1c961ffe0720451399e28663a6aa1196e065206238356862dc3ffc0e580e46428a014440e40872644832189811be085b108d07acc11ee8916429c01991283e316e198e9aa8465b8356890042a58088a08c6025a023d9106e96820cc306ea502e86ec83ff03ffc3f24200703960397d1cac8caf02d802bbc41ee8a1e09298391941fa15210e410fff050b028680e4c87254296206187ff8828d09cc0a7a0929a13a813ae07244723a8271075c3219182e71f20d8406d006e781ba816d68b6a449f010b81ffe0ac6106a81c81166e08fe45aba395d117e0c8702a4850a8088a04b1106f0fff0fd10829c1cae858605870490c41909200425881ab113348cb60ce30906462fa3ffc3440072544fba257c13348cde466fa19c10ce28658032c81968196c06640344834f81ab6068c069d835181a0e06ac104fa24590ac20c764222815480a420bff37a10549046381114096258461ffe209a03902128504ec10b8152c2ade29548d6a041394c0823a012841ffe0ac61022281841c8c885e1044235a81af406d602a12291c44bc2dbd0c24861142ea1c508200a18c11ffe0ac606db81b840dc40ddb06fd837fc0ac40456039227e840e4c94c0440b881d50a4a81960c60854246d7a1b610db28d6f035c01ae80dcc06fc06f78376828080b6b45b527e8c190c8c170fde82ab8575481600a8486d6436c235a80d700ddb06fd837bca8e41494148e204d46b501bc81bd6201d460b818490c2285f438a10ddb06fd84888286a8dee46b7853011b2c04b809a1063047ff81c9540300e465014235a81bb60dfb0911050d50dec8dee46f7a1ad81ade06b8036a836580db006ec04cfa13410a848b6a464b814993dde77ba0c6086d4036b01ba81bd6054245b52325c0a4ca01d460ba019831823219283c96620dfd09bb0c230fff042f0490c402604560e4909cf0d5a2231812cc16b744cd225ec19be9a40432c81594197469623f341f934657815f013b6194d0251022980eb887e20fe983c3926de155b02508227c0a849fe40ff807f711ad406ea0fdd8b6a8563014943f608d6a06ed84c150d948d96435b035bc0dd00dd726a51fbe0fee235a80da806ea0965a2da939e46b7e1bb61305491101b291b2c86b606b781b541bdc4ff210bc1fcd452d814b00f389fa10f631fbf03d327f2408a41e72137c09cf092186ad1118c161844b305add0aca097b3481089f04139fab862781824e3e418c10dac195921d90b6f46c70367c0da409df028221415179e263a0dac06ea02a122da90a4a43b208028ac6041321ad11ad40d7a036b079d8226416a859f4217834b68cde4338a1960196c066406631a75850f0287c24a61f9342be07908114c1d720ffc4ac20ffc0fff056b015d83dd607f2072fa7dc10a80101346fda1bf91ad40d6f036101b241adc0dde0fbd27ded3e6a0a1f0f7a076183ff1f7883ff07dd43eec6b5609706a4a35707bd20ffc0a1e050b81e3125dc3dae120c8c5f431821ff83e2c9f390f9c2287824a6078c450b8286c143e0f6b47aba1d850a581f40059b86a541fae87964fa2815240a8493fe429281a150d0c8c86432c019641934066406ad81a3018ec891645ff9a8682682267d097204b8204306d64d48a35a8097006b435250dfb437f235a81ade06c906b70377897747cd40ffc6b5a0a848d6a0dad0b6e462fa1ff80a6c0a5f050f0494c0f189f1442e70287c0ec28b3707eba152427fc86854687a1960196c0d3e06ad835980d5805c243120315d186e0c76430282d68327412883e207c4e35e273120ffc1ae7422c194d83ff0139824a684e90f7483cf90ec29f05428503dad11cc7be60ffc1efc46b501b08090288e607b5a12f03c3e599a080286b40f75012051b0e845906b79ead8f6f863083ff0120511cc0f6b450b9dd5825c025b8293437690d741b66195e7a7e08e44512120c885e028706ad10d0a8d0f432c032d80cc80cc63d590daf06eb81509192e16d20db086b81bdf046208f91aae0803040145b7a18c10b6209460839a1509192c061042f302e6d183484ba04c308268200a18c1158c04814241224fc08e4082642350108009a086ca46cb21ad81ade06e806d78375c0a8493f40b691e2f04730481850b1a70837524bcc6ebc2db9348e09cf3cf10dd716d71a70122d0beb09b784b2d1ad40ddb0982a36591b2e8d6f035c037b81bf45012120c8c5f47ff879e90b4005a105a3012100e58857c04ed865341d769ab44342a1a190cb00659033201a381a7c068c3cfd041804178266914dc11f20800855102b8a1090108e04cc453708f7844d0221c0ae29057159d1e240f3a9dd584cd2259c2e14291c2a1414d814be0fff050f0285c143e12530f262796c0e4c8e464390278bc11cc0481447f22cdc3c5088bf072ba1a190a920b4e061b819641a5c16160802857c0f2103abd0ea8852c0aad81509113e1e5046b51e4386bd04b2d359805f439231e4142be079080ea8889f0bd2a35a8259685f438c106b42289136a28030c5f47ff81c991c8c87204473078bc3c508685432c0770c1ab60d660392231d9188c0b5a0607064e836121b111ad406b8035a0376c1b2e53fa1ffe0481459b84ffc72bc2fec09421cf70f0da7860927c1a21196e042e033904cc87ff8785c1c8c8a1e3bab0fff0ef4277e03baa8a6b05330285c143e072643902239809028b37072ba1524a7dc2db918be87fe0d5a21a150d0c8d0f432c01964196c0d5b06a781ab018ec860042e9188b836121b111ad406b806ed8365c244404d044cfa25b812de6a6e3bd41ab5454b1aee862fa18c4d5d43ffc1c8e8bff05ff074e13b749dc33bab0685432c034f81ab61a4e0b8506c246c3a35a81ade0ddb06f70488830842a7c24860a960ab5063042610267d0d928d9646b5035bc1b3e06d206fd836bc0a088c8642a1214944efc3ffc14360a17050f81c950e4c87204d5781150a7643ffc3b0485f40911218381bb686ee46ef2377d1ad406b606b781ae80d8406c5036481b580e0006fe035c815093b328a1b050b8287c0e4a8726439022398355e08fe4810813d84cdc209c08028fff0413274ec3b1e85b202408490c35681c820802863047ff810a8133689764292813d8190c88fe0328a1c810c426ad608028fff0eb6a35a81afc06d2037a024f8115c842a04cfa36591ade0dee0308275c4141c74b216de8630464f0179060d4100516de8fff036001b080d9206d4036b037ac09a0899f42a1218410bcc1d430eaa01c993a8e8a17042b875300e4088fe4240a13d898b410050c6090214262012e4104c85264e9e0d6b85b723ffc0e4c9ac30d2c9ab58200a2099131e9aa01ad70b6f4318212e809700b9b429321bb918ee47f61ffe04720d58872087ff874583a548d6a035a0376c24440c2646f7235bc1b2c12ee03932285cbb2c317d1ffe0deb0308a3099244485f1037721ad81bd40c1a464d016c418ec94aa06ada1c810cb006850e251cdb8200a2dbd094404540e8204888184c8deb46f7235a81ade06b406cb0209909a0899f425d0261c5cdc18c11bb68dde46b5035bc0dac06ea06f581bf80a848b6a4308a325cd19c15f013b673c609621ab44a37099a8e7604018200a738139d00c264e74a48891bbe889f349b140139c7040146f5a35a80d68089f20291ae603aa22878bb2c2b1827288d6a06bd0209c22642db918be9bad45ff82ff8956c317d1eec0fb707df83add0f228f37450f82ffc17fc09ce063b271701ab68658035483558187c18ba0c6087fe07ff03bdc0f8807c503ea81fc81fcc0ff607f7a22980fcc9ca40d9186d591f7c9bd746eda37790b340d6a06b781b580dd406fe0809812840944054245b52325c876415600aec1c8505b7a18a439028d6a06ed837ec1bfe0b9b42f102f18178e099b46cb235bc1b5e0dd7382b040045b721ff81ffc1c1744ab071800f8a0fe607fb03fbd08b071e620268cae06fda35a816de86c903780266d178e2fba0c608c864839865185b7a18c1158c09170dd502e6d1bb68dde4deba35a81ade06d606e781ba80de006fe0809812840944054245b52325c16ae8b3602cd0bee8200a7164364c1c4036ad0c5f429903298d7dc100538ac85763897091f0e2686bad1bbe86ba035c9389831822b18192c301e0af8147338911c4938830552356708a60fcb1c4242fc01f081f4c0fdf0d7307608200a48891bbe86ba044f81ae48a2410010802890647ff021fc08820442038b21c600af80caf091121148114c0ddb46efa38591c4c8d6a035d0227c094204a202bb01b580dd406b904132150916d4888f028f016980e14856844e706bf426cc6e5908b0702a0c6087fe0250812880a848651064321494192e0f574d6c05b4844386fa808028ffe03f706bad28e60ddb46ef2377d08a408a6075f235a81ade06ba03cf23f1d0dac06fe035c815d8113e04a10809820990a84888f028f01e51139c1b07136d1bdd0def217e00ef207c207d303f7c28e60760450f8229835621f9608a46efa0ffc0fe64d71a32bc1bb6961b36530ddb46ef235a81ade06ea037f0404c82c42db918be9202048322db918be8ffe02e121528174e8c36061d015a518ec85a9429501948124c14e608028b6f448f0247c37540b9b46eda1bb91ad406b603648363c1336842a04c7a209c810c189062dc1d550f248a1f35630b6f431821788178c0bc704cda1b251b2c8d6a06b7837ec1bfe0daf06eb8404c094204a202a122da90ca266da0802890645b72317d0c609b204d9186c9836ac8ddb46ef2377d1ad40d6f035d01b240dac06ea037f01ae413369013044382268085419570d948209920b0888f02290128409441b5142a122da90a320a5e052f814c00a640c970876232190b340c9a076f83eec0f920fb707df81e45366a09b64675233ad0cb00659069f0356c1aae05c2463b230d831742dbd0ffc0b9b4911017c87df418c10ffc0ac606eda41611ad406c9036b01bc81bd6099b42508128812ee054245b521478192e10ec4603816681f7c8791479ba1845139c09b6430211d48200a2dbd176e0b9b46eda377d1ad406ba036481ae41336842a2289063045a3816905b541ff81fec85f60fbd07fe02be02bd87df41ff81ffc0fef42fb0fba8329064e867503558136c8a6a18b70d3e02a61af584832317d0b400b46075da15a1360c1a32120c8c5f428c028d81e3c8758426d233ad0cb206863569040045b722a1c0a88054502ad241d82b8c346d196e33be138c8c764c258679868b834e80b5215aa16dc85c24d72a30e8d22c6b711ad406b435bd0c47042d86ac855d41ff81ffc0fee09110fef83b0a287cd5dc2db9358a170a0ffc07f109110fe6832d0d5e82d505268200a20f8984435e80dac09170d661ad483ff0286c35701abb0ec30401441f0530d08029013437f235bc1adc4c2208028ac6041f026dc22642968643418b9194c6b0229420c3a35810d3e432c01a14d5a4317d255262320d588cb606879ab489219ab48d591ab484f588fe83ff02cdc28d83f5e2cfc085b2fcd085b0ab91a6b18bf0a9f054b12b6847314de825d125e8d4fa13701ad40deb0c2106582bff0c5f43302331d0cb00cb7069f0356c1ab469920d6c363e09b8096e03082549108028b6f435a0376c104c84c617370a47025b06a442a144c20200c1b591b5e8d6a06b781ad01b2c1a0a09a104b602a121341210a36be0b500446054b056a853709b6869f21a810cb0065a06750339c088a09b6426d22738268c13a00964266a0cb01982120c885e0d380245911b46836094a4b3215f416420904848142351a5c8342a343d0cb00cb6069f0356c0d581a6118ed04e80258899a85b72329818b6862e4312920c8239082684e7812f0266418942e142598152c20de194c061c0c5d0aba42ae215280aa0170a14fc65360a5431da0c4431da0d7406b9202904e80258099a82520236c47bc273c12f61332174e8d57432c8d46851f012c04db4266916dc8cde466fa19600cb20d3e06a3017091876054a174f06304b5781830643447245b7c100517d605150d0381849184c888e0413210a8133e86c946cba35a80d700ddb06fd837e890f4317d147c04e802580266919bc8cdf432c019640cf40d5b033f0277818ec861c13cd041c080304014218810d84134129047bc19850cb219fa08028430021a8826835a235b90d728d6a06b781ae81bee06fe06ef9404832d06b28cfc066e11d340f8603f819ba8318217a433c28491051b814701cfc0f87048d0662433d28439021d03c1d0bdc3dde080295624264067880a8486d64caa0daf828917b68318266ed168e05a402d281d240fe2091b063d816d9331206ea46eb2375d0dd8997246b501ad81ade06b8029e014500a2c06b406cd0376c1af60d9e06db01b900df20dbe06f781e250bdc10b203ee26528afbc123833126682322418c2332c048e336b0c97190d0401431826624333e19a0451b814700f5c851202a121b591b5e8d6a06b781ad01b0e10b2024121205083c08e7104d08af3335063045a383d9d0b6c851232e514730c26065a90a245e7e09f8198f43a081ee40f9c0fa60cc499338cac01238331207a807ab03d18c99c18c1158c0a270cb902dad0b6c85a40cb5224680c7c1957436b236b91b5e8d6a035b035bc0d6806e806c3842c816ae88d60905040143752375d1ad40d6f035a0361c2164654231360b6b42db26594216465360c6086b446b7235a81ade06d606f581bf8222c05b104a303219192e150a09e265320c608a37028e054286b5035bc0d680d87024121205083c64e228e650060c52091f326f04014ca2240a8236a8abf441f972d8200a2b183272841e0413263580898845002c4a13482f5c18822f6a63460852209a325c8e6a03b601de4324814730c260626c312e2dae3240048e0c9423e1c1e0e84392ac5184c0c4d82dad32448439021d18968a3983c5cc4bc10050c6084c80c4a86428313a88bb022f012401d0e8e9b021d0587811fe86c246c3a35a81ade0dfb06eb837b8215e2dae0802863042ac063e5146e051c073f060600a8486d646d7a35a81ade06b406c3842c8262a1206318e989d4200a2dbd0c6088bb045f01d201d3607510206063450b5418dd46b5037ec190c98de05b5a37590dd886b6035c036d80dc806f906f798d8821718d385b7a1b681b8e0deb037c0635831262c5e16de8ac608e58a9b85af85fdc3a2c2dbd158c05b646eb21ad81b6c06e4058b216290bb42a6e080286304c4ea22ec08bc0748074d81d441d1c861e0597815242f4685a605a7016d90dd48dd646eba1bb11ad406b606b781ae01bb60dfb06ff837f81b0e0def0240229d80a78189e0b6701ce12fea0c864c4522d7c28e21d163124317e09440b6b4375235a80d6810b22ed704a02d97085f2ff1048c0c1390588bd80620866f219c50cb00cb606ad81ab018ec86520c5d0b6e45b7a317d19340c7646ada35790cb0065a06ab01a8018b486210312819450b84860902e70b9b87ff81698125e0b56072ba18780c4c0b270a668492c30c4985d48352375d1ad4047006b78376c0b228dbe081502a7855fc61751ad40ddb0837a1520bd0c2b180d8406da06dd823fd08d80626092581645153c0abf42af22f9c104e153a08028866043788268c13983d832c86ae83ff03ffc1dee07c403ea81fc81cbe8f6b4c1b03ef908740b3b0c1e012642db41ba91bae8d6a06b781ad01b0e6082085c07fe0c1421648166e0fd743130490c2f46861e02a4831691574856428d1181e43752375d1ad40d6f035a0361c2164130f049708ff83ff016d90b4c0b5607eba2cbcbd1c1ff81ffc0fff0bdb210b008fc17fb07fd03bdc0f8807d503f901fe81fde8e5f43c623dad1eae843a085923ef90d6885ee06b501ba816d685b00bfb87e682bb17ed8be801005109e08af2faf057602ca97ed85b7a30180c9886114613217540bc42e6e153e4bd22fca8ca6030e018b90d588cb6068782a5855d42db918be968146238189418ec8d5b46af219600cb40685035002ae90a94170a080297d246b501ad00838209a1aec082710f50401431823ff81ffe043a0433021bc1c9e0e5b472f01cc4104c86b446b721ae51ad40d6f035d01ba81bd606fe06ef82dad0b6c902a02d896ec848f179f8200a2dbd2f54883f058ba2ebc0baa309a16de8602061322eb826f41005158c0620090f8b1786b501ad0228810060c3c05490af0023382c2c18c10ffc0ffe056305e351fec8c7a07f7244590dec8def425101ad80d7006e8037602dad23762daa0ffc0ffe07ff85de01fde8e5f43c623dad1eae976b42c902cec166e0fbe47eba17b80a920626030f03169110e51a21ffc0fff0bb223bec1f1c0faf03fa03fdc0ff28731478da5da91676093e2d1307e042f7022981f9e85950921966687ff03ffc2dae0721072701ca00e580e5b439701c041c8c87254baa81ca90bdc5bae1676173e4ba6a40a91bb68d6a0375012805b5c2dbd08e404a005b5a1ba91bae86ec46b5035bc0d700db706ed837ec1b7c0def2dad04014b87235a80d680ddb037a040a82e580b6b46eba35bc1b0e0dbe047fa2afd0ac08421042b08268200a41cd0b6005b10b8ca1bd91bdc8def483321ad81ade06b803608361c0dd808ff42db210840b54235e16de86304309230992d5e064a060d216d90bca0dd748e28abf8200a18c10d8006c206dd8373c0dd40deb047fa2dad0b6c85b002d885bc9205485f00377237790d6c0d6f036e01bf8190c85aa046ba205c08420aaf0abd06304563030990ac0864a02c40b57883a0c26849f03ffc0b2a12430a32859981cac8fff049b016c016d686ea46eba35a81ade0d87047fa530108d416911caf093e2d970abf4309250d4b19415d80b2a0a9602170490c55d413a00960042e13350ffe0b4fa16482d1207f603fc03bb80fa0078a43da21ea52c900ffe02ca83ee92cc08d6a035a02c9c2d561faa120c89660b43a10b808880997448b251bc66f42dbd0c248c26460b120a8200a2268113e04520413211a811fe8d8746b7837b8110e088f288f040045b723ff82cea895604ab812b01ddc8ec743b525a3d0bdc1689459d8edf830f01524af4c226808a40ece44e78293c919435a8afd41288b11c40a855fc2598152c042e04cba583c41bc196465d459f8152c042e15750c5f4342a343d0cb00cb606ad81ab018ec865218b70ffe0b1881fd80ff00f7f03e803f6c0f1487b443d4a59950bdc12430b33022987e3c2a589ff43ff81f7496482cc30d6f1bbd15fd0200a2dbd0c608deb044d0227c08a408870a23a223c104c8d6e435ca35bc0d7406fe06ef840a80c248c26460301808190c86091737040145b7217a417b40bd602e1234fd0cb206790b1e235a80d684e221ffc0deb03092226808a4060403cf2273c09780a4f138d05e5155f162f42f495fe8aff258682c3c07a5438903edc1eec0fbb2c4d0451228904a20b1122cdc113e582a1f6c861e049b01530af4c2cec205492291bb70d6a0dd505582c1d06590d050a96021704ff82bf8879c44b30273c106e899a4a080cba844f812882c148b372bb5040145b5a1ba91bae8d6a06b781ad01b0e0826420f08ff82d51073833209168afd235a89ca43d1c28e21e9a1bd60c26425111c3859d82dad1bac8dd7437621ad81ade06b806db036f81bde11d00ac10aaf42f28612820022419299a15e00af082459116c08ba0b090b4f2ac906964697219600cb20d5b06ab94c7820022db91ffe15bc44ab0255c12b40ee6477d81c8528e60ec74a39028780bdc07684a00a18780a24076a4313031691aac8d57432c019640d02067e027f229784f342db918be94d40ab1055650bd205ec02f5056710a1005120513814500f048781478d03c180f100784078b03c3d0c4c061e02e1234f90d408658032d035581abc062c4329130c87ff856601c8c8f1b28030fff0ac921cc524d092cb46b506b485b723ffc270e0e3e072701ca00e58072e039801c041cae85c242a4834f90d408658032d0345c0d2c06660200a24191ffe1521072b215d8126c04a2025082459169e14aa46b501ad02ac807254a6f020990854099f4222036590ad48d6f05fd837b86134187808cc16160c608a37028e01f201e0e851402a121b59262836be1ffe154a078301e200f080f16072323c6c1e1e85490a00a1420248613fe04530f0e85b7a18c11ffe05140a99218600c320f8e07d781fd01fee073147ed21524114c0fcf49ff2490d142e0f6e4a80a12841ad406d20a0b0fff0a39838f81c9c0728039601cb80e020e5742a485430248613fe0a908e5686f7242144cfc14e062dc54651ad406d606e781ba8a8dc4888a1ac12840b60529e1bb60dfb0911012840b601435437b237bd0d6c06b8037401b600dd8529e1ffe0a6b05330285c143607264392a537829f694c046b501b581b9e06ea29fb122225dd052c025114a7848323ffc1cac93fe4342a1a190cb006590332019a4126c091645a78111008ca125a08028826435a235ad0d728d6a035b01ae80d920d7f06ef822b9244404c2133f0469025c023f90d8486c446b501ae01bb60d97091104d08264017b8143c0a960a4f8503d104e530a0cc88ccf432c032dc1aac0d5f0a5092068a60235a80dac04a10a850ac60a53044a8a51840185b7252d51aac8d57432c019641a7c0cba02e12259c41bc2db918be92000a50831d928540d5e441ba196812ce06a00b8506d606e781ba827f0150a08028d7a46b501ad008aa209a194c0c370c5d08872933061e0a34018b9194c142a285b14860a39052510f98947f1e8f148c4a3f83dec0fd00fd6092184ff8114c1f860f440f4f03d50490c27fc08a60f4d0f8e07d781fd01fee124309ff022987e7c2298280285120a3ca3d790c4c51ae28d6862607ad83d981ed414710f630514270f0a272803124327fd06581a7d06580cc90672465b8688892193ff82a48187818b48d57432c832e8a16c3ff81ffe0721072701ca00e580e5b439701c990e4a8e46459b82cec1cae872a42a4818780bdc06260921831691aae8659065d034b8085c142d446702ae90ac816161ffc079443cf21ed1147c04e802580293c09780996466f2337d0cb00659033c033ac138c90aa136d0b6f4318230990c24860a060b920b84d72474c4dfc10b812cc08ce106f065c465d219600cb20d5b06ab920682a9018900bc28c5a46a3a19606ab42dbd0c6092220613218490c140b9b430081764190c84d046fda35a8364c48d033f4196466fc3ffc0e420e4e039401ca90e58072e03980395d1cac93dc1c8d12070613248783094245c127c4fce0a920576054f855a85b7a18c1184c93930c250630456302dad26d22daa192e2d5e0ffc0ffe09ec83fe81dee07c403ea81fc80ff40fef43c6222980fcc932846b5037ec2026130b42c902cdc16760fd747df22a7c0a92057624390630456304f01195e13284985a2cdc1ad406b409ad81288080288a6044f820992790041e11fd0d8646c3a1ad81ade06e806eb837b822e42daa08028ffe056301fd81fdc07f8077703dfc0fa00fdb03c524e511ad40d7a036001b080dac0dbb047f21205114c089f0250810780b240fc74413211311adc86b946b781ae80dfc0ddf080981509148e08d74587846d41f748576054f82a5890e41ad09c4c3258190c85264304818085cdc18c1128c0c9f02a12325864341005113e45120ffc0ffe0264024d8122e136a07f703fbd127c089f09bc235a80d680ddb091112688200a1b08259688fe4911210781bbe8826435d06b986fda1bf91ad40d6f098812cb849f1368864b91bb831822b1826508d6a06ed837ec2026130b42c902cdc1676135049a8a31e8222c86f646f7a12880d6c06b8037401bb016ae2daa244449e218be87fe07fd038d80e9c0ef703e201f540fe407fa07eba3ef9114c127842a481f990bd20a9f02bb04c090ab48b5a0342a1a191a1e9243432c01964196c053603320356c1a5c06ac085e231d9169e0c3705832163062bc1005158c0d7a036001b080dac08fe4240a227c0942041e059b81131104c88d746b72291c1ade4976166e235e085245121ad40d6f06ed83658982c37789114100508524c262486156a194c31da090292241b0f088e104d089f104d08e70262050689110267d204c13420ffc0ffe07fd038d81c6e074e074f01df00f8807d603f903fbd0f188a9625cb12430ab90d6a06b781ad01bb60d960200a2dbd133e84d0426281310173684ba104d08df25310b6e43ff04ad00ec28a1f095b217b00bd405c2469f234fd0d4086a1432c019640cb40cb6033001a680ccc0694095d842f1094a085b0230047c8200a2b181af406c9036b0267d09a084a10813a20f81adc844c46b7826dc92ec267d204e134211b604a4058f211e9118e2bea2486085b156f07fe028a04a810aec08a60fcd0c460312031d90b848d5e432d06a085b72356d1abc8658032d01a880d4005c245ff0ba783ff047ec126c0917094b211b011cc0f6b450b8189892dc49e10bd2055a4342a1a1924868658032c814d814cc0664069f0356c0d6210bc45b72317d0ffc089a0453011480fcc8f3e4573a1818181c05c2463b216a0186c497e08028ac60934a35a81af406c0036101b24090288fe42682107808988b37025b08d7835a01005113e0826420f020f811fc84d0436221ae06cbc17f8647c10a841341bf82026150a0b228b6e434d2492d0cb205ec02f5034fc2e141ff8249e84ec04ed878c83ff03ffc1cbe89da1c8d0699434d219600cb20d56035704819194c316e16dc8c5f4342a343d0cb00cb6069f0356c0d5812064319121085a70c76862d232d8356433ad0cb2355e1876170a137e8996433c2196066f415a90ab4868c432c868686dba35a80dd441621676055e46df235bc1bae416216de85f102fa0b9b841f8a9b85b7a47bc31842db90bdc0a1e02ad21a151a1e8658065b034f81ab606ac09032329818b6862e4312030d82e1432190c022e6e190c86500a8511e316df0b6e462fa480018ec8614030a8c5a83290311862dc196034cc1ad81bd4306a16dc868e468f219600cb20685069f815690bd405ec0b85064805d78c0788f482e6d0bc80609062f2192064342dbd0c608baf030083179193c321a17cc0bdf17370abe42f282158557c100516de8612455f2179410ac08264557a46e46b5c471034cc2719210833aa0db4474210ac2afe08028b6f4563020fc0a9c85d802eb0c2682b022afd0bb005e517370d6f1b7d065819d5063045630373c0dd40b6a45b5a12640c940b3716af0afa0b1d06b60db90611430921750603c40a80b3815820c60904a21d910b2435a235ad1adc8d6a035b035bc0dac0dcf06f501bf88cc440d82072106a4836841f020fe10bc44ed84444223410a9088a040cd0aec461616de863045b522dad166e047e08c4832190c940c970613218450a8485e2052d8c1a831822b1818ee091716af0906462fa445d0b4205ac048b22da916d68518028c81468146c07c1031a01648166e0f7b454f844e08b4c2dbd0c608ac605aba31dc0c940c264308a178889d418c111340887087f02dbd0ffc0c264308a17a40bc4060402ad21a150d0c8658032c819e00d180d4f08242452821d88d6a06ed844e91736860c02e701e650c0089ce09c50630463b8325c22748d6a036b1143841388268250811480a848799428901450138e8f5b425e0f06837a0114860d418c1158c06f646f7a1ad80d7006e8036c0126416ae8c970250811480a848799428401448144e051407ada1e891e0c8626030f017b809780c5a427f235590cb01a06120c87c207ef8916854f910e85b7a444c31842cec82c417f017f41846120c870e038a891684832317d0c6084a205b522dad0b4c0592059b8439821380916428c028d80e1c10e945fd8192821d88d6a035a01005110e1048468da227c08a40cb7041321e6519de088f078f2273826cc2b181b9e049916af0c26484fa17a483bc1005120c8c5f431822b181bd686f646f7a35a80d6c06b8035a01ba00db00886044d0221c09320b5742508227c08a40c97041321509111e0512028a04304122c8519051b03c190f328f1e47ada17b885bc241918be85a205a304250567424190ffc07c403f9091682d51071827401569097809bf484206858200a217c0868209a0b6c8c26430921928193e321a0c0841c2120c9058459b82cec2066854907bd81fa048b434fd0cb2347a0c228604044d0ae784832317d0b4005a205a3042500acc8bfb21070400468ba1a310cb00659065f81a380d32068602b8a2c790b1c8ab6421101898238c35bc6cb4196033c430990c2285e903021078848323b681dd6245a120c87b807cf0916830f07a282b8215690d1c86580d0b064a190d063046fd816c464342fec308c41552054419a120c873e03a40916848323ffc1c9c072c122d040147ff837ad1bdc8d6a06b781ad01b7c0560421d0219810de0e3f0381082682510b6b82a501540821418c11676102a02b022dad0b6c8c264309236ed193e064a06b5037ec64342da916d685a6059d815a90aec40ce120c8b6e481e024591fbc0fe70b850b6e43e081f182e142419167e07be122d090647c701fd048b424191f6e0f76122d090643de01f8848b424191ede0f9b122d0b6f45f3817c05cdc4090200c10050d681022041f0826821504018200a2dbd098804c5041322e6d0d7286ba1bbf0401436b235a80d68045004478826831821ff81ffc100807f703fbd0ff207c003f70329c0caa321a0c6087fe032a01958195e0ffb03e283f981fec321a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 16420 20515 == neg 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| neg 79 ||| neg 96 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| neg 79 ||| neg 96 ||| pos 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 16420 20515 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), ⟨(m.upC 0 0 [1, 4] (by decide)), (m.upC 0 0 [1, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [1, 16] (by decide)), (m.upC 0 0 [1, 32] (by decide))⟩, ⟨(m.upC 0 0 [2, 16] (by decide)), ⟨(m.upC 0 0 [2, 32] (by decide)), (m.upC 0 0 [4, 8] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 0 [4, 16] (by decide)), (m.upC 0 0 [4, 32] (by decide))⟩, ⟨(m.upC 0 0 [8, 16] (by decide)), ⟨(m.upC 0 0 [8, 32] (by decide)), (m.upC 0 1 [1, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [1, 8] (by decide)), ⟨(m.upC 0 1 [1, 16] (by decide)), (m.upC 0 1 [1, 32] (by decide))⟩⟩, ⟨(m.upC 0 1 [2, 16] (by decide)), ⟨(m.upC 0 1 [2, 32] (by decide)), (m.upC 0 1 [4, 16] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 0 1 [4, 32] (by decide)), (m.upC 0 1 [8, 32] (by decide))⟩, ⟨(m.upC 0 1 [16, 32] (by decide)), ⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), (m.sepC 1 (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 0 [0, 3, 5] (by decide)), (m.upC 1 0 [0, 3, 9] (by decide))⟩, ⟨(m.upC 1 0 [0, 3, 17] (by decide)), ⟨(m.upC 1 0 [0, 3, 33] (by decide)), (m.upC 1 0 [0, 5, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)), (m.upC 1 0 [0, 9, 17] (by decide))⟩, ⟨(m.upC 1 0 [0, 9, 33] (by decide)), ⟨(m.upC 1 0 [0, 17, 33] (by decide)), (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)), ⟨(m.upC 1 1 [0, 3, 9] (by decide)), (m.upC 1 1 [0, 3, 17] (by decide))⟩⟩, ⟨(m.upC 1 1 [0, 5, 9] (by decide)), ⟨(m.upC 1 1 [0, 5, 17] (by decide)), (m.upC 1 1 [0, 5, 33] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)), (m.upC 1 1 [0, 9, 33] (by decide))⟩, ⟨(m.upC 2 0 [3, 0, 6] (by decide)), ⟨(m.upC 2 0 [3, 0, 34] (by decide)), (m.upC 2 0 [0, 6, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [0, 6, 18] (by decide)), (m.upC 2 0 [0, 6, 34] (by decide))⟩, ⟨(m.upC 2 0 [0, 10, 18] (by decide)), ⟨(m.upC 2 0 [0, 18, 34] (by decide)), (m.upC 2 1 [3, 0, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 1 [3, 0, 10] (by decide)), (m.upC 2 1 [0, 6, 10] (by decide))⟩, ⟨(m.upC 2 1 [0, 6, 18] (by decide)), ⟨(m.upC 2 1 [0, 6, 34] (by decide)), (m.upC 2 1 [0, 10, 18] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 3 (by decide)), ⟨(m.upC 3 0 [1, 11, 19] (by decide)), (m.upC 3 0 [1, 11, 35] (by decide))⟩⟩, ⟨(m.upC 3 0 [1, 19, 35] (by decide)), ⟨(m.upC 3 0 [11, 19, 35] (by decide)), (m.upC 3 1 [2, 7, 11] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 3 1 [2, 7, 19] (by decide)), (m.upC 3 1 [2, 7, 35] (by decide))⟩, ⟨(m.upC 3 1 [2, 11, 19] (by decide)), ⟨(m.upC 3 1 [2, 11, 35] (by decide)), (m.upC 3 1 [2, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)), (m.upC 3 1 [1, 7, 19] (by decide))⟩, ⟨(m.upC 3 1 [1, 7, 35] (by decide)), ⟨(m.upC 3 1 [1, 11, 19] (by decide)), (m.upC 3 1 [1, 11, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [1, 19, 35] (by decide)), (m.upC 3 1 [7, 11, 19] (by decide))⟩, ⟨(m.upC 3 1 [7, 11, 35] (by decide)), ⟨(m.upC 3 1 [7, 19, 35] (by decide)), (m.upC 3 1 [11, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)), ⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)), (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩, ⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)), ⟨(m.sepC 4 (by decide)), (m.upC 4 0 [5, 0, 12] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 4 0 [6, 0, 12] (by decide)), (m.upC 4 0 [0, 12, 20] (by decide))⟩, ⟨(m.upC 4 0 [0, 12, 36] (by decide)), ⟨(m.upC 4 1 [6, 0, 12] (by decide)), (m.sepC 5 (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 0 [1, 13, 37] (by decide)), (m.upC 5 0 [1, 21, 37] (by decide))⟩, ⟨(m.upC 5 0 [13, 21, 37] (by decide)), ⟨(m.upC 5 1 [7, 1, 13] (by decide)), (m.upC 5 1 [7, 1, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 5 1 [7, 13, 21] (by decide)), (m.upC 5 1 [1, 13, 21] (by decide))⟩, ⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)), ⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)), (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), ⟨(m.sepC 6 (by decide)), (m.upC 6 0 [14, 22, 38] (by decide))⟩⟩, ⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), ⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)), (m.upC 6 1 [7, 2, 14] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 6 1 [7, 2, 22] (by decide)), (m.upC 6 1 [7, 2, 38] (by decide))⟩, ⟨(m.upC 6 1 [7, 14, 22] (by decide)), ⟨(m.upC 6 1 [7, 14, 38] (by decide)), (m.upC 6 1 [7, 22, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 1 [2, 14, 22] (by decide)), (m.upC 6 1 [2, 14, 38] (by decide))⟩, ⟨(m.upC 6 1 [14, 22, 38] (by decide)), ⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)), (m.upC 7 1 [6, 5, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 7 1 [6, 5, 39] (by decide)), (m.upC 7 1 [6, 23, 39] (by decide))⟩, ⟨(m.sepC 8 (by decide)), ⟨(m.upC 8 0 [9, 12, 0] (by decide)), (m.upC 8 0 [10, 12, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 0 [12, 0, 24] (by decide)), ⟨(m.upC 8 0 [12, 0, 40] (by decide)), (m.upC 8 1 [9, 12, 0] (by decide))⟩⟩, ⟨(m.upC 8 1 [10, 12, 0] (by decide)), ⟨(m.upC 8 1 [12, 0, 40] (by decide)), (m.sepC 9 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 9 0 [11, 13, 1] (by decide)), (m.upC 9 0 [11, 13, 25] (by decide))⟩, ⟨(m.upC 9 0 [11, 13, 41] (by decide)), ⟨(m.upC 9 0 [11, 1, 25] (by decide)), (m.upC 9 0 [11, 1, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)), (m.upC 9 0 [13, 1, 41] (by decide))⟩, ⟨(m.upC 9 0 [13, 25, 41] (by decide)), ⟨(m.upC 9 0 [1, 25, 41] (by decide)), (m.upC 9 1 [11, 13, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)), (m.upC 9 1 [11, 1, 25] (by decide))⟩, ⟨(m.upC 9 1 [11, 1, 41] (by decide)), ⟨(m.upC 9 1 [11, 25, 41] (by decide)), (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 10 (by decide)), ⟨(m.upC 10 0 [11, 14, 26] (by decide)), (m.upC 10 0 [11, 14, 42] (by decide))⟩⟩, ⟨(m.upC 10 0 [11, 2, 26] (by decide)), ⟨(m.upC 10 0 [11, 2, 42] (by decide)), (m.upC 10 0 [11, 26, 42] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)), (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))⟩, ⟨(m.upC 10 1 [11, 14, 2] (by decide)), ⟨(m.upC 10 1 [11, 14, 26] (by decide)), (m.upC 10 1 [11, 2, 26] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 11 (by decide)), ⟨(m.upC 11 0 [10, 9, 15] (by decide)), (m.upC 11 0 [10, 9, 3] (by decide))⟩⟩, ⟨(m.upC 11 0 [10, 15, 3] (by decide)), ⟨(m.upC 11 0 [10, 15, 43] (by decide)), (m.upC 11 0 [9, 15, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 0 [15, 3, 43] (by decide)), (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), ⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), ⟨(m.upC 11 1 [10, 9, 3] (by decide)), (m.upC 11 1 [9, 3, 43] (by decide))⟩⟩, ⟨(m.upC 11 1 [3, 27, 43] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), ⟨(m.pinC 12 0 (by decide)), (m.upC 12 0 [13, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [13, 44] (by decide)), (m.upC 12 0 [14, 28] (by decide))⟩, ⟨(m.upC 12 0 [14, 44] (by decide)), ⟨(m.upC 12 0 [8, 28] (by decide)), (m.upC 12 0 [8, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 0 [4, 28] (by decide)), (m.upC 12 0 [4, 44] (by decide))⟩, ⟨(m.upC 12 0 [28, 44] (by decide)), ⟨(m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)), (m.upC 12 1 [13, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [13, 8] (by decide)), ⟨(m.upC 12 1 [13, 28] (by decide)), (m.upC 12 1 [13, 44] (by decide))⟩⟩, ⟨(m.upC 12 1 [14, 8] (by decide)), ⟨(m.upC 12 1 [14, 28] (by decide)), (m.upC 12 1 [14, 44] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 1 [8, 28] (by decide)), (m.upC 12 1 [28, 44] (by decide))⟩, ⟨(m.sepC 13 (by decide)), ⟨(m.upC 13 0 [12, 15, 45] (by decide)), (m.upC 13 0 [12, 9, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 0 [12, 9, 45] (by decide)), (m.upC 13 0 [12, 29, 45] (by decide))⟩, ⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), ⟨(m.upC 13 1 [12, 9, 5] (by decide)), (m.upC 13 1 [12, 9, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 13 1 [12, 5, 29] (by decide)), (m.upC 13 1 [12, 5, 45] (by decide))⟩, ⟨(m.upC 13 1 [12, 29, 45] (by decide)), ⟨(m.sepC 14 (by decide)), (m.upC 14 0 [12, 10, 6] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 0 [12, 10, 30] (by decide)), ⟨(m.upC 14 0 [12, 10, 46] (by decide)), (m.upC 14 0 [12, 30, 46] (by decide))⟩⟩, ⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), ⟨(m.upC 14 1 [12, 10, 6] (by decide)), (m.upC 14 1 [12, 10, 30] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)), (m.upC 14 1 [12, 6, 30] (by decide))⟩, ⟨(m.upC 14 1 [12, 6, 46] (by decide)), ⟨(m.upC 14 1 [12, 30, 46] (by decide)), (m.sepC 15 (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)), (m.upC 15 0 [13, 11, 31] (by decide))⟩, ⟨(m.upC 15 1 [14, 7, 31] (by decide)), ⟨(m.upC 15 1 [14, 31, 47] (by decide)), (m.upC 15 1 [11, 7, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 1 [11, 31, 47] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩, ⟨(m.sepC 16 (by decide)), ⟨(m.upC 16 0 [17, 0, 48] (by decide)), (m.upC 16 0 [18, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 0 [20, 0, 48] (by decide)), ⟨(m.upC 16 0 [24, 0, 48] (by decide)), (m.upC 16 1 [17, 0, 48] (by decide))⟩⟩, ⟨(m.upC 16 1 [18, 0, 48] (by decide)), ⟨(m.upC 16 1 [20, 0, 48] (by decide)), (m.sepC 17 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 17 0 [19, 21, 25] (by decide)), (m.upC 17 0 [19, 21, 1] (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 49] (by decide)), ⟨(m.upC 17 0 [19, 25, 1] (by decide)), (m.upC 17 0 [19, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [21, 25, 1] (by decide)), ⟨(m.upC 17 0 [21, 25, 49] (by decide)), (m.upC 17 0 [21, 1, 49] (by decide))⟩⟩, ⟨(m.upC 17 1 [19, 21, 25] (by decide)), ⟨(m.upC 17 1 [19, 21, 1] (by decide)), (m.upC 17 1 [19, 21, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)), (m.upC 17 1 [19, 25, 49] (by decide))⟩, ⟨(m.upC 17 1 [19, 1, 49] (by decide)), ⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), (m.sepC 18 (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [19, 22, 26] (by decide)), ⟨(m.upC 18 0 [19, 22, 2] (by decide)), (m.upC 18 0 [19, 22, 50] (by decide))⟩⟩, ⟨(m.upC 18 0 [19, 2, 50] (by decide)), ⟨(m.upC 18 0 [22, 26, 50] (by decide)), (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩, ⟨(m.upC 18 1 [19, 22, 26] (by decide)), ⟨(m.upC 18 1 [19, 22, 2] (by decide)), (m.upC 18 1 [19, 22, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 1 [19, 26, 2] (by decide)), (m.upC 18 1 [19, 26, 50] (by decide))⟩, ⟨(m.upC 18 1 [19, 2, 50] (by decide)), ⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)), (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 19 (by decide)), (m.upC 19 0 [18, 17, 51] (by decide))⟩, ⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)), ⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩, ⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩, ⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), ⟨(m.sepC 21 (by decide)), (m.upC 21 0 [20, 17, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)), (m.upC 21 0 [17, 29, 5] (by decide))⟩, ⟨(m.upC 21 0 [17, 29, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), ⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), (m.upC 21 1 [17, 29, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)), ⟨(m.upC 21 1 [17, 5, 53] (by decide)), (m.upC 21 1 [29, 5, 53] (by decide))⟩⟩, ⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), ⟨(m.sepC 22 (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)), (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))⟩, ⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), ⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 1 [18, 6, 54] (by decide)), (m.upC 22 1 [30, 6, 54] (by decide))⟩, ⟨(m.sepC 23 (by decide)), ⟨(m.upC 23 0 [22, 21, 31] (by decide)), (m.upC 23 0 [22, 19, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 0 [21, 19, 31] (by decide)), (m.upC 23 1 [22, 31, 7] (by decide))⟩, ⟨(m.upC 23 1 [22, 31, 55] (by decide)), ⟨(m.upC 23 1 [21, 31, 7] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [19, 31, 7] (by decide)), ⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.upC 23 1 [31, 7, 55] (by decide))⟩⟩, ⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), ⟨(m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), (m.sepC 25 (by decide))⟩, ⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), ⟨(m.upC 25 1 [24, 29, 9] (by decide)), (m.upC 25 1 [24, 17, 9] (by decide))⟩⟩, ⟨(m.upC 25 1 [29, 17, 9] (by decide)), ⟨(m.upC 25 1 [17, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)), ⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 26 (by decide)), ⟨(m.upC 26 0 [24, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩, ⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)), ⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), (m.upC 26 1 [24, 30, 18] (by decide))⟩, ⟨(m.upC 26 1 [24, 30, 10] (by decide)), ⟨(m.upC 26 1 [24, 18, 10] (by decide)), (m.upC 26 1 [30, 18, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 27 (by decide)), (m.upC 27 0 [26, 25, 31] (by decide))⟩, ⟨(m.upC 27 0 [26, 31, 19] (by decide)), ⟨(m.upC 27 0 [26, 31, 11] (by decide)), (m.upC 27 0 [26, 31, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [25, 31, 19] (by decide)), ⟨(m.upC 27 0 [25, 31, 11] (by decide)), (m.upC 27 0 [25, 31, 59] (by decide))⟩⟩, ⟨(m.upC 27 0 [31, 19, 11] (by decide)), ⟨(m.upC 27 0 [31, 19, 59] (by decide)), (m.upC 27 0 [31, 11, 59] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 27 1 [26, 25, 31] (by decide)), (m.upC 27 1 [26, 31, 19] (by decide))⟩, ⟨(m.upC 27 1 [26, 31, 11] (by decide)), ⟨(m.upC 27 1 [25, 31, 19] (by decide)), (m.upC 27 1 [25, 31, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [31, 19, 11] (by decide)), (m.upC 27 1 [31, 19, 59] (by decide))⟩, ⟨(m.upC 27 1 [31, 11, 59] (by decide)), ⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)), (m.sepC 28 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 28 0 [29, 12, 60] (by decide)), (m.upC 28 0 [30, 12, 60] (by decide))⟩, ⟨(m.upC 28 0 [24, 12, 60] (by decide)), ⟨(m.upC 28 0 [20, 12, 60] (by decide)), (m.upC 28 1 [29, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 1 [30, 12, 60] (by decide)), ⟨(m.upC 28 1 [24, 12, 60] (by decide)), (m.upC 28 1 [20, 12, 60] (by decide))⟩⟩, ⟨(m.sepC 29 (by decide)), ⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [31, 25, 13] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 29 0 [31, 25, 61] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩, ⟨(m.upC 29 0 [31, 21, 61] (by decide)), ⟨(m.upC 29 0 [31, 13, 61] (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 1 [31, 25, 13] (by decide)), (m.upC 29 1 [31, 25, 61] (by decide))⟩, ⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), ⟨(m.sepC 30 (by decide)), (m.upC 30 0 [31, 26, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 0 [31, 26, 14] (by decide)), (m.upC 30 0 [31, 22, 14] (by decide))⟩, ⟨(m.upC 30 0 [31, 22, 62] (by decide)), ⟨(m.upC 30 0 [31, 14, 62] (by decide)), (m.upC 30 1 [31, 26, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 26, 14] (by decide)), ⟨(m.upC 30 1 [31, 26, 62] (by decide)), (m.upC 30 1 [31, 22, 14] (by decide))⟩⟩, ⟨(m.upC 30 1 [31, 14, 62] (by decide)), ⟨(m.upC 31 0 [30, 29] (by decide)), (m.upC 31 0 [30, 27] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 0 [30, 23] (by decide)), (m.upC 31 0 [30, 15] (by decide))⟩, ⟨(m.upC 31 0 [30, 63] (by decide)), ⟨(m.upC 31 0 [29, 27] (by decide)), (m.upC 31 0 [29, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [29, 15] (by decide)), ⟨(m.upC 31 0 [29, 63] (by decide)), (m.upC 31 0 [27, 15] (by decide))⟩⟩, ⟨(m.upC 31 0 [27, 63] (by decide)), ⟨(m.upC 31 0 [23, 15] (by decide)), (m.upC 31 0 [23, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [15, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))⟩, ⟨(m.upC 31 1 [30, 29] (by decide)), ⟨(m.upC 31 1 [30, 27] (by decide)), (m.upC 31 1 [30, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [29, 27] (by decide)), ⟨(m.upC 31 1 [29, 23] (by decide)), (m.upC 31 1 [27, 23] (by decide))⟩⟩, ⟨(m.upC 31 1 [27, 15] (by decide)), ⟨(m.upC 31 1 [27, 63] (by decide)), (m.upC 31 1 [23, 15] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 31 1 [23, 63] (by decide)), (m.upC 31 1 [15, 63] (by decide))⟩, ⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), ⟨(m.sepC 32 (by decide)), (m.upC 32 0 [33, 48, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 0 [34, 48, 0] (by decide)), (m.upC 32 0 [36, 48, 0] (by decide))⟩, ⟨(m.upC 32 0 [40, 48, 0] (by decide)), ⟨(m.upC 32 1 [33, 48, 0] (by decide)), (m.upC 32 1 [34, 48, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 33 (by decide)), (m.upC 33 0 [35, 37, 41] (by decide))⟩, ⟨(m.upC 33 0 [35, 37, 49] (by decide)), ⟨(m.upC 33 0 [35, 37, 1] (by decide)), (m.upC 33 0 [37, 41, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 0 [37, 41, 1] (by decide)), ⟨(m.upC 33 1 [35, 41, 1] (by decide)), (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩, ⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), ⟨(m.sepC 34 (by decide)), (m.upC 34 0 [35, 38, 42] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 34 0 [35, 38, 50] (by decide)), (m.upC 34 0 [35, 38, 2] (by decide))⟩, ⟨(m.upC 34 0 [35, 42, 50] (by decide)), ⟨(m.upC 34 0 [35, 42, 2] (by decide)), (m.upC 34 0 [38, 42, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [38, 42, 2] (by decide)), (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))⟩, ⟨(m.upC 34 1 [35, 38, 2] (by decide)), ⟨(m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)), (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 35 (by decide)), (m.upC 35 0 [34, 33, 39] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))⟩⟩, ⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))⟩, ⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), ⟨(m.sepC 37 (by decide)), (m.upC 37 0 [39, 33, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [39, 45, 5] (by decide)), (m.upC 37 0 [39, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), ⟨(m.sepC 38 (by decide)), (m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 38 0 [39, 36, 46] (by decide)), ⟨(m.upC 38 0 [39, 36, 54] (by decide)), (m.upC 38 0 [39, 36, 6] (by decide))⟩⟩, ⟨(m.upC 38 0 [39, 54, 6] (by decide)), ⟨(m.upC 38 0 [36, 54, 6] (by decide)), (m.upC 38 0 [34, 54, 6] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))⟩, ⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.upC 38 1 [34, 54, 6] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), (m.sepC 39 (by decide))⟩⟩, ⟨(m.upC 39 0 [38, 37, 35] (by decide)), ⟨(m.lowC 39 0 [38, 35, 47, 55, 7] (by decide)), (m.upC 39 1 [38, 47, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [38, 47, 7] (by decide)), (m.upC 39 1 [38, 55, 7] (by decide))⟩, ⟨(m.upC 39 1 [35, 47, 55] (by decide)), ⟨(m.upC 39 1 [35, 47, 7] (by decide)), (m.upC 39 1 [35, 55, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)), ⟨(m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)), (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))⟩⟩, ⟨(m.sepC 41 (by decide)), ⟨(m.upC 41 0 [40, 45, 57] (by decide)), (m.upC 41 0 [40, 45, 9] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 41 0 [40, 33, 57] (by decide)), (m.upC 41 0 [40, 57, 9] (by decide))⟩, ⟨(m.upC 41 0 [45, 57, 9] (by decide)), ⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩, ⟨(m.upC 41 1 [43, 45, 57] (by decide)), ⟨(m.upC 41 1 [43, 45, 9] (by decide)), (m.upC 41 1 [43, 33, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 41 1 [45, 33, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 42 0 [40, 46, 58] (by decide)), ⟨(m.upC 42 0 [40, 58, 10] (by decide)), (m.upC 42 0 [34, 58, 10] (by decide))⟩⟩, ⟨(m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)), ⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))⟩, ⟨(m.sepC 43 (by decide)), ⟨(m.upC 43 0 [42, 41, 35] (by decide)), (m.upC 43 0 [42, 41, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 0 [42, 41, 11] (by decide)), (m.upC 43 0 [42, 35, 59] (by decide))⟩, ⟨(m.upC 43 0 [42, 35, 11] (by decide)), ⟨(m.upC 43 0 [42, 59, 11] (by decide)), (m.upC 43 0 [41, 35, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)), (m.upC 43 0 [35, 59, 11] (by decide))⟩, ⟨(m.upC 43 1 [41, 47, 35] (by decide)), ⟨(m.upC 43 1 [41, 47, 59] (by decide)), (m.upC 43 1 [41, 47, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)), ⟨(m.upC 43 1 [47, 35, 59] (by decide)), (m.upC 43 1 [47, 35, 11] (by decide))⟩⟩, ⟨(m.upC 43 1 [47, 59, 11] (by decide)), ⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)), (m.sepC 44 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 44 0 [45, 60, 12] (by decide)), (m.upC 44 0 [46, 60, 12] (by decide))⟩, ⟨(m.upC 44 0 [40, 60, 12] (by decide)), ⟨(m.upC 44 0 [36, 60, 12] (by decide)), (m.upC 44 1 [45, 60, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 1 [46, 60, 12] (by decide)), (m.upC 44 1 [40, 60, 12] (by decide))⟩, ⟨(m.sepC 45 (by decide)), ⟨(m.upC 45 0 [41, 37, 61] (by decide)), (m.upC 45 0 [41, 37, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)), (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))⟩, ⟨(m.upC 45 1 [47, 41, 61] (by decide)), ⟨(m.upC 45 1 [47, 41, 13] (by decide)), (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 46 (by decide)), ⟨(m.upC 46 0 [42, 38, 62] (by decide)), (m.upC 46 0 [42, 38, 14] (by decide))⟩⟩, ⟨(m.upC 46 0 [42, 62, 14] (by decide)), ⟨(m.upC 46 0 [38, 62, 14] (by decide)), (m.upC 46 1 [47, 38, 62] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 46 1 [47, 38, 14] (by decide)), (m.upC 46 1 [47, 62, 14] (by decide))⟩, ⟨(m.upC 47 1 [46, 43, 39] (by decide)), ⟨(m.upC 47 1 [45, 43, 39] (by decide)), (m.upC 47 1 [43, 39, 63] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), ⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩, ⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), ⟨(m.pinC 48 0 (by decide)), (m.pinC 48 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 0 [49, 50] (by decide)), (m.upC 48 0 [49, 52] (by decide))⟩, ⟨(m.upC 48 0 [49, 56] (by decide)), ⟨(m.upC 48 0 [49, 32] (by decide)), (m.upC 48 0 [49, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [50, 52] (by decide)), ⟨(m.upC 48 0 [50, 56] (by decide)), (m.upC 48 0 [50, 32] (by decide))⟩⟩, ⟨(m.upC 48 0 [50, 16] (by decide)), ⟨(m.upC 48 0 [52, 56] (by decide)), (m.upC 48 0 [56, 32] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 48 0 [56, 16] (by decide)), (m.upC 48 0 [32, 16] (by decide))⟩, ⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.upC 48 1 [49, 50] (by decide)), (m.upC 48 1 [49, 52] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [49, 32] (by decide)), (m.upC 48 1 [49, 16] (by decide))⟩, ⟨(m.upC 48 1 [50, 52] (by decide)), ⟨(m.upC 48 1 [50, 56] (by decide)), (m.upC 48 1 [50, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [50, 16] (by decide)), (m.upC 48 1 [52, 56] (by decide))⟩, ⟨(m.upC 48 1 [52, 32] (by decide)), ⟨(m.upC 48 1 [52, 16] (by decide)), (m.upC 48 1 [56, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [56, 16] (by decide)), ⟨(m.upC 48 1 [32, 16] (by decide)), (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩, ⟨(m.sepC 49 (by decide)), ⟨(m.upC 49 0 [48, 51, 53] (by decide)), (m.upC 49 0 [48, 51, 57] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 49 0 [48, 51, 33] (by decide)), (m.upC 49 0 [48, 51, 17] (by decide))⟩, ⟨(m.upC 49 0 [48, 53, 57] (by decide)), ⟨(m.upC 49 0 [48, 57, 17] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 51, 53] (by decide)), (m.upC 49 1 [48, 51, 57] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 33] (by decide)), ⟨(m.upC 49 1 [48, 51, 17] (by decide)), (m.upC 49 1 [48, 53, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [48, 53, 33] (by decide)), (m.upC 49 1 [48, 53, 17] (by decide))⟩, ⟨(m.upC 49 1 [48, 57, 33] (by decide)), ⟨(m.upC 49 1 [48, 33, 17] (by decide)), (m.sepC 50 (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [51, 48, 54] (by decide)), ⟨(m.upC 50 0 [51, 48, 58] (by decide)), (m.upC 50 0 [51, 48, 34] (by decide))⟩⟩, ⟨(m.upC 50 0 [51, 48, 18] (by decide)), ⟨(m.upC 50 0 [48, 58, 34] (by decide)), (m.upC 50 0 [48, 58, 18] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 50 0 [48, 34, 18] (by decide)), (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 54] (by decide)), ⟨(m.upC 50 1 [51, 48, 58] (by decide)), (m.upC 50 1 [51, 48, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [48, 54, 58] (by decide)), (m.upC 50 1 [48, 54, 34] (by decide))⟩, ⟨(m.upC 50 1 [48, 54, 18] (by decide)), ⟨(m.upC 50 1 [48, 58, 34] (by decide)), (m.upC 50 1 [48, 58, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 1 [48, 34, 18] (by decide)), (m.sepC 51 (by decide))⟩, ⟨(m.upC 51 0 [50, 59, 35] (by decide)), ⟨(m.upC 51 0 [50, 59, 19] (by decide)), (m.upC 51 0 [50, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)), ⟨(m.upC 51 0 [49, 59, 19] (by decide)), (m.upC 51 0 [49, 35, 19] (by decide))⟩⟩, ⟨(m.upC 51 0 [59, 35, 19] (by decide)), ⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)), (m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 51 1 [50, 55, 35] (by decide)), (m.upC 51 1 [50, 55, 19] (by decide))⟩, ⟨(m.upC 51 1 [50, 35, 19] (by decide)), ⟨(m.upC 51 1 [49, 55, 59] (by decide)), (m.upC 51 1 [49, 55, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)), ⟨(m.upC 51 1 [49, 35, 19] (by decide)), (m.upC 51 1 [55, 59, 19] (by decide))⟩⟩, ⟨(m.upC 51 1 [55, 35, 19] (by decide)), ⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)), (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 52 (by decide)), (m.upC 52 0 [53, 48, 60] (by decide))⟩, ⟨(m.upC 52 0 [54, 48, 60] (by decide)), ⟨(m.upC 52 0 [48, 60, 36] (by decide)), (m.upC 52 0 [48, 60, 20] (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 1 [53, 48, 60] (by decide)), ⟨(m.upC 52 1 [54, 48, 60] (by decide)), (m.sepC 53 (by decide))⟩⟩, ⟨(m.upC 53 0 [49, 61, 37] (by decide)), ⟨(m.upC 53 0 [49, 37, 21] (by decide)), (m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩, ⟨(m.upC 53 1 [55, 49, 21] (by decide)), ⟨(m.upC 53 1 [55, 61, 21] (by decide)), (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 54 (by decide)), (m.upC 54 0 [50, 62, 38] (by decide))⟩, ⟨(m.upC 54 0 [50, 38, 22] (by decide)), ⟨(m.upC 54 0 [62, 38, 22] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)), (m.upC 54 1 [55, 50, 62] (by decide))⟩, ⟨(m.upC 54 1 [55, 50, 38] (by decide)), ⟨(m.upC 54 1 [55, 50, 22] (by decide)), (m.upC 54 1 [55, 62, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)), ⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), (m.upC 55 1 [54, 53, 51] (by decide))⟩⟩, ⟨(m.upC 55 1 [54, 51, 39] (by decide)), ⟨(m.upC 55 1 [53, 51, 39] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩, ⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), ⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.sepC 56 (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 0 [57, 60, 48] (by decide)), (m.upC 56 0 [58, 60, 48] (by decide))⟩, ⟨(m.upC 56 0 [60, 48, 40] (by decide)), ⟨(m.upC 56 0 [60, 48, 24] (by decide)), (m.upC 56 1 [57, 60, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 56 1 [58, 60, 48] (by decide)), (m.upC 56 1 [60, 48, 24] (by decide))⟩, ⟨(m.sepC 57 (by decide)), ⟨(m.upC 57 0 [59, 61, 49] (by decide)), (m.upC 57 0 [59, 61, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 0 [59, 61, 25] (by decide)), ⟨(m.upC 57 0 [59, 49, 41] (by decide)), (m.upC 57 0 [59, 49, 25] (by decide))⟩⟩, ⟨(m.upC 57 0 [59, 41, 25] (by decide)), ⟨(m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)), (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)), (m.sepC 58 (by decide))⟩, ⟨(m.upC 58 0 [59, 62, 50] (by decide)), ⟨(m.upC 58 0 [59, 62, 42] (by decide)), (m.upC 58 0 [59, 62, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 0 [59, 50, 42] (by decide)), (m.upC 58 0 [59, 50, 26] (by decide))⟩, ⟨(m.upC 58 0 [59, 42, 26] (by decide)), ⟨(m.upC 58 0 [50, 42, 26] (by decide)), (m.upC 58 1 [62, 50, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)), (m.sepC 59 (by decide))⟩, ⟨(m.upC 59 0 [58, 57, 51] (by decide)), ⟨(m.upC 59 0 [57, 51, 27] (by decide)), (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), ⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩, ⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), (m.pinC 60 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pinC 60 1 (by decide)), (m.upC 60 0 [61, 62] (by decide))⟩, ⟨(m.upC 60 0 [61, 56] (by decide)), ⟨(m.upC 60 0 [61, 52] (by decide)), (m.upC 60 0 [61, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [61, 28] (by decide)), (m.upC 60 0 [62, 56] (by decide))⟩, ⟨(m.upC 60 0 [62, 44] (by decide)), ⟨(m.upC 60 0 [56, 52] (by decide)), (m.upC 60 0 [56, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [56, 28] (by decide)), (m.upC 60 0 [52, 44] (by decide))⟩, ⟨(m.upC 60 0 [52, 28] (by decide)), ⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), (m.upC 60 1 [61, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [61, 56] (by decide)), ⟨(m.upC 60 1 [61, 52] (by decide)), (m.upC 60 1 [61, 44] (by decide))⟩⟩, ⟨(m.upC 60 1 [61, 28] (by decide)), ⟨(m.upC 60 1 [62, 28] (by decide)), (m.upC 60 1 [56, 44] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 60 1 [56, 28] (by decide)), (m.upC 60 1 [52, 44] (by decide))⟩, ⟨(m.upC 60 1 [52, 28] (by decide)), ⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), (m.sepC 61 (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 0 [60, 63, 45] (by decide)), (m.upC 61 0 [60, 57, 53] (by decide))⟩, ⟨(m.upC 61 0 [60, 57, 45] (by decide)), ⟨(m.upC 61 0 [60, 57, 29] (by decide)), (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 61 1 [60, 57, 53] (by decide)), (m.upC 61 1 [60, 57, 45] (by decide))⟩, ⟨(m.upC 61 1 [60, 53, 45] (by decide)), ⟨(m.upC 61 1 [60, 53, 29] (by decide)), (m.upC 61 1 [60, 45, 29] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), ⟨(m.sepC 62 (by decide)), (m.upC 62 0 [63, 60, 54] (by decide))⟩⟩, ⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)), ⟨(m.upC 62 1 [60, 58, 54] (by decide)), (m.upC 62 1 [60, 54, 46] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 62 1 [60, 54, 30] (by decide)), (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩, ⟨(m.upC 63 0 [62, 59, 31] (by decide)), ⟨(m.upC 63 0 [61, 59, 31] (by decide)), (m.upC 63 1 [62, 55, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [62, 47, 31] (by decide)), (m.upC 63 1 [61, 55, 31] (by decide))⟩, ⟨(m.upC 63 1 [61, 47, 31] (by decide)), ⟨(m.upC 63 1 [59, 47, 31] (by decide)), (m.upC 63 1 [55, 47, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.conC 0 (by decide)), (m.conC 1 (by decide))⟩, ⟨(m.conC 2 (by decide)), ⟨(m.conC 3 (by decide)), (m.conC 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 1 0 0 (by decide)), ⟨(m.bitC 1 0 1 (by decide)), (m.bitC 1 0 3 (by decide))⟩⟩, ⟨(m.bitC 6 0 0 (by decide)), ⟨(m.bitC 6 0 1 (by decide)), (m.bitC 10 0 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 11 0 0 (by decide)), (m.bitC 11 0 1 (by decide))⟩, ⟨(m.bitC 11 0 2 (by decide)), ⟨(m.bitC 11 0 3 (by decide)), (m.bitC 11 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 0 0 (by decide)), (m.bitC 12 0 1 (by decide))⟩, ⟨(m.bitC 12 0 2 (by decide)), ⟨(m.bitC 12 0 3 (by decide)), (m.bitC 12 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 13 0 0 (by decide)), (m.bitC 13 0 1 (by decide))⟩, ⟨(m.bitC 13 0 2 (by decide)), ⟨(m.bitC 13 0 3 (by decide)), (m.bitC 14 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 14 0 2 (by decide)), ⟨(m.bitC 18 0 0 (by decide)), (m.bitC 18 0 1 (by decide))⟩⟩, ⟨(m.bitC 18 0 3 (by decide)), ⟨(m.bitC 19 0 0 (by decide)), (m.bitC 19 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 19 0 2 (by decide)), (m.bitC 19 0 3 (by decide))⟩, ⟨(m.bitC 19 0 4 (by decide)), ⟨(m.bitC 20 0 0 (by decide)), (m.bitC 20 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 0 3 (by decide)), ⟨(m.bitC 21 0 0 (by decide)), (m.bitC 21 0 1 (by decide))⟩⟩, ⟨(m.bitC 21 0 2 (by decide)), ⟨(m.bitC 21 0 3 (by decide)), (m.bitC 21 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 22 0 0 (by decide)), (m.bitC 22 0 1 (by decide))⟩, ⟨(m.bitC 24 0 0 (by decide)), ⟨(m.bitC 24 0 1 (by decide)), (m.bitC 24 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 24 0 3 (by decide)), ⟨(m.bitC 24 0 4 (by decide)), (m.bitC 25 0 0 (by decide))⟩⟩, ⟨(m.bitC 25 0 1 (by decide)), ⟨(m.bitC 25 0 2 (by decide)), (m.bitC 25 0 3 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 25 0 4 (by decide)), (m.bitC 26 0 0 (by decide))⟩, ⟨(m.bitC 26 0 1 (by decide)), ⟨(m.bitC 26 0 4 (by decide)), (m.bitC 31 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 34 0 0 (by decide)), (m.bitC 35 0 0 (by decide))⟩, ⟨(m.bitC 35 0 1 (by decide)), ⟨(m.bitC 35 0 2 (by decide)), (m.bitC 35 0 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 35 0 4 (by decide)), (m.bitC 36 0 0 (by decide))⟩, ⟨(m.bitC 36 0 2 (by decide)), ⟨(m.bitC 36 0 3 (by decide)), (m.bitC 37 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 37 0 1 (by decide)), ⟨(m.bitC 37 0 3 (by decide)), (m.bitC 37 0 4 (by decide))⟩⟩, ⟨(m.bitC 38 0 0 (by decide)), ⟨(m.bitC 38 0 1 (by decide)), (m.bitC 39 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 39 0 1 (by decide)), (m.bitC 39 0 2 (by decide))⟩, ⟨(m.bitC 40 0 0 (by decide)), ⟨(m.bitC 40 0 1 (by decide)), (m.bitC 40 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 0 3 (by decide)), (m.bitC 40 0 4 (by decide))⟩, ⟨(m.bitC 41 0 0 (by decide)), ⟨(m.bitC 41 0 1 (by decide)), (m.bitC 41 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 41 0 4 (by decide)), (m.bitC 42 0 0 (by decide))⟩, ⟨(m.bitC 42 0 1 (by decide)), ⟨(m.bitC 42 0 2 (by decide)), (m.bitC 42 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 42 0 4 (by decide)), ⟨(m.bitC 45 0 0 (by decide)), (m.bitC 45 0 1 (by decide))⟩⟩, ⟨(m.bitC 45 0 3 (by decide)), ⟨(m.bitC 48 0 0 (by decide)), (m.bitC 48 0 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 48 0 2 (by decide)), (m.bitC 48 0 3 (by decide))⟩, ⟨(m.bitC 49 0 0 (by decide)), ⟨(m.bitC 49 0 1 (by decide)), (m.bitC 50 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 51 0 0 (by decide)), (m.bitC 51 0 1 (by decide))⟩, ⟨(m.bitC 51 0 3 (by decide)), ⟨(m.bitC 53 0 0 (by decide)), (m.bitC 53 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 54 0 0 (by decide)), (m.bitC 57 0 0 (by decide))⟩, ⟨(m.bitC 57 0 1 (by decide)), ⟨(m.bitC 59 0 0 (by decide)), (m.bitC 59 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 59 0 3 (by decide)), ⟨(m.bitC 59 0 4 (by decide)), (m.bitC 60 0 0 (by decide))⟩⟩, ⟨(m.bitC 60 0 1 (by decide)), ⟨(m.bitC 60 0 2 (by decide)), (m.bitC 60 0 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 61 0 0 (by decide)), (m.bitC 61 0 1 (by decide))⟩, ⟨(m.bitC 61 0 2 (by decide)), ⟨(m.bitC 62 0 0 (by decide)), (m.bitC 62 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 1 0 (by decide)), ⟨(m.conC 6 (by decide)), (m.bitC 0 1 1 (by decide))⟩⟩, ⟨(m.conC 7 (by decide)), ⟨(m.bitC 0 1 2 (by decide)), (m.conC 8 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.conC 9 (by decide)), (m.bitC 0 1 4 (by decide))⟩, ⟨(m.conC 10 (by decide)), ⟨(m.bitC 3 1 0 (by decide)), (m.bitC 3 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 3 1 2 (by decide)), ⟨(m.bitC 5 1 0 (by decide)), (m.bitC 5 1 1 (by decide))⟩⟩, ⟨(m.bitC 5 1 3 (by decide)), ⟨(m.bitC 6 1 0 (by decide)), (m.bitC 6 1 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 9 1 0 (by decide)), (m.bitC 9 1 1 (by decide))⟩, ⟨(m.bitC 11 1 0 (by decide)), ⟨(m.bitC 11 1 1 (by decide)), (m.bitC 11 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 1 3 (by decide)), (m.bitC 17 1 0 (by decide))⟩, ⟨(m.bitC 17 1 1 (by decide)), ⟨(m.bitC 18 1 0 (by decide)), (m.bitC 18 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 18 1 4 (by decide)), (m.bitC 19 1 0 (by decide))⟩, ⟨(m.bitC 19 1 1 (by decide)), ⟨(m.bitC 19 1 2 (by decide)), (m.bitC 19 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 1 4 (by decide)), ⟨(m.bitC 20 1 0 (by decide)), (m.bitC 20 1 2 (by decide))⟩⟩, ⟨(m.bitC 21 1 0 (by decide)), ⟨(m.bitC 21 1 1 (by decide)), (m.bitC 24 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 25 1 0 (by decide)), (m.bitC 25 1 1 (by decide))⟩, ⟨(m.bitC 26 1 0 (by decide)), ⟨(m.bitC 26 1 1 (by decide)), (m.bitC 27 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 29 1 0 (by decide)), (m.bitC 29 1 1 (by decide))⟩, ⟨(m.bitC 31 1 0 (by decide)), ⟨(m.bitC 31 1 1 (by decide)), (m.bitC 31 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 31 1 3 (by decide)), (m.bitC 31 1 4 (by decide))⟩, ⟨(m.bitC 33 1 0 (by decide)), ⟨(m.bitC 33 1 1 (by decide)), (m.bitC 34 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 34 1 1 (by decide)), ⟨(m.bitC 34 1 4 (by decide)), (m.bitC 35 1 0 (by decide))⟩⟩, ⟨(m.bitC 35 1 1 (by decide)), ⟨(m.bitC 35 1 2 (by decide)), (m.bitC 35 1 3 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 35 1 4 (by decide)), (m.bitC 36 1 0 (by decide))⟩, ⟨(m.bitC 38 1 0 (by decide)), ⟨(m.bitC 40 1 0 (by decide)), (m.bitC 41 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 41 1 1 (by decide)), (m.bitC 43 1 0 (by decide))⟩, ⟨(m.bitC 43 1 2 (by decide)), ⟨(m.bitC 43 1 3 (by decide)), (m.bitC 45 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 45 1 1 (by decide)), (m.bitC 45 1 3 (by decide))⟩, ⟨(m.bitC 47 1 0 (by decide)), ⟨(m.bitC 47 1 1 (by decide)), (m.bitC 47 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 47 1 3 (by decide)), ⟨(m.bitC 47 1 4 (by decide)), (m.bitC 48 1 0 (by decide))⟩⟩, ⟨(m.bitC 48 1 1 (by decide)), ⟨(m.bitC 48 1 2 (by decide)), (m.bitC 48 1 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 51 1 0 (by decide)), (m.bitC 51 1 2 (by decide))⟩, ⟨(m.bitC 53 1 0 (by decide)), ⟨(m.bitC 53 1 1 (by decide)), (m.bitC 53 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 54 1 0 (by decide)), ⟨(m.bitC 54 1 1 (by decide)), (m.bitC 55 1 0 (by decide))⟩⟩, ⟨(m.bitC 55 1 1 (by decide)), ⟨(m.bitC 55 1 2 (by decide)), (m.bitC 55 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 57 1 0 (by decide)), (m.bitC 57 1 1 (by decide))⟩, ⟨(m.bitC 57 1 2 (by decide)), ⟨(m.bitC 58 1 0 (by decide)), (m.bitC 59 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 59 1 2 (by decide)), ⟨(m.bitC 59 1 3 (by decide)), (m.bitC 60 1 0 (by decide))⟩⟩, ⟨(m.bitC 60 1 2 (by decide)), ⟨(m.bitC 61 1 1 (by decide)), (m.bitC 62 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 62 1 1 (by decide)), (m.pairC 4 0 7 0 (by decide))⟩, ⟨(m.pairC 4 1 7 0 (by decide)), ⟨(m.pairC 4 0 8 1 (by decide)), (m.pairC 4 0 11 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 11 0 (by decide)), (m.pairC 4 0 16 0 (by decide))⟩, ⟨(m.pairC 4 0 16 1 (by decide)), ⟨(m.pairC 4 1 16 0 (by decide)), (m.pairC 4 1 16 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 19 0 (by decide)), (m.pairC 4 1 19 0 (by decide))⟩, ⟨(m.pairC 4 0 21 0 (by decide)), ⟨(m.pairC 4 0 22 0 (by decide)), (m.pairC 4 0 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 26 0 (by decide)), ⟨(m.pairC 4 0 28 0 (by decide)), (m.pairC 4 0 28 1 (by decide))⟩⟩, ⟨(m.pairC 4 1 28 0 (by decide)), ⟨(m.pairC 4 0 32 0 (by decide)), (m.pairC 4 0 32 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 1 32 0 (by decide)), (m.pairC 4 1 32 1 (by decide))⟩, ⟨(m.pairC 4 0 35 0 (by decide)), ⟨(m.pairC 4 0 38 0 (by decide)), (m.pairC 4 1 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 44 1 (by decide)), (m.pairC 4 1 44 0 (by decide))⟩, ⟨(m.pairC 4 0 47 0 (by decide)), ⟨(m.pairC 4 1 47 0 (by decide)), (m.pairC 4 0 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 52 1 (by decide)), (m.pairC 4 1 52 0 (by decide))⟩, ⟨(m.pairC 4 1 52 1 (by decide)), ⟨(m.pairC 4 0 55 0 (by decide)), (m.pairC 4 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 56 0 (by decide)), ⟨(m.pairC 4 0 56 1 (by decide)), (m.pairC 4 1 56 0 (by decide))⟩⟩, ⟨(m.pairC 4 1 56 1 (by decide)), ⟨(m.pairC 7 0 8 0 (by decide)), (m.pairC 7 0 8 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 7 0 11 0 (by decide)), (m.pairC 7 0 16 0 (by decide))⟩, ⟨(m.pairC 7 0 16 1 (by decide)), ⟨(m.pairC 7 0 19 0 (by decide)), (m.pairC 7 0 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 22 0 (by decide)), (m.pairC 7 0 25 0 (by decide))⟩, ⟨(m.pairC 7 0 26 0 (by decide)), ⟨(m.pairC 7 0 28 0 (by decide)), (m.pairC 7 0 28 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 32 0 (by decide)), (m.pairC 7 0 32 1 (by decide))⟩, ⟨(m.pairC 7 0 35 0 (by decide)), ⟨(m.pairC 7 0 38 0 (by decide)), (m.pairC 7 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 44 0 (by decide)), ⟨(m.pairC 7 0 44 1 (by decide)), (m.pairC 7 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 52 0 (by decide)), ⟨(m.pairC 7 0 52 1 (by decide)), (m.pairC 7 0 55 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 56 0 (by decide)), (m.pairC 7 0 56 1 (by decide))⟩, ⟨(m.pairC 8 0 11 0 (by decide)), ⟨(m.pairC 8 1 11 0 (by decide)), (m.pairC 8 0 16 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 16 1 (by decide)), ⟨(m.pairC 8 1 16 0 (by decide)), (m.pairC 8 1 16 1 (by decide))⟩⟩, ⟨(m.pairC 8 0 19 0 (by decide)), ⟨(m.pairC 8 1 19 0 (by decide)), (m.pairC 8 0 21 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 21 0 (by decide)), (m.pairC 8 0 22 0 (by decide))⟩, ⟨(m.pairC 8 1 22 0 (by decide)), ⟨(m.pairC 8 0 25 0 (by decide)), (m.pairC 8 1 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 26 0 (by decide)), ⟨(m.pairC 8 1 26 0 (by decide)), (m.pairC 8 0 28 1 (by decide))⟩⟩, ⟨(m.pairC 8 1 28 0 (by decide)), ⟨(m.pairC 8 1 28 1 (by decide)), (m.pairC 8 0 32 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 8 0 32 1 (by decide)), (m.pairC 8 1 32 0 (by decide))⟩, ⟨(m.pairC 8 1 32 1 (by decide)), ⟨(m.pairC 8 0 35 0 (by decide)), (m.pairC 8 1 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 38 0 (by decide)), (m.pairC 8 1 38 0 (by decide))⟩, ⟨(m.pairC 8 0 41 0 (by decide)), ⟨(m.pairC 8 1 41 0 (by decide)), (m.pairC 8 0 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 44 0 (by decide)), (m.pairC 8 1 44 1 (by decide))⟩, ⟨(m.pairC 8 0 47 0 (by decide)), ⟨(m.pairC 8 1 47 0 (by decide)), (m.pairC 8 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 52 1 (by decide)), ⟨(m.pairC 8 1 52 0 (by decide)), (m.pairC 8 1 52 1 (by decide))⟩⟩, ⟨(m.pairC 8 0 55 0 (by decide)), ⟨(m.pairC 8 1 55 0 (by decide)), (m.pairC 8 0 56 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 0 56 1 (by decide)), (m.pairC 8 1 56 0 (by decide))⟩, ⟨(m.pairC 8 1 56 1 (by decide)), ⟨(m.pairC 11 0 16 0 (by decide)), (m.pairC 11 0 16 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 19 0 (by decide)), (m.pairC 11 0 21 0 (by decide))⟩, ⟨(m.pairC 11 0 22 0 (by decide)), ⟨(m.pairC 11 0 25 0 (by decide)), (m.pairC 11 0 26 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 28 0 (by decide)), (m.pairC 11 0 28 1 (by decide))⟩, ⟨(m.pairC 11 0 32 0 (by decide)), ⟨(m.pairC 11 0 32 1 (by decide)), (m.pairC 11 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 38 0 (by decide)), ⟨(m.pairC 11 0 41 0 (by decide)), (m.pairC 11 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 44 1 (by decide)), ⟨(m.pairC 11 0 47 0 (by decide)), (m.pairC 11 0 52 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 11 0 52 1 (by decide)), (m.pairC 11 0 55 0 (by decide))⟩, ⟨(m.pairC 11 0 56 0 (by decide)), ⟨(m.pairC 11 0 56 1 (by decide)), (m.pairC 16 0 19 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 19 0 (by decide)), (m.pairC 16 0 21 0 (by decide))⟩, ⟨(m.pairC 16 1 21 0 (by decide)), ⟨(m.pairC 16 0 22 0 (by decide)), (m.pairC 16 1 22 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 25 0 (by decide)), (m.pairC 16 1 25 0 (by decide))⟩, ⟨(m.pairC 16 0 26 0 (by decide)), ⟨(m.pairC 16 1 26 0 (by decide)), (m.pairC 16 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 28 1 (by decide)), ⟨(m.pairC 16 1 28 0 (by decide)), (m.pairC 16 1 28 1 (by decide))⟩⟩, ⟨(m.pairC 16 0 32 1 (by decide)), ⟨(m.pairC 16 1 32 0 (by decide)), (m.pairC 16 0 35 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 1 35 0 (by decide)), (m.pairC 16 0 38 0 (by decide))⟩, ⟨(m.pairC 16 1 38 0 (by decide)), ⟨(m.pairC 16 0 41 0 (by decide)), (m.pairC 16 1 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 44 0 (by decide)), ⟨(m.pairC 16 0 44 1 (by decide)), (m.pairC 16 1 44 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 44 1 (by decide)), ⟨(m.pairC 16 0 47 0 (by decide)), (m.pairC 16 1 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 52 0 (by decide)), (m.pairC 16 0 52 1 (by decide))⟩, ⟨(m.pairC 16 1 52 0 (by decide)), ⟨(m.pairC 16 1 52 1 (by decide)), (m.pairC 16 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 55 0 (by decide)), ⟨(m.pairC 16 0 56 0 (by decide)), (m.pairC 16 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 16 1 56 0 (by decide)), ⟨(m.pairC 16 1 56 1 (by decide)), (m.pairC 19 0 21 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 19 0 22 0 (by decide)), (m.pairC 19 0 25 0 (by decide))⟩, ⟨(m.pairC 19 0 26 0 (by decide)), ⟨(m.pairC 19 0 28 0 (by decide)), (m.pairC 19 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 32 0 (by decide)), (m.pairC 19 0 32 1 (by decide))⟩, ⟨(m.pairC 19 0 35 0 (by decide)), ⟨(m.pairC 19 0 38 0 (by decide)), (m.pairC 19 0 41 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 44 0 (by decide)), (m.pairC 19 0 44 1 (by decide))⟩, ⟨(m.pairC 19 0 47 0 (by decide)), ⟨(m.pairC 19 0 52 0 (by decide)), (m.pairC 19 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 55 0 (by decide)), ⟨(m.pairC 19 0 56 0 (by decide)), (m.pairC 19 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 21 0 26 0 (by decide)), ⟨(m.pairC 21 0 28 0 (by decide)), (m.pairC 21 0 32 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 21 0 32 1 (by decide)), (m.pairC 21 0 35 0 (by decide))⟩, ⟨(m.pairC 21 0 38 0 (by decide)), ⟨(m.pairC 21 0 41 0 (by decide)), (m.pairC 21 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 47 0 (by decide)), (m.pairC 21 0 52 0 (by decide))⟩, ⟨(m.pairC 21 0 55 0 (by decide)), ⟨(m.pairC 21 0 56 0 (by decide)), (m.pairC 21 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 22 0 25 0 (by decide)), (m.pairC 22 0 28 0 (by decide))⟩, ⟨(m.pairC 22 0 28 1 (by decide)), ⟨(m.pairC 22 0 32 1 (by decide)), (m.pairC 22 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 38 0 (by decide)), ⟨(m.pairC 22 0 41 0 (by decide)), (m.pairC 22 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 22 0 47 0 (by decide)), ⟨(m.pairC 22 0 55 0 (by decide)), (m.pairC 22 0 56 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 22 0 56 1 (by decide)), (m.pairC 25 0 26 0 (by decide))⟩, ⟨(m.pairC 25 0 28 0 (by decide)), ⟨(m.pairC 25 0 28 1 (by decide)), (m.pairC 25 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 32 1 (by decide)), (m.pairC 25 0 35 0 (by decide))⟩, ⟨(m.pairC 25 0 38 0 (by decide)), ⟨(m.pairC 25 0 41 0 (by decide)), (m.pairC 25 0 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 44 1 (by decide)), (m.pairC 25 0 47 0 (by decide))⟩, ⟨(m.pairC 25 0 52 0 (by decide)), ⟨(m.pairC 25 0 52 1 (by decide)), (m.pairC 25 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 56 0 (by decide)), ⟨(m.pairC 25 0 56 1 (by decide)), (m.pairC 26 0 28 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 28 1 (by decide)), ⟨(m.pairC 26 0 32 0 (by decide)), (m.pairC 26 0 32 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 26 0 35 0 (by decide)), (m.pairC 26 0 38 0 (by decide))⟩, ⟨(m.pairC 26 0 41 0 (by decide)), ⟨(m.pairC 26 0 44 0 (by decide)), (m.pairC 26 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 47 0 (by decide)), ⟨(m.pairC 26 0 52 0 (by decide)), (m.pairC 26 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 56 0 (by decide)), ⟨(m.pairC 26 0 56 1 (by decide)), (m.pairC 28 0 32 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 0 32 1 (by decide)), (m.pairC 28 1 32 0 (by decide))⟩, ⟨(m.pairC 28 1 32 1 (by decide)), ⟨(m.pairC 28 0 35 0 (by decide)), (m.pairC 28 1 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 38 0 (by decide)), ⟨(m.pairC 28 1 38 0 (by decide)), (m.pairC 28 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 28 0 44 1 (by decide)), ⟨(m.pairC 28 1 44 0 (by decide)), (m.pairC 28 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 28 1 47 0 (by decide)), (m.pairC 28 0 52 0 (by decide))⟩, ⟨(m.pairC 28 0 52 1 (by decide)), ⟨(m.pairC 28 1 52 0 (by decide)), (m.pairC 28 1 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 55 0 (by decide)), (m.pairC 28 1 55 0 (by decide))⟩, ⟨(m.pairC 28 0 56 0 (by decide)), ⟨(m.pairC 28 0 56 1 (by decide)), (m.pairC 28 1 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 1 56 1 (by decide)), (m.pairC 32 0 35 0 (by decide))⟩, ⟨(m.pairC 32 1 35 0 (by decide)), ⟨(m.pairC 32 0 38 0 (by decide)), (m.pairC 32 1 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 41 0 (by decide)), ⟨(m.pairC 32 1 41 0 (by decide)), (m.pairC 32 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 32 0 44 1 (by decide)), ⟨(m.pairC 32 1 44 0 (by decide)), (m.pairC 32 1 44 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 0 47 0 (by decide)), (m.pairC 32 1 47 0 (by decide))⟩, ⟨(m.pairC 32 0 52 0 (by decide)), ⟨(m.pairC 32 0 52 1 (by decide)), (m.pairC 32 1 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 52 1 (by decide)), (m.pairC 32 0 55 0 (by decide))⟩, ⟨(m.pairC 32 1 55 0 (by decide)), ⟨(m.pairC 32 0 56 0 (by decide)), (m.pairC 32 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 1 56 0 (by decide)), (m.pairC 32 1 56 1 (by decide))⟩, ⟨(m.pairC 35 0 38 0 (by decide)), ⟨(m.pairC 35 0 41 0 (by decide)), (m.pairC 35 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 44 1 (by decide)), ⟨(m.pairC 35 0 47 0 (by decide)), (m.pairC 35 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 35 0 52 1 (by decide)), ⟨(m.pairC 35 0 55 0 (by decide)), (m.pairC 35 0 56 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 35 0 56 1 (by decide)), (m.pairC 38 0 41 0 (by decide))⟩, ⟨(m.pairC 38 0 44 0 (by decide)), ⟨(m.pairC 38 0 44 1 (by decide)), (m.pairC 38 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 52 0 (by decide)), (m.pairC 38 0 52 1 (by decide))⟩, ⟨(m.pairC 38 0 55 0 (by decide)), ⟨(m.pairC 38 0 56 0 (by decide)), (m.pairC 38 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 41 0 44 0 (by decide)), (m.pairC 41 0 44 1 (by decide))⟩, ⟨(m.pairC 41 0 47 0 (by decide)), ⟨(m.pairC 41 0 52 0 (by decide)), (m.pairC 41 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 41 0 56 0 (by decide)), ⟨(m.pairC 41 0 56 1 (by decide)), (m.pairC 44 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 44 1 47 0 (by decide)), ⟨(m.pairC 44 0 52 0 (by decide)), (m.pairC 44 0 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 1 52 0 (by decide)), (m.pairC 44 1 52 1 (by decide))⟩, ⟨(m.pairC 44 0 55 0 (by decide)), ⟨(m.pairC 44 1 55 0 (by decide)), (m.pairC 44 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 0 56 1 (by decide)), ⟨(m.pairC 44 1 56 0 (by decide)), (m.pairC 44 1 56 1 (by decide))⟩⟩, ⟨(m.pairC 47 0 52 0 (by decide)), ⟨(m.pairC 47 0 52 1 (by decide)), (m.pairC 47 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 56 0 (by decide)), (m.pairC 47 0 56 1 (by decide))⟩, ⟨(m.pairC 52 0 55 0 (by decide)), ⟨(m.pairC 52 1 55 0 (by decide)), (m.pairC 52 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 1 56 0 (by decide)), ⟨(m.pairC 55 0 56 0 (by decide)), (m.pairC 55 0 56 1 (by decide))⟩⟩, ⟨extraU0, ⟨extraU1, extraU3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| neg 79 ||| neg 96 ||| pos 107)) (b2 : f 2 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = true) (b60 : f 60 = true) (b70 : f 70 = true) (b71 : f 71 = true) (b77 : f 77 = true) (b79 : f 79 = true) (b96 : f 96 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [5, 65, 77, 87, 121, 141, 143, 155, 159, 193, 214] := by
    by_contra hno
    have : (neg 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| neg 79 ||| neg 96 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 5/2=2 by decide, show 5%2=1 by decide] at ek; simp [b2] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 141/2=70 by decide, show 141%2=1 by decide] at ek; simp [b70] at ek
  · rw [show 143/2=71 by decide, show 143%2=1 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 159/2=79 by decide, show 159%2=1 by decide] at ek; simp [b79] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have extraU0 : Valid (assign p) (neg 56) := by
    apply CertH5.negOk
    rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (assign p) (neg 48) := by
    apply CertH5.negOk
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (assign p) (pos 38) := by
    apply CertH5.posOk
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (assign p) (neg 8) := by
    apply CertH5.negOk
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u3.mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := C5Leaf.last (assign p) (C5Leaf.link m extraU0 extraU1 extraU2 extraU3)
  have b2 : assign p 2 = true := by
    rw [show (2 : Nat) = CertH5.slot 1 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (1, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 1 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : assign p 43 = true := by
    rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b70 : assign p 70 = true := by
    rw [show (70 : Nat) = CertH5.slot 5 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (5, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 5 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b71 : assign p 71 = true := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (6, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 6 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b79 : assign p 79 = true := by
    rw [show (79 : Nat) = CertH5.slot 14 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (14, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 14 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : assign p 107 = false := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (assign p) result b2 b32 b38 b43 b60 b70 b71 b77 b79 b96 b107
