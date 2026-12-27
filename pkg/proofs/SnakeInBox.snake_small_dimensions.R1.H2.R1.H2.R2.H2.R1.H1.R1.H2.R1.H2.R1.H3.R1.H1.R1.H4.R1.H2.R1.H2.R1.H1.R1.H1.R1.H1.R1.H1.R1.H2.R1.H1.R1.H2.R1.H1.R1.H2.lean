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
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.split (h : Sheet p k w d) (f : Nat → Bool) :
    w.countP f + (emptyCols w).countP f = cube.countP f := by
  have a := partition cube w f
  have eq : (cube.filter w.contains).countP f = w.countP f := by
    apply Nat.le_antisymm (C5FormatShared.subsetCount cube w f List.nodup_range)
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
    Nat.le_trans (C5FormatShared.subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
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
    Nat.le_trans (C5FormatShared.subsetCount _ _ _ (by decide)) (h.degree 31 hp0)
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


namespace C5Leaf
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147)))))) (.fork (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 13087334531) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 20342374440963) (leaf 37934560485379))))) (.fork (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (.fork (leaf 90719172731011) (leaf 90719709601923))) (.fork (leaf 108311895646339) (.fork (leaf 1105927) (leaf 12645390409731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 1122313)))) (.fork (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247))) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245)))))) (.fork (.fork (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (.fork (leaf 118482109776547054372307076) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 1155085) (.fork (leaf 42332338626565) (leaf 42333143965709)))) (.fork (.fork (leaf 42334217707533) (.fork (leaf 95118293049477) (leaf 119691183116071077963448452))) (.fork (leaf 119691183188128672001376388) (.fork (leaf 1171471) (leaf 17043571204103)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 43431850270727) (leaf 43432789811215)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 96217938911367) (leaf 113811198697607)))) (.fork (.fork (leaf 113811198828687) (leaf 120295719821861886777966726)) (.fork (leaf 1187857) (.fork (leaf 18143082831885) (leaf 18143082831881))))) (.fork (.fork (.fork (leaf 18143082815497) (leaf 82208726765350394861289480)) (.fork (leaf 82209907356971112272592904) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)))) (.fork (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 1204243))) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 45631544647683)))))) (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (leaf 46731190542357)) (.fork (leaf 46730922074117) (.fork (leaf 83417800140907063963435012) (leaf 83418980840616371656237074))))) (.fork (.fork (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317)))) (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 122108149311589196837830788) (.fork (leaf 122109330011298504329281668) (leaf 1237015))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 30238247673863) (.fork (leaf 30238650327047) (leaf 84023517438318590189256710)))) (.fork (.fork (leaf 84023517546408279848181778) (leaf 84023517546404981246148614)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407))))) (.fork (.fork (.fork (leaf 118208171548823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486)))) (.fork (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 84626873552489231146975240))) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259))) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219))))) (.fork (.fork (.fork (leaf 2080595979) (leaf 3959676955)) (.fork (leaf 6107160603) (.fork (leaf 1812094987) (leaf 3959644179)))) (.fork (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819))) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10537361555) (leaf 12550643867)) (.fork (leaf 10671579283) (.fork (leaf 12550660251) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 1286173) (leaf 33537051025429)) (.fork (leaf 51129237069845) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805))) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))))) (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927)))) (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))))) (.fork (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (.fork (leaf 35736342749201) (leaf 35736342732817))) (.fork (leaf 35736342700049) (.fork (leaf 106113677910169) (leaf 123708011454623))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106113677893785) (leaf 123708011454621)) (.fork (leaf 123708011454617) (.fork (leaf 1335331) (leaf 21442960056323)))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 55528088969221) (leaf 55528357404677))) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413499013) (leaf 125905692565637)))))) (.fork (.fork (.fork (.fork (leaf 126945623585573977877397636) (leaf 1368103)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059360903) (leaf 127005875364007))) (.fork (leaf 127005338427527) (.fork (leaf 127550160291364786691915910) (leaf 31338833174565))))) (.fork (.fork (.fork (leaf 57727112241189) (leaf 57728185999397)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))) (.fork (leaf 1417261) (.fork (leaf 59927477723173) (leaf 90671650296583557193433100)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 130304812884139) (leaf 130303739125901)))) (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 131404458745999)) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033))) (.fork (leaf 35737416605713) (.fork (leaf 35737416572945) (leaf 106114751783085)))))) (.fork (.fork (.fork (.fork (leaf 132504104607919) (leaf 132504104607917)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 131177380490088539141456018) (leaf 103915996995733)) (.fork (leaf 134702859460787) (.fork (leaf 134702859460757) (leaf 131779851142528144019587220))))) (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 1499191)))) (.fork (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104730989123407757334) (leaf 105015642841239))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135801968418967) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))) (.fork (.fork (leaf 132386453901671256282153110) (leaf 1515577)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607))))) (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719513)))) (.fork (.fork (leaf 136902151184567) (.fork (leaf 106115288703129) (leaf 136902151184565))) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283)))))) (.fork (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))) (.fork (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))))) (.fork (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))) (.fork (leaf 1564735) (.fork (leaf 35738356211743) (leaf 69823350956087)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 4362592317) (leaf 4362592313))))) (.fork (.fork (.fork (leaf 4362592289) (leaf 8657575999)) (.fork (leaf 4362575929) (.fork (leaf 4362575905) (leaf 8657575997)))) (.fork (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993))) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))))) (.fork (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585)))) (.fork (.fork (leaf 12953559225) (leaf 12953559201)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433))))) (.fork (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55531042086981) (leaf 46734412128261)))) (.fork (.fork (leaf 55530505150469) (leaf 125908377182341)) (.fork (leaf 136617030286625992909299906) (.fork (leaf 136616439954784637960077444) (leaf 136617030250594996665729156))))) (.fork (.fork (.fork (leaf 1630279) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56629748359175) (leaf 56630151012359)))) (.fork (.fork (leaf 98531217821732469624815622) (.fork (leaf 98531217821735768159698950) (leaf 127008023109831))) (.fork (leaf 127008023044231) (.fork (leaf 137221566956385805480247430) (leaf 48933166964805)))))) (.fork (.fork (.fork (.fork (leaf 57729259987013) (leaf 57730333745223)) (.fork (leaf 48933166964745) (.fork (leaf 57730333745221) (leaf 48933166948361)))) (.fork (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768))) (.fork (leaf 99135754527527676485861384) (.fork (leaf 58829174317131) (leaf 99740291233317385788735498))))) (.fork (.fork (.fork (leaf 138430640403998419151503498) (leaf 1679437)) (.fork (leaf 51132458688581) (.fork (leaf 59928551710789) (leaf 42336231399437)))) (.fork (.fork (leaf 59929625469003) (.fork (leaf 51132458688525) (leaf 100344827939109294114947140))) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)) (.fork (leaf 1695823) (.fork (leaf 52232104534087) (leaf 61028197556295)))) (.fork (.fork (leaf 43435743043599) (leaf 52232104534031)) (.fork (leaf 52232104501263) (.fork (leaf 61028197523471) (leaf 100949364644900102929465414))))) (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 131406606508239)))) (.fork (.fork (leaf 131405532684431) (.fork (leaf 139639713815582235803861190) (leaf 139639713752531290929283214))) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815581685712470158) (leaf 1712209)))))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 44535388905489)) (.fork (leaf 132506252353743) (.fork (leaf 140243660158007591654981776) (leaf 140244250453817950360633488)))) (.fork (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 64327672078421))))) (.fork (.fork (.fork (leaf 51133264076821) (leaf 48933972254741)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 102762974726246480931749908) (.fork (leaf 121510330785941) (leaf 134704470319253))) (.fork (leaf 134705007206549) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 141453323896930263274913940) (.fork (leaf 122609976631447) (leaf 135804653068439)))) (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))))) (.fork (.fork (.fork (leaf 1777753) (leaf 66526426865737)) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385)))) (.fork (.fork (leaf 103971162662587912732344344) (.fork (leaf 103972048137830297584173080) (leaf 103972048137830297584074776))) (.fork (leaf 123709622509781) (.fork (leaf 136904298930391) (leaf 123709622509721)))))) (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 136904298930389)) (.fork (leaf 123709622493337) (.fork (leaf 136904298930329) (leaf 1794139)))) (.fork (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811))) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))))) (.fork (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 51132995575837)))) (.fork (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726983196) (leaf 139103322218709))) (.fork (leaf 123709890928797) (.fork (leaf 139103322218653) (leaf 143871470688569400049107100))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 69825364353055)) (.fork (leaf 105785658228184424664186910) (.fork (leaf 123710025162959) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (leaf 140202833862863)) (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 144476007394360208863641758))))) (.fork (.fork (.fork (leaf 123710025212113) (leaf 123710025179345)) (.fork (leaf 123710025179297) (.fork (leaf 123710025113761) (leaf 123709890961569)))) (.fork (.fork (leaf 123709890896033) (.fork (leaf 123709622460577) (leaf 145080544100153216969933008))) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)))))) (.fork (.fork (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851)))) (.fork (.fork (leaf 6778806339) (leaf 7181492323)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 7181459523))))) (.fork (.fork (.fork (leaf 7181459491) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 15369789635))) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 15504007363))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15504007331) (leaf 16309379299)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 15235309731)))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581))))) (.fork (.fork (.fork (leaf 57731139264549) (leaf 64328745918563)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093)))))) (.fork (.fork (.fork (.fork (leaf 130307497681061) (leaf 134705544192165)) (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455)))) (.fork (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311))) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639))))) (.fork (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)))) (.fork (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))) (.fork (.fork (leaf 66527500755017) (leaf 66527500754985)) (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601))))) (.fork (.fork (.fork (leaf 57731139051561) (leaf 66527500509225)) (.fork (leaf 136905372803303) (.fork (leaf 136905372803301) (leaf 147497805479605312215908520)))) (.fork (.fork (leaf 147498100627510491568734376) (.fork (leaf 1925227) (leaf 67627280851043))) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723)))))) (.fork (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68726792429645)))) (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 110016824881924623630630956) (.fork (leaf 139104396091621) (leaf 132507057823917))))) (.fork (.fork (.fork (leaf 139104396091565) (leaf 148707174039094307952623788)) (.fork (leaf 1957999) (.fork (leaf 69826438291535) (leaf 110621361578709332567834670)))) (.fork (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031))) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143362735) (leaf 140203773255855)) (.fork (leaf 132507192107241) (.fork (leaf 132507192107217) (leaf 132507192074449)))) (.fork (.fork (leaf 132507192074417) (leaf 132507057856721)) (.fork (leaf 141303419347153) (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720))))) (.fork (.fork (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)) (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643))) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 2007157)))))) (.fork (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 66528306045013) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)))) (.fork (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525))))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 151125025727869210456785108)) (.fork (leaf 151125025727869210456654004) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)))) (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511223))) (.fork (leaf 66528440279095) (.fork (leaf 113039213253971786519593046) (leaf 113039213249465437307715638))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (leaf 140204310323415)) (.fork (leaf 140204310323383) (.fork (leaf 140204310192311) (leaf 151729562424653919393988822))))) (.fork (.fork (.fork (leaf 151729562424653919393988790) (leaf 151729562420147570182111414)) (.fork (leaf 2039929) (.fork (leaf 66528440393833) (leaf 70926621139033)))) (.fork (.fork (leaf 66528440164409) (.fork (leaf 66528305946681) (leaf 113643749955258445950943288))) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))))) (.fork (.fork (.fork (.fork (leaf 136905775554793) (leaf 152334099125940578825207992)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615731) (.fork (leaf 8389615723) (leaf 8389615707))))) (.fork (.fork (.fork (leaf 8389615675) (leaf 8523833459)) (.fork (leaf 8523833451) (.fork (leaf 8523833435) (leaf 8523833403)))) (.fork (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411))) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599027) (.fork (leaf 16980599019) (leaf 16980599003)))) (.fork (.fork (leaf 16980598971) (leaf 17114816755)) (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707))))) (.fork (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084797)))) (.fork (.fork (leaf 68727732019293) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757)))))) (.fork (.fork (.fork (.fork (leaf 139105067180253) (leaf 139105067180221)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 70927023825007) (.fork (leaf 70927023824991) (leaf 69827243729007))) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455))))) (.fork (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023808577)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 116061638510497148659695712)) (.fork (leaf 141304358904001) (.fork (leaf 141304358772929) (leaf 141304224686273)))) (.fork (.fork (leaf 141304224555201) (leaf 141303956250817)) (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 4210947))))) (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717)))))) (.fork (.fork (.fork (.fork (leaf 4210951) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967))))) (.fork (.fork (.fork (leaf 4260119) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137))))) (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683)))))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4211007)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4325697) (leaf 4211015))) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169))))) (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4243787)))) (.fork (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405))) (.fork (leaf 4243789) (.fork (leaf 4211023) (leaf 4260175))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211027) (leaf 4276563)) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4227417) (leaf 4260185)) (.fork (leaf 4276569) (.fork (leaf 4227421) (leaf 4243805))))) (.fork (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4211047))) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055)))))) (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 4243829)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449)))) (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4292987))))) (.fork (.fork (.fork (leaf 4358523) (leaf 4243837)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4227457)))) (.fork (.fork (leaf 4325761) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424073)))) (.fork (.fork (leaf 4473225) (leaf 4424077)) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4407695))))) (.fork (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237)))) (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239))) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))))) (.fork (.fork (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))) (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863))))) (.fork (.fork (.fork (leaf 4489631) (leaf 4522399)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4407723))) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))) (.fork (.fork (leaf 4506031) (leaf 4555183)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419))))) (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4473271) (.fork (leaf 4440509) (leaf 4424129))) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))))) (.fork (.fork (.fork (.fork (leaf 4555201) (leaf 4424133)) (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4407755) (leaf 4440523)) (.fork (leaf 4506059) (.fork (leaf 4407759) (leaf 4456911))))) (.fork (.fork (.fork (leaf 4538831) (leaf 4489681)) (.fork (leaf 4506065) (.fork (leaf 4407763) (leaf 4473299)))) (.fork (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473303) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4407775)))) (.fork (.fork (leaf 4456927) (leaf 4489695)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))) (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4440549))) (.fork (leaf 4473317) (.fork (leaf 4407783) (leaf 4473319)))))) (.fork (.fork (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709)))) (.fork (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))) (.fork (leaf 4506097) (.fork (leaf 4424181) (leaf 4473333))))) (.fork (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (.fork (leaf 4555257) (leaf 4407803))) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807)))) (.fork (.fork (leaf 4456959) (leaf 4489727)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))))) (.fork (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))) (.fork (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 12080021515))) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))))) (.fork (.fork (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))) (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560))))) (.fork (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419)))) (.fork (.fork (leaf 14362435670) (.fork (leaf 745483) (leaf 1794059))) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 15033171979))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033524320) (leaf 876555)) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259)))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))))) (.fork (.fork (.fork (leaf 1990795) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11543928876)))))) (.fork (.fork (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 12214255635) (.fork (leaf 483347) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))) (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14227767315)))) (.fork (.fork (leaf 14228283476) (.fork (leaf 14362001427) (leaf 14362501206))) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))) (.fork (.fork (leaf 1925267) (leaf 16107044883)) (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675))))) (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (.fork (leaf 10201030680) (leaf 12550602776))) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))))) (.fork (.fork (.fork (.fork (leaf 113259898847256) (leaf 116558433779736)) (.fork (leaf 117657945423896) (.fork (leaf 10201292824) (leaf 14698086424)))) (.fork (.fork (leaf 123155503644696) (leaf 10201423896)) (.fork (leaf 15771828248) (.fork (leaf 131951596797976) (leaf 10201489432))))) (.fork (.fork (.fork (leaf 16308699160) (leaf 136349643374616)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 745507))))) (.fork (.fork (.fork (leaf 1794083) (leaf 1335387)) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928)))) (.fork (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 1990691)))))) (.fork (.fork (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 98967589650476)))) (.fork (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 113261241024556))))) (.fork (.fork (.fork (leaf 11543470124) (leaf 14698250284)) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108)))) (.fork (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 136350985551916))) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 113261777895476) (.fork (leaf 117659824472116) (leaf 12080341044)))) (.fork (.fork (leaf 14698315828) (leaf 123157382692916)) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196))))) (.fork (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 12214558774)))))) (.fork (.fork (.fork (.fork (leaf 14698332214) (leaf 123157516910646)) (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 131953610063926)))) (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499))))) (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13825065019)))) (.fork (.fork (leaf 13825957966) (.fork (leaf 14227767355) (leaf 14228611156))) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531995) (leaf 15033172027)) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179)))) (.fork (.fork (leaf 1532011) (leaf 1925307)) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139))))) (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))) (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13825065027))) (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14228676692)))))) (.fork (.fork (.fork (.fork (leaf 14362001475) (leaf 14362894422)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))) (.fork (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))))) (.fork (.fork (.fork (leaf 1925315) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))) (.fork (leaf 16644595832) (.fork (leaf 113263120072776) (leaf 116561655005256)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117661166649416) (leaf 13422518344)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (leaf 131954818023496)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136))))) (.fork (.fork (.fork (leaf 117661569302606) (leaf 13825171534)) (.fork (leaf 14698528846) (.fork (leaf 123159127523406) (leaf 13825302606)))) (.fork (.fork (leaf 15772270670) (.fork (leaf 131955220676686) (leaf 13825368142))) (.fork (leaf 16309141582) (.fork (leaf 136353267253326) (leaf 117661971955796)))))) (.fork (.fork (.fork (.fork (leaf 14227824724) (leaf 14698578004)) (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 131955623329876)))) (.fork (.fork (leaf 14228021332) (leaf 16309190740)) (.fork (leaf 136353669906516) (.fork (leaf 14362042454) (leaf 14698594390))))) (.fork (.fork (.fork (leaf 123159664394326) (leaf 14362173526)) (.fork (leaf 15772336214) (.fork (leaf 131955757547606) (leaf 14362239062)))) (.fork (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 15033172059))) (.fork (leaf 15034179680) (.fork (leaf 876635) (leaf 1925211))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440))))) (.fork (.fork (.fork (leaf 15033262176) (leaf 15772418144)) (.fork (leaf 131956428636256) (.fork (leaf 15033327712) (leaf 16309289056)))) (.fork (.fork (leaf 136354475212896) (.fork (leaf 16107044971) (leaf 16108052592))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419)))))) (.fork (.fork (.fork (.fork (leaf 16644923512) (leaf 16107069552)) (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427)))) (.fork (.fork (leaf 16644989048) (.fork (leaf 38924746820) (leaf 39193231434))) (.fork (leaf 39327498320) (.fork (leaf 39461732434) (leaf 39730249820))))) (.fork (.fork (.fork (leaf 39864483934) (leaf 5702213)) (.fork (leaf 5784249) (.fork (leaf 48189956681) (leaf 48995361355)))) (.fork (.fork (leaf 49800766029) (.fork (leaf 6161127) (leaf 51277341265))) (.fork (leaf 6267475) (.fork (leaf 113) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb111eb8cccc45ae331711ab8c57e46cc125718ee5825ea72e30b1d14b8c22743d99317184b8885c64d623e7195388b9c63b9636718635899c63e123a71842c8dec254e309431938c2c4444e31e2b1e38c2aac58e30bab1a38c226c48e30b3b1c38c213450e30a631838c5e8c40e31df51fd8c23645f6317d118c84dec612e227b185648eec62d922bb19ed88cec6185623b1848d82a627b63094316d8c7e6c6b6308bb12d8cfe84158939b184a18a6c618c631b18431886c6158a3eb184268bac610b636b18b15832ea4d6309711d58c2c4455631f8d1958c2cec45631f3b1e58c772c5963082b1a58c31ac49630a1b1c58c24ac51631fab1858c7c24416308591f98cdcc45e631f4919184dcc61622273199188ecc612e22b318ba482a62666309711198cba447a6330511698c80c46a6337211298c7e3472630b3b1498c7cec62631dcb1098c20ac7c630c6b1718c24ac6c631fab1318c7c24746322211518c2c44646316610538488c62d223c318b298b0c63ca634318449890c6152638318b798a0c617e630318fb287f92406309711fe8c7fc45fa322d11be8c59144fa3093d1de8cdc8467a12bd1861287b3267a30b1111e8c7e347ba30b3b16e8c7cec6ba31dcb12e8c20ac73a309ab14e8c781c63a3092b10e8c7eac7da30c7b1768c2f8c6da316611368c267475a30a711568c300c65a30a0304d848b4612e23cd185888b34662a234d18b9d893463e7638d1845d8a346197630d18be58834610563f5186158bd462c563751840d89d462cf63b5184958ad463f56335185bd88d4610b63d5192a88b5465c42355184c48c6424aa309711ca8c2c4452a3158918c84c54612e2215184a18f9463f1a2e5184268d9463bc626518ec48e9462f122a5185628c9463b3622518bcd8f1463b962c5184158d146135624518b4d8e1463f5628519290831c260a309711028c250c7f230b1117c8c2a8c6f231dfb13c8c201c77231dcb15c8c58ac67231e2b11c8c2eac7b230b3b16c8c25ac6b231f8d12c8c21347323219114c8c7624632316610b384864612e23e9193d087c225d2309711b48c250c4d230b111d48cec4455230aa31948c77ec452308071e48c772c5923162b1a48c78ac49230bab1c48c2cec5123096b1848c7e344123084d1f88c59845e230a711b88c59c44e2308c912804ec4648222b119f088cc4611762311865d8f44618562d118b158d44616f62511842d8e44610b2291184a18c446197a21119c708c7827c2309711708c250c6c231f8d1308c213474231de31508c278c642317891108c216478230ac51608c32f4682337a10fcd4904612e238119bf08a0463f1a30118b86880464fc23fe18f848bf8618b23d609bf0c21644dc127e184b88ef8612862be186728cf862e1a23e184f18f7863e122de186358d7863b9625e1853d8e78612f629e1866e85cf263c315e305624878612e23ee18ff88bb86594236e199d087e324dc309431d70c2cec55c308bb1970c772c45c30c2b1e70c77ec59c30b7b1a70c2a8c49c317dd065e4e38612e228e186728c3862f1220e18f7c8fd86109a2f618b9d8dd86117627618be58ed8618562b618b3d8cd8616f62361866e82af27ac3094316b0c31ac6ac3096b12b0c772c72c3162b14b0c2cec62c3097b10b0c201c7cc31f8d1730c9e04197936618bfa89986109a3a618b9d8a9862f9632618595889863ad63c61840d8b18656423461862c8f48248c309431c30c298c50c30c631830c213440c32201055e4fe8614c6084c97d0c24343e6937a1861582dea4f43090d0b9b4ee8615261f3295d0c5f742d3133a184a188e8619ca3da185888b686167635a18b9d89686117639a1865d8a6863b9631a18be58868618563ea18b158ba863bf636a1859589a8610363aa18b3d8aa8616f632a1842d88a8615463ca18ef08b882594309711a50c250c4943170d1c50c5b2451430aa31850c2b1441431dfb1f90c772c3b352f219f10822ca6e431e0d0b9b49c862da23b218f6885bf256430be11990c7e24464316d104eb4f48611ba0d189690c236413ad35218fac8275a4a4309431c90c778c52431e0d1890c5b8c42430a3904d84f8863d2609529710c250c6c430ce51310c2b14744309191510c578c64430cdd045e48886116217369e10c347458431f1d0f664d086154624218ef182b1270430ac51410c7d6460431fd904ac480862cd23fc185348bf063d9a37c18ad4856024f8317630ec14ef06121a0c6e95e0c250c6783179b11e0c5fec7b830ac516e0c298c154535c1852689706167639c1845d8a7063b9631c186158870615763ec185bd8bb06125a36c1852689b0612863ac1842e8ab0618ba08bc9960c772c18d522c186358f3063b960b3a9660c25c4698309431260c59e471831e7905624a30612e230c184a1883062c123f4185868bd06173e0aa29ba0c254c4e831e9304794ed0612e22b4184a18cd062cd623418bcd8f5062ff62d418f848d506154625418f7c8e5061a0a0ac494a0c2004628317ff10a0c2edc7c830cef0ac04b9063c863641842a8990617ca3a418bf28a906112a324184d188906181a08229e20c25c4588309431a20c59ac48831f3b1c20c75ec508317fb1820c7c2440831f8d1fc0c21345f030cbd1bc0c5fd44f0309e305514ee061a720ae895c0c25c46703348104a148e062fe23d8184008b6062ba6358185e989606112639818f498a6062e6631818b498860613d23e818f748ba063c5215809b40c25c44d030a4d1d40c250c550317b91940c7f3c45031e2f1e40c22bc5903092d1a40c2aec49033f010f5d4e20612e2288184a18c2062b9620818fe58fc063b962f0184158dc06167627018b358ec062ff62b018fc68cc06109a230186868f406161a2d0185518d4062fea1f089280c76243e1139018bf88a4062b02310185e9884063d2616929f00c79c45c0317ff1b00c2cbc4c030a3f0bf84e8062e262a01865e8c806109a220185bd8f006185608ba9600c200468031e711200c7c4c700315d31400c56046003174f1000c29bc2fe1) (ReplayFast.packedGroup 6 0x8bd18dcc34344373086305514fae64d321e70975cc56646d731d95135cc346c7573162b046d4aae6112632b98f89856024573082b1e204f2e610022cb98b298d2e612a624b984498e2e63d2628b98f898c2e6116620b98ac08fce63cd21ee8979cc574c6e731dd3139ccf60476730893159cc2a4c667316e1119cc594c7a730a53169cc28442d2135398ac8894e617ca39398f298a4e615260bf2989cc560442732c011f1cc324c5c7308931b1cc2a4c4c7316531d1cc294c54730a1104c84c8e63ce222398b998f0e611662c3984498d0e63d2624398ae98e0e612a627a8941cc5f9460730be5101cc268c16b93fd98fff8bf66117e37d985148355a4fb30c4d1decc7b3457b31f6519ecc2ab447b31ead0bf24f7663ce22dd98f218d7663f7225d9843c8211273b3097114ecc2aec63b31ebb10ecc772c7db3082b176cc55ac6db3166b136cc7e243e113ad985628ab66127232d98ecd88b663b96169a9e6ccfc8415892cd98be58206a69b30971126cc250c71b31679146cc55e461b31d97106cc55dc7eb31e8f17acc24646eb31eb913acc206c76b32cc115acc5f2c173533598f3888d66189a3d598f218b56612ea355985ba895662fbe39598f668a566155a31598f568779242b308011f2cc31345cb31e431b2cc5b844cb315a91d2cc230454b31ecd192cc767444b3179d0bf24f1663b960aba962cc28142b1d345985028763a48b30cf91f144e1662ffe0d1e942cc250c60b31ebb102ccae047f33082b17ccc584c6f33091313ccc5fec15453b9985268ae6614363399855d88e662b323d998eb4824b25b3308011accc79c44b330c4d1cccc24a453330bd718ccc7cdc433309011f4cc7c045d3309e91b4ccf6044d3308b31d4cc5fc455331e93194cc772445331ee11e4cc254c2b212c998ac08d2662dc21590924cc200471331e21144cc308461331ee9104ccbc8413213f1986268bc661a6637198bf989c6615163b198fc58ac667a3233198f6688c66184a15649e8cc20045a330af31a8cc2e4c4a330ab31c8cc27a452331ee9188cc78a442332e191f0cc204412d12e198bff8d866112a26198b4a8e8662eca1edc950cc200464331e71110cc3134783308f1160cc572468330c11120cc5fe470330991140cc594c60330953100cc224c7fd31e9317f4c7c4c6fd30a3313f4c2a2c77d308b315f4c2d2467d309e911f4c7ba47bd3163116f4c78a46bd3166912f4c560473d30cdf14f4c7b7c5d9131e984b8887a612f63ee985bd8bba63b9636e9861589ba618d63ae98fcd8aba6117631c89974c25c445d3166b1e74caea43e112ce98bff8d3a62fe624e98fc58e3a63dba16949474c25c461d309431074c2a8c7ed31dfb17b4c7fec6ed3080713b4c772c76d30c2b15b4c58ac66d31d9b11b4c2cec7ad317eb16b4c25ac6ad30ac512b4c213472d3178914b4c7c2462d3090d1934485a6149a3e69854e8b9a62b5e092c9b34c224c2ba5266985798e9a617260ab29534c224c2ee532699664889a63bd23c69867c8583a58d308930bf94d1a6112624698bb98759270d30c4d1434c2a2c60d31d8b1034c7b347f53166917d4c2ff46f530ca50f7649ea62b223ba98f7085fc25753097119d4c5e6c47531f3b1ed4c2b145b53178904264d6a6578225a984f1832f2735316190ef44a6a611261f1298d4c300443530a4d1f54c5ffc5d531fff1b54c25044d531f291d54c22a455530ca91954c2aa445530a871e54c7a1c595315a71a54c2e9c49531fd71c54c20dc51530cb71854c2adc41531eb71f94c56dc5e531db71b94c5edc4e5308771d94c31dc565317811994c310446530bcd1e94c20b45a5333711a94c265c4a530bc91c94cb12452532f491894c2164425326291b644f8a616f62e2985628d8a618561f9a9314c25c4745309431514cdf2464530aa31114c77ec785308071614c772c6853162b1214c766c70530b3b1414c25ac60530ac51014c21347f93178917e4cb3243e1137c984b889f2612863bc98b868af2613c633c98b4c88f2614363dc98b0d8b7263b9635c98be5897263b3639c9859d8a72614d631c9856288726109a3ec98bc487c225d9315a90f664db26128626c98fc68eb2616762ac98ee58cb26143622c98efd8f32657420aa29664c25c4699309431264c5c3471930ac91464c2a8c61930a991064c2fec7e9317cb0b0d4bd26188a37498b2289d2643c23b4984b88ad2612863349932488d263bc63d4985518b5263bf635498403895263b9639498b158a52611363149859d8852612d63e4984268b9263e1236498ec48d4824c9309431d24c7e3454930b3b1924c772c44931dfb1e24c341415452c498f388d1263c86244986728e126162228498b518c12610b220499b788fe2617f22f8986228de2610c2278998048ee2616762b898b9d8ce263b9623898be58f62614362d8984ad8d6262eb6258985958e6263ad62989840d8c62611ca21899a308fa262dae2e8985f08da261732268984f08ea2611722a899ff88ca26111222898bfa8f2263f122c898f288d2265c12248984498e2262ba628898ba58c2262fe2208984118fc2662122f0994848dc2676120d369384c7aa413d13b0985028ac263fba33098eeb88c26172a3d0986188b4262fc235098ed889426192239099f1085b4a52130c0d10844c426101a210985028f82674121dd69704c594c6c1315911304c31543c6d3a098f388a8262ba632098519888262fe23c0986188b026169234098bf089026182238098f4c8a0263fba0d369804c2134401317f51ff8c25c45fe309431bf8c97c44fe31f8d1df8c213457e337b119f8c5e8c47e31f091ef8c31ac5be31dcb1af8c226c5a4125f184b88e7c6167629f18ee58c7c618d621f1848287c227de31f331778c2a4c3b6536f184b889bc66ee23af190788abc63b9632f1863588bc63e123cf19bd88b3c63f1a34f1865d893c62c5638f1842d8a3c6158a30f18b7c8275a41e309431fb8c766c5ee30b3b12d84ddc62bf227718bfa886c276e315930f694adc616a215f499b8c339446e3)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e4292eac250c73ab095b14eac2d6c63ab1dcb10eac30ac7dab0b3b176ac7fec49f136d5840f89b562c1a3ad585268ab5610b232d58fee88b56117a3cd5865e8b356718a34d58ad6893563bda092c9c6ac343451ab39b114744c3562d3a2168906acae547eab164317aac7bec6eab09fb13aac5f2c76ab082b15aac7cec66ab1f8d11aac34347aab0b0d16aac25c46aab260504a1495562f3a1f649caac772c4649295584b88c556149a215584a18f9566d8a2e5584968d95615462655987c8e956100e2a5584268c9562c5622558fe48f15618522c5584b587c2268ab0801122ac5a4c70ab1e8b142ac560460ab35651384481566aca3f9593848ae125f2b2ef10f294de5654d215d293cac33b43d993b9584498594a572b094319cacfc54472b29151ecacb2545b2b2e951acacc6a44b2b084d1ccac5d14532b0b3b18cac2af4432b1dcb1f4ac2e8c68492e9584b88da561286269586628ea563f922a9586148ca56157a22958f848f25617462004964ac25c4692b3e15124ac7cec712b082b144ac27ec612b1643104ac5d147a493f1585ee8bc561a1a3715865e89c563b1a3b158ba28ac5618b233158b9d88c563e763d158be58b456105635158b3d8945613f6391592b28590a522b0971188acbf94422b22151f0ac21345c2b1f451b0ac7f244c2b0c291d0ac590c542b1f09190accb042df5221584a18f05616762c158f9d8d0563b96241584158e0563bf6281584fd8c056154620158b218ff962e8a36c497f2c29346fcb094313f2ce79477cb0cc515f2c213467cb0b3b11f2c772c7bcb1dfb16f2c2a8c6bcb0ba312f2c79f4540939e585268a796197a31e5855e887966d8a3ee58bd6894925dcb1df51b72c250c4dcb34051d72c2a8c55cb1fc91972c2c346a0922e58415827ea79cb17cb0eed4b39616f234e586a8893963dea38e584388a3963d1230e585698839615260c329fb2c20c412412f6585268dd963bf627658bfd8ed963b962b6584158cd962df623658f5d8f5962c862d6585be824b26acb3c21062649596149a396584a18a59619ca316586118859617ba3e658b9e8b9962f5a0cdc9b32c55f41545266592a287b3274cb08610ed84a9962ffe32658b89889961626167e9e32c7ffc58cb161f1a32c7e5c48cb16750f8f4e1962ffe2865868f8c19614aa17ee9032c27ec2c853fa58f54856025f4b09a90f664de9612ba0a1893d2c20342d293ba584ae87b32574b080119d2c5e84474b15a10ac04f69612e22da586728d696162225a585c487782734b0b1114d2c22ac634b161b1e5248696197a3ea58b4c8ba9612f636a58ee58286a4d4b1fe31bfc4ea9617f60aa29552c2c44654b1e451152c7f24794b0d11054c4b296714a09709a52c2374494b1f5d12924e2963d7628a5942c8c296105620a58fe48fc9618523bf89792c25c46e4b097b1392ce7e4764b1dcb1592c7f24664b0c291192c31ac3e113d258fee832f25a4b095d0bf24d49615ea1fe49292c2934724b09431492c2f74624b15dd1092c2a8c7c4b092d1712c5fec6c4b082b0f5d4989615463a258ffa8a8961a1a1d8c9912c32f4444b36c51e12c2f7415452c258b0682b7a684b1dfb05514909610c638258fee822f2504b1e431812c594c404b1e531fe2c354c5f8b08931be2c2a4c4f8b15931de2c574c578b174b19e2c59cc478b15731ee2cf8045b8b08231ae2c23e44b8b1fe31ce2c2014108929c59c8485642638b089310e2c214c12413ec58fcc827da5d8b23f913844db16149a26c5865e8eb16157a2ac58aee8cb162eba092c9162c5f8413313cc58f6987ec2598b095304c84d316140a16389262c296417b138c586728a3163f1a30c5859d883163b963f4584ad8bd162eb637458472856524e8b09e11da2c5644568b095319a2c7a4c468b08b31ea2c27a45a8b09a91aa2c7aa45709254592c28594a728b1f1314a2c574c628b158110a2c7f842fe13e458b49856025c8b0ad31b22c2a4c3c15264584a18e91619ca2a4584ad8c9162eb622458efd8f11611ca2c45944285652688b17ff1222c56e43e1d384584008a1163c8630458bff881162dc23f8584608be162b5237858f548a0e24f0b1f3b1dc2c20ac3f552b8586268ce162ca623859e5c8d6127b0b1f0916c2c7be4158935858f668961611260a8a9cc2c7c4c530b15d318c2ca504430b1fe11f004fa1619ca2e85975c8da162b32268584728ea162c362a858be58356a650b09431142c2aec790b1ebb1642c772c690b082b1242c2cec710b17fb11824a2161a1a0aa29842c22e415d120858f5d824b27e0b09431782c25ec6e0b0b7b1382c772c760b0c2b1582c77ec660b08bb1182c2a8c7a0b0d0d0fc64b416154635058fc68941679821dfa9c82c5d74154529058b298c4163ca6210584498f81615262e058b798d81617e628f89302c29ac740b0bfb16804a816125a32058aee85cf2440b098b1e02c5604580b0b930ec94d01612e2240584a18e01617ea28058efa8c0163e12200585518ffe612d62ff98b158201a6ff30813041149fe62ba20d409dfcc59ac3e112bf984498792a67f30893043948fe62e663df99b348fae25bf30d0d1afcc2f744bf322790aca4e7e612e229f984a18c7e612f621f985bd8fbe63b962ef986158dbe618d626f98efd8ebe611762b00957cc5fd4154532f98b0685f3a45f30ce51e7cc2c4459f31de11a7cc21a4123124f990dc8213271f31e931e4c4a3e63eca0be4987cc250c41f30b3b1fbcc22ec5ef31dcb1bbcc30ac4ef31dfb1dbcc2dec56f30aa319bcc5d74157923798ae887fd27af30ce516bcc2c346af3091112bcc7e3472f30b3b14bcc772c62f3095b10bcc5d6c7cf308e505ca4b9e6105636798f9d899e63f1a3a798b068277a54f316250f664c9e62c1a0c6e913cc250c78f3175b163cccee43eb534798400891e63ce2387985008a1e62dc230798b48881e62b223fb98ae48bee63b9237b9850889ee62fe23bb985298aee615261dd299dcc772c477317cb1edcc2cec5b73097b1adcc2fec4b73084d1cdcc7e345373) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaa311aec2c0c17c53d5d8bda8207a5abb3b9504c84d5763ffe255d93068e5764d1a295d8ac28c5761972215d859c8f97611722e5d9b268d9762d3e265d85cf8e9762f3e2a5d842b8c9762cea24ac912ec267c78bb091f162ec983468bb268d122ec56146c99385d84008a176495a305d965688176435a3f9d8ac08be762f82379d840889e762b5e3b9d9c0e8ae762eee339d8ec788e7668b23d9d8f8f8b676143e359d8b678967619ce399d8fa38a6763c6e319d84dc88676413a3e9d8f0e8ba76753a0c0e9b4ec23b43db9269d8ebe824b2753b0971154ec33e4653b23ed114ec5bec793b09fb164ec772c693b082b124ec31ac713b179b144ec2b14613b1fc91dfa482763ce23f1d940e8bc7647f2371d8bf889c762ba63b1d9ac68ac761126331d84e488c762b0a3d1d8f198b47613d2351d85d4894761a5a391d8bbb8a4763b1e311d9a2c884763e3e3e1d850f8b876181e361d84dc8987619f23a1d85628a8763b36321d8bcd888763b963c1d84158b0761576341d84fd8907642d223ec9c0ec7ffc2c3d281d8fff8c0761092201d8ae48ffb613222fed8b298dfb612a627ed84498efb63d262bed84598cfb673da161e91f6c250c7bdb0a4316f6c590c6bdb0a0312f6c780c52d939ed84a18a7b6162231ed8bbb887b63b1e3eed9a2c8bbb63e3e36ed850f89bb62d9e3aed8ad78abb619ce32ed8fa388bb63c6e3ced84dc8b3b670da34ed84f4893b63dd238ed95c28a3b62d5230ed8634883b61a5a3f6d86078bdb619f2376d98b689db62f963b6d84558adb62c36336d8f7d88db61a223d6d8acc8b5b63c7a356d8bee895b63bba396d8b218a5b65eca366498b6c25c442db0a4d1f36c29ac5cdb081b1b36c5aec4cdb1f091d36c7c6454db092d1936c85a444db0c291e36c237458db1e031a36ced0448db22e505214e1b61172286d86078c1b63f2e206d867c8feb614522fad85628deb63b3627ad85cd8eeb62f362bad8ee58ceb62f9623ad84158f6b62b962dad86358d6b63c0e25ad8eb58e6b6103629ad864d8c6b63f5638cc90d6c79c47d5b1f131756c5a4c6d5b08931356c7a4c755b16531556c2f4c655b17f11156c5724795b0c1104c84b2b63ffe34ad9c3285a7a495b08011c56c25c4515b1fff1856c9834415b268d1f96c34e45e5b15851b96c22e44e5b364d1d96c5a7c565b0cc71996c2a7c465b16e71e96c273c5a5b0d371a96c2ebc4a5b0a0f1c96c7ddc525b179f1896c2e3c425b08571f16c33e45c5b0a051b16c28a44c5b0ac51d16c766c545b0b9b1916c5e6c445b1dcb1e16c5f2c585b082b1a16c572c485b0c6b1c16c781c505b1d6b1816c206c405b0c9b1fe6c7eac5f9b38cd1be6c224c4f9b16531de6c78cc579b173319e6c5dcc479b09911ee6ccb345b9b15811ae6c324c4b9b0a931ce6c294c539b0a1118e6c2124439b1f091f66c5b445d9b1f891b66cb5544d9b088d1d66c280c559b17dd05f14cb36100222cd86108f33610422ccd8ab28d3362dd224cd861282ea2719b08011466c3004619b1e711066c25c47e9b1f1317a6c574c6e9b158113a6c5fc4769b17c115a6c2124669b0d4111a6c7c247a9b17a916a6c27446a9b1f8912a6c7c64729b0c7114a6c7d64629b2d5510a6c22347c9b163d1726c20e417c5364d8400899363ce23a4d86268a9366b1a324d8bf88893618223c4d84c88b1362ca6344d8f298913612a6384d84498a1361526304d8f49881363e263f8d84998be361166378d847989e362b023b8d85528ae362aca338d861288e363d9a3d8d85d48b6363cd216e89ac6c20044b1b15d31cc6c2f4c531b089318c6c7a4c431b16531f46c5a4c5d1b09911b46c20442b01268d84008ea363ce22a8d86268ca366c1a228d98fa8f2367e1a2c8d84c88d2362b92248d91fc8e2362fe2288d8f748c2362ba6208d9aba8f6027e1b1e711786c20446e1b0c1111c049c3610023b0d8f388ac361516330d8f4588c3613163d0d84498b4363d26350d85c9894362ca6390d85e98a4363b26310d8bf8884362b023e0d8ae48b8363fc209909b06ce8344c1b397106264e83610022a0d9bba8c8362b92220d98fa8f03613222c0d8ff08d0362b02240d8f898e0361926280d84498c0361526200d8f198ffd62e662ff58bb98dfd616e627f59c7a827a277eb0c290f844afd63eba33f58b4e82af247eb09711efac250c5beb17751afac7dd43b1925f584158266a73eb0c4d14fac59347ee931f58400887d62ca63ef584a98bbd6570a36f5844989bd63d263af586128abd63e2632f5845988bd611e63cf58ab28b3d62b0234f58f1087ba249eb39351c124e3d6189a28f5939a8c3d6189a20f58f668fdd6184a2f758ad2855926eeb080113bac79c476eb0c4d15bac8fe466eb17f111bac7ba47aeb15d316bacbce46aeb089312bac788472eb1e6914bac5dcc66313175841282d9242eb3ad51f3ac58343dbd2e7586268d9d672e22874933ac79c474eb0a8b153ac7a2c64eb0893113ac7a4c78eb1653163ac2f4c68eb1591123ac572470eb1dc90bf84a1d67f6a30758ae4881d63b922db49fdac56445f6b16531bdac794c4f6b08931ddac2a4c576b16f319dac2a2c476b0bf31edac7d944d692db584008d6d63ce225b591fc8e6d62fe229b58f748c6d62ba621b5979c8fad611262eb584108dad62ca61690935ac3134756b1591155ac9d14656b1653115ac794c796b0953165ac224c696b0a93125ac7a4c716b16f3145ac24cc616b178b105ac22cc7e6b09e9179ac9f646e6b3845139ac593417513b35865e8acd6157a333585ee88cd62bba3d358b2e8b4d66a4a29549a9ac2a744a6b169d04964e4d6149a29358ad68f492626b0c4d109ac24747c6b171d0f664b8d611ba0aa29b1ac56b4117926359252832f2746b0943151ace794646b2b95111ac3164786b17a3161ac250c686b0b3b121ac5cec706b1dcb141ac5f2c606b1dfb101ac59ec7fab256505514bf5617821f249beac31344fab1e431deac7e0c57ab178319eac29f447ab0c7d1eeac7b345bab15fd04114d7564d4a) (ReplayFast.packedGroup 6 0x2f938b648de4e3fea178c93c9c25c477271f0915c9c222467272d9311c9c56447b270c55048f4b64e100235938f388964e2ca6399384a98a64e112631938f498864e3e263e938ae98ba4e2da636938bf889a4e3f623a9384388aa4e1062329385a8856024527309305624f24e5c262c9385ab8d24e15722493843f8e24e2f6a0ade9449cafe42ba5309384b88824e5ec63f1393898bc4e3e123713857c85c3a4e2709711d89c339456271ff11989c7fd4462739630bc64f44e1aa208709689c34e46a270a451289c2514722727631489cb78c622717991089cd84c7c270b571709c7ed415bd361385e48984e54263a1398118593a54271e711909c25c4442724e31e09c7c24582708891a09ce78c48272e631c09c5e3450271fb11809c21c440270c311ff1c5fc45fc70adf1bf1c2ed44fc7160d1df1c597c57c7091f19f1c267c47c70b511ef1c31546b192de385708d78e13c225e38b8c87bda73c7080114f1c79c463c7097110f1c2e247dc70bf51771c5c646dc7165f1371c7bdc75c709e11571cb98c65c71fb11171c21c479c70c311671c28c469c70b511c804938e12e238e386728a38e3fe230e39e118838e2f1a3f638ffa8bd8e176a0ade9bb1c3184123d276385308247a76c7084d15b1c7e3466c70af511b1c20347ac7242316b1c593c6ac72a6312b1c291452c5396385648266252c70c0118b1c5a6442c709991f31c32842ed12e638b698d98e3d26266384a98e98e458a0c909531c25c464c73a231131cd28c78c70b571631c2f2468c717391231cf08c70c71f091431cc7a460c708891031c2e247f47178917d1c2fd46f470bf913d1c5c647747165f15d1c7bdc67470b9911d1c27847b4735a316d1c2154584535a38f388968e2b2239a38b298a68e12a631a384498868e3d263ea38ae98ba8e146636a38b6989a8e2fe23aa386188aa8e169232a38fd888a8e3b623ca386088b28e19aa29049a51c25c449470ce51c51cf48c51471ff11851c5b24414708c91f91c7fd45e470ac51b91c31c44e471dd11d91c574456471df91991cf69446470869058c4f48e18022d2384b88d48e162225238f848e48e3b1229238b388c48e18e2212385908f88e13622e238b068d88e2ed22623868887a62744709711511c7a84644708611111cbc4416ad3c23848682b7a58472c2504cf4d08e11e609649211c2814704709991411cff0c604716b90b874808e613a09709fe1c25c45f8731e91be1c2b243f1927c384008ef0e189a2bc393068cf0e4d1a23c3865c8f70e11722dc39dc18d70e6c9a214292e1c265c73870a2918d44a70e3b2e31c385148d362438708011f61c31345d871fff1b61ce80c4d870a151d61c29545587161f1961c32fc45871ebf1e61c209c59870c171a61c7adc49870a2f1c61c75bc51870bdf1861c2bdc4187260d1fa1c9a345e870d391ba1c56144e871f051da1c32e456870b3919a1c22e4468709bf1ea1c313c5a870d0f1aa1c255c4a870d131ca1c33e45287398318a1cee0c428715811f21c7c4c5c870c931b21c224c4c870a931d21c78cc548717331921c5dcc4487090b1e21c2dcc58873f831a21ce10c4887164d0ad24e10e189a28438f668c10e175220438b7685ba27f071fff17c1c55946f071d6513c1c20942b693b838f388ae0e3fc2338391fc88e0e2fe23d838ae98b60e112635838f198960e2ee632cc9cc1c200453071e7118c1c25c443071fff1f41ca7745d0709911b41c594c4d071e531d41c254c550708931941c2a4c45071e931e41c7c4c590715d31a41c28cc490709331c41c23cc510715811841c5fc4410717c11f81c21245e0726031b81c30944e070b651d81c5594560708b51981c2294460716211e81c2d245a0708df1a81c20344a070ab11c81c240c52072edd1881c7cd4420708291f01c7f6c5c071f091b01c5f2c14d5260391c683132740709431501c7ffc6407225d1101cc7f4780717131601c2d1468070a131201c784c70070d131401c2cf460071ebf1001c28bc7ffb0bdf17fec2bdc6ffb169f13fec26fc77fb0aa315fec32e467fb356511fec77ec7bfb3f0d16fec772c6bfb29dd12fec7fac73fb09e914fec5aa43e3131fd8400887f66aba3efd96568bbf62b5e36fd90d689bf62b023afd8be08abf6102232fd94ee88bf62e3e3cfd8fff8b3f656fa161e9a7ec20c43f6124fd84008e3f6189a28fd9ab28c3f613d220fd8f748fdf6570a2f7d9e5c8ddf61442277d8b568f8f276fb1ea50f664adf6189a337d8bbb88df6143e3d7d8b678b5f619ce357d8fa3895f63c6e397d97ee8a5f6737a317d9c2e885f616723e7d85348b9f615d2367d8f74899f6115a3a7d8f668a9f63ada327d943e889f63ce23c7d9ac68b1f61322347d8bf8891f62ca6387d8b188c71250fb1e71183ec572440fb17f11fdec574c5f7b08931bdec78cc175127bd86008eef616762bbd8f9d8cef63b9623bd84158f6f62b962dbd8fd58d6f61a8225bd8ae8831c2737b080114dec79c4637b0c4d10dec790c7d7b17ff175ec32e46d7b3565135ec27a4757b1ee9155ec7884657b0a21115ec79a4797b0a69165ec303c697b1ecd125ec763c717b0cf9145ec5ab4617b16b9105ecf8f47e7b09c9179ec57246e7b1f85139ecbb74767b17f1159ec2034667b15d3119ec774c7a7b0893169ec2a4c6a7b1e4b129ec7fcc727b084b149ec760c627b1695109ec758c3db93e3d8f388b8f66b1a363d84c8898f62fe23a3d8b298a8f612a6323d8449888f63d263c3d85198b0f61496343d8ba5890f61296383d9aea8a0f63b06303d8ffe880f6100a3fdd860682d225fbb158d1beec32344fbb3d5d1deec7c7c57bb0cb919eecd59447bb1ee91eeec29a45bbb0c0f1aeec763c4bbb0cf91ceec5ae45db929dd84598c77647f221dd8f498fb762b922cc4976ec30046dbb0a4d136ec250c75bb0a05156ec2b1465bb1d9b116ec2e6c79bb1dcb166ec5f2c69bb15cb126ec2aec71bb1dfb146ec781c61bb081b106ec35047ebb17a917aec7c646ebb163d13aec7d7476bb08dd15aec24b466bb)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1de1118dc86947a370869168dc7c643bd1351b86008946e12e2391b8fb08a46e19c21d94988dc3004423709711f0dc29345c3709431b0dc89ac4c371e1d1d0dc5a745437092d190dc2aec443716bb1e0dc7aec58371dcb1a0dc5f2c4837082b1c0dc7fac50371f5b180dc5fec40372d6b1ff5c5e645fd708b91bf5cfbac4fd7376b1df5cdbac57d7176119f5c238447d717071ef5c5a1c5bd70d471af5c589c4bd71f271cf5c343453d7274518f5c2a8c43d73ef30ac34fbae3cc22eeb85838b2926dd70c011375c25c475d7376b1575c5d8465d71f611175c238479d70ce11675c5c1c69d716871275c351c71d716271475c7c9c61d70b951075c9d147ed70a3d17b5c5c642b0d376b965289dae3b223b6b8ed38adae12ce336b8bb388dae3c2e3d6b844b8d9aa5ad717b91ab5c311c4ad71e671cb5c5f5c52d708cf18b5c24bc42d70caf1f35c5e645cd708b91b35c9d144cd73fb51d35c5b8454d71ee11935c9c346c19226b84a18f1ae6f562c6b84918d1ae7a4a246b86728e1ae2af6286b96658c1ae2f96206b851d8feae3fea2fab997c876326f570a4d13d5c250c77570ce515d5ceaac6757097b11d5c55ec7b571d7b16d5cb32c6b571dcb12d5c5f2c7357082b14d5c2aec63571dfb10d5c28ec7d5709fb1755c24b46d5716431355c79f44c493aab9ee58250a55570a4d1955c2cec45571f3b1e55c22ec59571dcb1a55c20ac49570c2b1c55c2aec515709fb1855c2dec41573b2b1f95c24b45e57169d1b95c590c4e5717ad055e4ecae153a2b2b8aee832f2665717b51195c7d7c7a570a4d1695c98ac6a57169d1295c2a747257092d1495c7aec6257082b1095c59ac7c571de71715c271c6c5717cf1011498ae2f9e3a2b8ef38a8ae138e322b95c58808a445708690f8c4f0ae4de62c2b850f8dd2a68570a4d1215c250c70570cbd1415c2af460573bcb1015c590c7f970a4317e5c5eb46f970ba313e5c2b8c42493bcb8b7d8af2e3b9633cb855d88f2e3bf6308a9ee5c2af45b9731cb1ae5cdb144b970ba31ce5c2aec53973ccb0b214c72e149a21cb84a18fb2e197a2ecb855e8db2e17ba26cb92928eb2e2f5a2acb85518cb2e2c8622cb8efd8f32e3b9616fa9665c29346997097b1265c75ec71971dcb1465c20ac61970abb1065c27ec7e97092d17a5c75f42c85374b8fa389d2e2d9e354a9da5c339456970c3b19a5c2cec4295234b8b6d8f52e2fb62d4b86aa834d26a970ce71f254952e197a394b855e8a52e2f5a314b8bf6824b242971ff50ec64f92e40462e4b86358d92e2cd6264b8ee58e92e10562a4b84bd8c92e2df6224b8f5d8f12e61aa2c4b84a18d12e197a244b8b218e12e1486284b85718ba5260970a4d1025c59ac7f172b8b17c5c20ac6f17169d13c5c2a7441093b8b8b738808a57170c6b19c5c59ac4717096b1ec5c772c5b17082b1ac5c58ac4b17097b1cc5c7aec5317080718c5c32f44317308b055e4fa2e3ce22e8b8bcc8da2e1172268b8fd88ea2e19a62a8b8b698ca2e1126228b8f498f22e2ba62c8b84a98d22e2b22248b84c88e22e3dc2288b860885fc261170a4d1045c250c7e1717dd1785c77746e1732c5055149c2e3bba0cbc9d85c5e644be52b0b867c82b1266170bef1185c5ed418dd3d0b84bf8b42e2f6a09de9a85c5ffc69e5250b86268e42e3c86290b8bff8c42e17ca210b8bf28f82e2dea2e0b8ece8d82e155a0b5c9305c215474170c1105484a82e2d5e320b863a8573a441708011e05c79c458173bf31a05c560448170ba11c05c2d44501708711805c334c40170ad31ff9c224c5fe70a931bf9c574c4fe70c331e794efce3ce22bf38f898cfce2d2623f384498f7ce3d262df384198d7ce17a63cf292f9cb3cc4de539f384008a7ce3ce231f38b70887ce3dc239009f79c23742e312ef38ae58dbce3b961e2a9379cf5743e3d3af384008abce728a1e709979c20ac45e71d7b065e4f3ce7ca617f09679c315471e534f38b3f893ce2f6a16de9c79cedcc51e716af1879c5ed4179d20f38bff8fdce3ffe2f7384b98ddce3d96277386098f76276e72c3315b9cd0cc66e70bc911b9cb5cc7ae708251b194b5ce72e63573853b895ce2f6a0b369cb9c85cc52e71fbf18b9c5ed419bd217384008f9ce3ce22e7386268d9ce5b66267385c88e9ce2f222a738fc88c9ce2e2e2273854b8f1ce17622c73863a8d1ce19a6247385698e1ce3da628738f738c1ce1126207385498fece2b262fb385458dece3c1627b386798eece3daa2bb385b28cece12ca23b38b968f6ce3ada1ecc96d9ccacc6b6716e112d9c7b84736709e114d9c9c34436531b39bca85fc2436722331f59cdacc6c652eb39d59820026d672ab31359c9f0c13213ab390d68da32556708b916c94cace100222b386268f2ce2b222cb3933a8d2ce2ca624b38f298e2ce12a628b384498c2ce152620b38f498fcce3e262f338b798dcce3f26273385f98ecce11e62b3385b28ccce12ca23338eb68f4ce44662d338f668d4ce165a253384568e4ce2fca29338fb28c4ce154a21338ac08f8ce19822e3385a88d8ce5466263385af8e8ce176a15de9519c31d4646717b50fcf488ce3cfe3c338bda87b7a58670c611a19c335c486717b5052b4e0ce48ea1e709419c3134606725550f21480ce149a3fd384a18bf4e145a37d38b1689f4e2b3a3bd3842e8af4e18ba33d3852e88f4e11463dd386518b74e144e35d38f138974e2c2e39d3848b8a74e136e31d38f178874e2ede3ed38fef8bb4e2b9a36d38be689b4e2c463ad39b608ab4e6b8232d384bd88b4e2af63cd38ebd8b34e16f634d38ee58934e2f9638d384158a34e185630d38f958834e13563f5386358bd4e3dd63753850d89d4e16563b538b758ad4e103633538acd88d4e14763d538fd58b54e3f36355390118954e76c63953845a8a54e5a26315393298854e6ec63e129f29c7b845ca71ef51b29c35443d1126538bcc8e94e45262a5386228c94e5bc622539e498f14e5c262c5385ab8d14e1792245397b18e14e2cbe285393c98c14e12e2205386728fe4e3fe2) (ReplayFast.packedGroup 6 0x8dd1e0bc2aec582f1ebb1a0bc772c482f082b1c0bc5bec502f17fb180bc290c402f0ae305514ff9e149a2fe784bd8df9e2af627e78ee58ef9e2f962be7855d8cf9e103623e784968f79e12322de7843685c626bcf094312f3ca19c73cf097b14f3c55ec63cf1d7b10f3c772c7dcf17cb1773c20ac6dcf1dfb1373c206c75cf09fb1573c5c6465cf0a431173c237470cd3ce785268b39e4b8e34e78f368939e139a38e7854e8a39e674e30e799b38839e47ea3f678f9d8bd9e11763767841589d9e18563b6784fd8ad9e16f6325a99b3c300446cf09431eb3c33945acf0b111ab3cda9c4acf0b811cb3ca19c52cf097b18b3c55ec42cf1d7b1f33c772c5ccf17cb1b33c20ac4ccf1dfb1d33c2cac54cf081b1933c27ec44cf1de11e33c590c58cf0a431a33c5c6448cf0ba31c33c200c1545286785268c19e12862067865e8fe9e157a2fa784ee8de9e2fda27a7846e8ee9e14862ba7916582a8a674f29a711d3cd69c7b4f2ea716d3c2c1c6d4d35a785cc8969e3f4e39a798258808a534f094318d3c3394434f1e231f53cbd8447e92ea791538da9e404626a786358ea9e3b962aa784bd8ca9e2df62c4a9153c3004794f09711653c3134694f1d911253c3144714f16511453c769c614f09671053c5d9c7e4f1e171793c225c6e4f1fa71393c2784764f15911593c99d4664f1e531193c7b347a4f0a931693c30946a4f095d1293c2fcc724f0c151493c2bd4624f28271093c32f47c4f097b1713c75ec6c4f0b7b1313c772c744f082b1513c30ac644f1e3b1113c27ec784f08bb1613c290c684f1d8d1213c200c704f16030f864a09e149a302784ee8809e3fda3fc78bf68bf1e148637c78b7d89f1e13f63bc78ee58af1e105633c78bed88f1e3c763dc78f9d8b71e2e6a35c78f86876324b8f0a4d1ce3c8e1c538f3f4718e3c5a74438f092d1f63cd7045d8f1ebb1b63c8fd44d8f082b1d63c59ac558f20231963c7644458f0b071e63c769c598f09671a63c5d9c498f1e171c63c225c518f1fa71863c5e64418f08b9195d4fd1e6b0e2f4786968dd1e5a8e274791fa8ed1e57162b4790118cd1e160e23478fd38f51e17323e4696a3c29346a8f1f3b12a3c22ec728f082b14a3c30ac628f09fb10a3c2dec6e553e4786268b91e5716364790118991e3b223a478ed38a91e12ce32478bb38891e3c2e3c47844b8b11e2dce34478fd38911e6856384784f08a11e599630478ac88811e4cea3f8784f38be1e12a637878f6689e1e156a3b8784128ae1e3d26338786528d08a470f2e871ec3cd61c5b0f323b17dd4d61e149a258784968e61e6b822987855d8c61e47ea21878ee58fa1e12f6342a9743c30046d0f0a4d1343c3394750f0b111543c7874650f169d1143c24b4790f35c11643c2aec690f16bb1243c7aec710f23f51443c772c610f17cb1043c20ac7e0f0d2b1783c7fac6e0f161b1383c59ac760f20231583c7644660f0b071183c259c7a0f0b811683c5e646a0f08b91283c778475f5390784b88a41e149a310784a18841e19ca3e0785888b81e2e1236078bdc8981e12f23a078abc8a81e188e32078b238881e3cce3c078ab38b01e2fae340784678901e125e380786578a01e1246300784e78801e49f63ffb8f0e8bfee2d3a37fb854e89fee125a3bfb8bcc8afee117233fb995d88fee15763dfb8b5d8b7ee2aee35fb8ee5897ee2f9639fb86958a7ee3fd631fb8b0d887ee75f63efb85708bbee3bc236fb8ac889bee168231f49d7dc246455f71719197dc5aa445f70a3d1e7dc27a459f709991a7dc5f8453b924fb85268e3ee78b628fb9ebd8c3ee197a20fb84bd8fdee3af62f7b8ee58ddee1056277b855d8edee13f62b7b84968cdee2c86237b85be85fda7af70c0116bdc29346af70add12bdc90ec72f71dcb14bdc572c62f71f2b10bdc286c7cf7169b173dc596c6cf717db133dc2aec74f7092d153dc34b464f727bb113dc2a6478f72aa5163dc228468f71d81123dc30e470f71e8f143dc5ce460f72fbb103dc55dc7f770b99195d4beee19ca37bb8588886ea4f770c011dddc339457770b1119ddc31a447772cbb1eddc76045b7715691addc7a3c4b7717391cddc5e64537732bb18ddc55dc43772bf51f5dc7d745d77157b1b5dc5f2c4d770b2b1d5dc206c55771de10b8c4caee13c222bb93a28f2ee4cea260c965dc200469770c01125dc313471770d41145dc5e9461770b41105dcc8ec7e771577179dc2e646e7709e1139dc564476772675159dc594c66771ecd119dc224c7a770ca5169dc7c4c6a770853129dc5fcc72771581149dc204462770921109dc5a547c771fd1171dc28c46c77080d131dc5f3c74771e8f151dc240c3e69323b95fa888ee3eba3c3b8fd48b0ee2af6343b966c8346248770a4d1c1dc339450770d2b181dc2bac40771feb1fedc29ec5fb7097b1bedc5bec4fb70abd1dedc590c57b70a4319edc5eb447b7092d1eedc33745bb716bb1aedc5f2c4bb709eb1cedc586c53b721db18edc240c2f9d21db86008fb6e19ca2edb85888db6e3d1e26db8b9c8eb6e4eb62adb854c8cb6e734a22db8bf08f36e3b022cdb8ef08d36e123224db8bcc8e36e2d5228db84c88c36e53ba20db8b298fd6e13d22f5b84498dd6e1516260c93adc300476b70ce515adc2c4466b70c6911adc5da47ab71d8116adce96c6ab71de112adc5df472b7091914adc5e6462b71dcf10adc5aa47cb70ab5172dcc2146cb73e8b132dc30c447f13a5b86008a96e3b0222f8992dc32f444b717ed05214f16e4c562c5b8b018d16e1486245b84fd8e16e1056285b8ebd89c2a60b70a4d102dc28547f372aab17cdc8fd46f37311b13cdc273477370a9d15cdc577467373b2b11cdc25ec7b37157b16cdc75ec6b371dcb12cdc5f2c7337082b14cdc31ac63371deb10cdc5d6c7d371dfb174dc2cac6d3716eb134dc206c753709fb154dc590c65370a43114dc200c79371603164dc30746937081d124dcd46c713717cf144dc300461370943104dc33947e370b11178dc2a8c6e372023138dc2e8c7637157d158dc2e046637)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29ef85f98305263df1f5d10f7cdbbc7ddf17cb1777c7bec66f536ef859589bbe10362c0e9d77cd3bc55df17b91977c311c45df1e671e77c5f5c59df08cf16474d3be6ade24ef8ee38e3be2fce28ef845b8c3be3f9e20ef8b378fdbe107e2f6f869f8ddbe618e0cf693b7c2ad476df082504b24adbe3ebe336f860088dbe126a3d6f859a8b5be2d4217a49ab7c30044adf09711cb7c99bc52df0a4318b7c5bec42df1dcb1f37c31ac5cdf17db1b37c933c7d1d266f85268e9be12862a6f95d78c9be125a226f958b8f1be15762c6f8f5d8d1be3b96246f84158e1be12f6286f8b7d8c1be2cd6206f8bfd8febe3e7a2faf8b218debe15c627af85518eebe2afa312e95d7c250c675f3f2f11d7c772c7b5f0c6b16d7c77ec6b5f2caf12d7c590c735f1efb14d7c27ec635f17cb10d7c20ac7d5f0a071757c75ec6d5f22af1357c5d74755f0aa31557c300c655f24cf10bb48abe12863caf8b318ef3a595f09431a57c2df4495f1e7d1c57c319c515f0aa31857c808c415f0c0304e34fcbe149a2f2f84a18dcbe12f6272f8b7d8ecbe2c862b2f8bd68ccbe16fa232f8f3e8f4be3e7a2d2f85718d4be1546252f84038e4be2c56292f84b58c4be18ce212f85c38808a7c5f0a4d1717c250c6c5f16cf1317c287c745f21f71517c31ac645f166b1117c25ac785f1dcb1617c20ac685f162b1217c25ec705f16fb1417c7aec605f08071017c590c7f9f0a4317e7c24b46f9f17ad13e7c79f4779f20170f9e4af3e149a33cf84a188f3e139a3dcf9c478b73e4d1e35cf96678973e143e39cf90fb8a73e18d631cf84b58873e3b963ecf8b158bb3e12f636cf8b7d89b3e100e3acf8b218ab3e148632cf8bf688b3e10063ccf9ec787cf2599f374f1a67c893c499f1e611c67c5c1c519f16871867c291c419f0d471fa7c589c5e9f1f271d8b4dd3e12e2274f85268ed3e12862b4f86728cd3e11ea234f8f118f53e456e2d4f85218d53e2df6254f8f7d8e53e13f6294f8ee58c53e2f96214f84158f93e2fb62e4f8b3d8d93e3af6264f866e8e93e3ebe2a4f8f9e8c93e3fda09349127c2934789f09431627cb63c689f17ed1227c200c709f16031427c779c609f20231027c31ac7f1f096b17c7c772c6f1f162b13c7c25ec771f16fb15c7c201c671f1f3d11c7c590c7b1f0ba305514b63e1802358f84b88963e1486398f8b7d8a63e3b96318f86358863e2fb63e8f90118ba3e18a2368f8b288b1da4d1f17b91d47c311c551f1e671947c5f5c451f08cf1e47c5b3c591f092f1a47c32bc491f30c70abb4e23e12e2288f84a18c23e40ee208f90078fc3e2af22f0f8b238dc3e2ace270f95878ec3e2c0617ce9587c3004661f0a431187c5bec7a1f1efb1687c772c6a1f17cb1287c572c721f1f2b1487c286c621f17bb1087c2cac7c1f081b1707cb03c6c1f163d1307ca83c741f26b706a04a83e1802320f85888883e3b023c0f868882662581f0c011a07c3394481f0b111c07c5c64501f0d191807c57043bc1200f86008ffde12e22ff7907b8dfde2ec227f784708efde63ee2bf785218cfde2df623f78f7d8f7de3b962df78be58d7de3bf625f78f038e7de103629f79a3b85c6263ef160304e3487de19ce3ef78fa38808a5def0a4d1b7bc31ac4def0a6b1d7bc25ac55ef1dcb197bc5f2c45ef162b1e7bc25ec59ef16fb1a7bc241c49ef08071c7bc290c51ef3477187bc5fb43e7920f785268fdde12862f779f3b8ddde3b96277784bd8edde2df62b7785218cdde2fda237784018f5de2c062d778f9e8d5de11ba257785518e5de100e29778b158c5de12d621778ef38808a7cef0c01173bc25c46cef0c6b133bc5f6c74ef2023153bc314464ef1651113bcb1dc78ef16030ef34b1de166a1de69a3bc250c48ef163d1c3bc237450ef0aa3183bc200c17c5207784b88fede12862fb7847a8dede2f8e27b7915b8eede14862bb78b7d8cede3b9623b78f958f6de14362db78bed8d6de2f7625b785268e6de162229b78eee8c6de4d6e21b786888fade2b322eb7850e8dade126a1f5e935bc3004756f0b69155bc5664656f0aa10b0e48ade2c061f5e9e5bc3004596f09711a5bc2934496f3c2b1c5bc3154516f332b185bcc16c416f39071f9bc8e5c5e6f08e11b9bc9b5c4e6f28371d9bc79b4566f09cd199bcce9c466f39371e9bc8fd45a6f08bb1a9bc30ac4a6f0b7b13854e4de1802293785268c4de162221379b538f8de50ce2e3784208d8de12f626378ebd8e8de3b962a3784158c8de3e562237850d8f0de13f62c3786888d0de148624378eee8e0de183a1598941bc3004606f0a4d101bc33947faf0b1117ebcfd1c6faf358713ebcb51c77af2bf515ebc7d7467af23f511ebc55ec7baf1d7b16ebcda9c6baf17cb12ebc20ac73af0b8114ebc2cac63af081b10ebc27ec7daf1de1176bc7c646daf0c6d0b2149b5e18023ad784b88ab5e149a32d784a188b5e19ca3cd785888b35e2d3a34d7854e8935e125a38d79ae08a35e157630d78b5d8835e3d763f5791fa8bd5e3b9637578be589d5e10563b5786958ad5e15d633578ff588d5e11363d5784bd8b55e1156355784f58955e2c3639578f4d8a55e2cd6315785f58855e2ff63e5790118b95e3bd2365784288995e18a23a5785288a95e1702325784208895e3bc23c5786888b15e7f2e3457845e8915e3e3238578bee8a15e10d2305785518815e2afa0cd89fcbc250c5f2f0a3d1bcbc23744f2f15991dcbc2a8c572f176919cbc280c6989239786008f65e12e22d9785268d65e79ce25978f308e65e2ec2299785848c65e2e0e21978b438fa5e148e2e9786a38da5e2c4e26978f938ea5e4e2e2a978f0e8ca5e2d3a2297854e8f25e125a2c978bcc8d25e11722497855d8e25e2d76289790638c25e3b9620978be58fc5e2b0e2f178ff58dc5e2c363afa938bc845c762f30c70ac34ac5e149a331784a188c5e19ca3d1784968b45e157635178ee58945e14f639178b7d8a45e19ba311785d18590a422f0a4d1f0bc250c5c2f35e71b0bcff9c4c2f2bf51d0bc32f4542f0abd190bc24b4442f) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x57812760c5b14ed830bc52b60c5f14cd8309472360c2d1cf5830b672d60c7d9cd5830c372560c7d3ce5830ccf2960c79bcc583096f2160c7dbcf98309ef2e60c7e04d9830a412660c7734e9831fcd2a60c808cc9830c6b2260c29acf183166b2c60c25acd1831dcb2460c5f2ce183082b2860c58acc1830d2b2060c2bacfe831feb2fa0c25ecde8316fb27a0c22acee8315ab2ba0c27acce83161b23a0c7a6cf6831f5b2da0c241cd683171b25a0c201ce6831de129a0ccc2cc68315af21a0c250cfa830c552ea0d1104da831e1d26a0c5e64ea8308b92aa0ccaecca830b7722a0dc504f28308dd2ca0da904d2830aa324a0c783418dd71418f38945063e3261418b549050613d27e418b999790611666e4191fc9390653ba76418449959063d2666418ab89190618227a4184a99690668f23af2b520c250c94830b113920c28f4a48308dd3120c34f4848315953e20c2a8cb8830d113620c2f8c98830c033a20c280ca8831eb13220c25647f2d444184a19e1062c86584185219a106ef024841a0209c10611ba504185519810618060c6ea020c250cff031f3d2fc0c2b8cdf030aa327c0c55f44bbd7781986382ddaaf031e7133c0c29348f031e433dc0c3394b703710135c0c79d49703097539c0c55d4a7031d7531c0c2dd487030bc73ec0c7f9cbb031f3736c0c20bc9b030a6f3ac0c5f7cab031e3f32c0c808c8b030c6b3cc0c59acb3031e6b34c0c772c9303082b38c0c30aca3030c5b30c0c25ec83031edb3f40c7aecbd030b5b3740c23949d031d7f3b40d8204ad030c753340c56348d030a8d3d40c7a34b5030c1f3540c35549503085f3940c23fca5031f7f3140c31548503177f3e40c2094b9030bff3640c2dfc99031dff3a40c57fca90309ff3240c7bfc890316ff3c40c2bfcb1030cff3440c55fc91030b253840c5a74a1031fad055e582069e024081847b9fc06d6025f018fca9bc0618aa3e4aa780d1c04ee030a9d2b80cda9cce03168d177b51c06149a7b01849696c062d3a3a7eb580c313496030a4d3980c2e64a60309e13180c5644860316533e80c794cba0308933680c2a4c9a030a8b3a80c2fccaa031fe53280c59748a03095d3c80c7b34b2031e6d3480c24b49203169d116f5c4061802510184b898406149a41019e5b9f8063f2a5e01852a9b8062b1a4e018b469d806131a560199bf998061a7a46018b4e9e806153a5a0184969a80615764a018b5d9c8063d7652018ee5988062f96420184159f0061a565c018ff59b00618b64c018aed9d0063cb654018fed990062cd6440193ff9e0063cc258018bb09a00611c248018b839c0062d0e50018523980061a8e40018b138fffe3e4e2fff8fa38dffe2e323b1693ffc25c477ff094315ffcd3fc67ff209f11ffcfb7c7bff2cff16ffcc77c6bff202312ffc23d473ff1dc714ffc5f9c63ff08b710ffc59bc7dff1799177fc997c6dff0c5f137fcabfc75ff084315b74abfe180232ff867288bfe106a3cff97ea85f5259ff0a1f10fb4d3fe12e224ff84a18e3fe2f7228ff8abc8c3fe188e20ff8f338fdfe2fae2f7f84678ddfe2d9e277f84978edfe195e2b7f96078923a66ff2bcf11bfcf8bc7aff3aef16bfc91fc6aff3c7f12bfca9fc72ff2e7f14bfce9fc62ff0c4710bfc799c7cff17d7170f4b9fe3cc2367f8b83899fe2d0e33be9d3fcfefc14992a7f8ee38c9fe2fce227f845b8cefa78ff1d91163fc2c1c68ff1da719df491fe149a387f86a38a1fe2ece307f8467881fe2cde3fbf90118befe2cd637bf841589efe3d763bbf84968aefe3eba369e99dfc3004477f09711edfc29345b7f09431adfcb87c4b7f17991cdfcf4fc537f176118dfc2384437f0b091f5fcff9c5d7f30bf1b5fc24b44d7f0abb1d5fc7aec557f1dcb195fc20ac457f1feb1e5fc5bec597f17fb1a5fc5c64497f0a431c5fc2374517f20af05514c2fe128620bf8fae8fcfe3e7a2f3f8b8c8dcfe3fd6273f840d8ecfe3b962b3f8be58ccfe3bf6233f8f7d8927a7a7f0971169fc29346a7f0943129fcdb7c727f092d149fc2aec627f16bb109fc7aec7c7f1dcb171fc5f2c6c7f082b131fc2aac747f0c5b151fc576c647f16fb111fc56ac787f1e5b161fc7f6c687f166b121fc590c707f0a43141fc827c607f3edf101fcc77c7fbf202317efc23d46fbf0c0113efc339477bf265f15efc317c67bf177d11efcfc7c7bbf1d8116efc7c946bbf0bd10fea4977e19ca39df85888a77e3bc2222a98efc300443bf391f04b84fb7e12ce2edf8fe78808a6dbf1f5d136fcf37c75bf34df156fc259c65bf1fcf116fcda7c40453cdf854f8b37e6d3e209e9a6fc25c449bf09431c6fcde7c51bf08f5186fcfd7c41bf0b7d04874fd7e149a2f5f86728dd7e1622275f8b218ed7e2df62b5f8f7d8cd7e3b96235f8be58f57e2cb62d5f8bed8d57e1656255f840d8e57e3bb6295f932f8c57e18be215f8bea8f97e14da2e5f86928d97e3bc21f18932fc2ad474bf3e8b152fc7d7c64bf1fd1112fccdbc78bf0d35162fc240c68bf08a5122fc5e9470bf084f142fc9dbc60bf17c1102fc30c47f3f08f317cfce7cc71f1379f84a189e7e6d3e3b9f90118ae7e5d3e339f8b2188e7e2df63d9f8f7d8b67e13f6359f8ee58967e2f96399f84158a67e3bf6319f85038867e3af63e9f8b3189c7a5d3f0b7d06334da7e1286269f86358ea7e12d62a9f8ee58ca7e2c56229f84bd8f27e2df62c9f84038d27e3e7a249f8b218e27e1486289f85718c27e3cfa0aa2904fc2a7c77153f1f8bd28bc7e3ebe371f84818ac7a4e3f1f3d1d8fc5f7415452b1f84b88cc7e1286231f90118f47e2d622d1f847a8d47e1a6a1f5e928fc5b041a81391f86288a47e2ca2311f84208847e2f4a3e1f869a8779a5c3f09711b0fc29344c3f09431d0fc5ee4543f1579190fc591c443f092f1e0fc32bc583f09cf1a0fcc7bc483f092d1c0fc2aec503f16bb180fc772c403f17cb1ff7c34ac5fdf0aeb1bf7c7fac4fdf16fb1df7c27ac57df161b19f7c590c47df29db05214f7be3ca62def96c98d7be152625ef8f708e7be3dea) (ReplayFast.packedGroup 6 0x8f324c85034610027f51bca897d46e6a26f51856793d46cea27751866895d463e825250b3a8c2d4c8ea317533da8c224cb6a30a9335a8c2a2c96a31f7324c85cd46100253518b1098d4690a243518b709f54615225d518b299b54612a64d5184499d5463d26555185459954611e64551a4c882b3af2a308012ca8c7ffcd2a3081124a8d2144e2a316e128a8c7d04c2a30acf20a8d4944fca309152f28d6944dca30a932728c7dcceca349912b28c2a2ccca308932328c77ccf4a3170b3928569463ffe6a5185f9929463e1672518afa82f92a4a30c4d3128d814484a309653e28c5934b8a3091d3628c7dcc98a30cf33a28de844a8a30a933228c564c88a317853c28c312cb0a30d4b3428c59f43f05485186689c14658025051844982d4ac0a308012028c3134ff231fff2fc8c5b84df231f4127c8c2594ef2317732bc8c7dcccf230cf323c8de844f72308932dc8c2a4cd723159325c8c5e14e7230a8b29c8c2fccc7231f0b21c8c352cfb231ecd2ec8cc4d4db2315f526c8c7e0ceb230cad060a556462f326591864e91646f4221d64bcc8c278416b95991987c8d702d3231ee5044a52646189a7191989a946463aca619185b290646194a2bd0bf48c334cbd2316d33748c224c9d231e933b48c254cad231799210859a4616ba0c14a348c5e64f9217a91865287b32b5230cd33548c7b4c952308933948c564ca5230a8b3148c33cc8523313505b25f2468e225c918b299b24612a64c9184499d2463d2654918bf999246111644918b699e2461172589184009a246189a48918fff9c2463f62509184389824616a2409196009fc462c425f1184089bc46141a4f118b4a9dc4659d257118b2699c4612da2b84a388c2004f6230c4d2d88c5644d62309912588c5b84e62309e12988c2044c6232c012188c5604fa2308932e88c324cda231d932688c334cea231e332a88c5cccca231e4b2288c2a4cf2230b932c88c234cd223098b2488c22e4e2231fb12888c83ccc2230b312088cd594fc2309e92f08c7ba4dc230ba92708c2764ec2316ad05c1558462d1e661185fb91846140a3a9cbd08c5dccb42308f33508c224c94231e933908c254c84215211845a988462f6a7410a108c5644f82309912e08c5b84d823081116005304669161e70ba08c21bc761554118ac899046132244118f709e04618222c00ac08c5b844c1568118fd89204676e20cf2b808c2004a02336333008c2094802332b33ff0c5b84bfc31ee137f0c86b49fc35e213bf0c5604afc3095333f0c2a948fc31e933df0c23cc4edd5be186009af86149a4be18b629cf863b8a53e185e298f862f8a43e18fe29f786128e5de185b39b7863ece4de1861b9d7863e9e55e18f379978612de45e18fb79e78613de59e18fc09a7863b9a49e18fe69c786661651e1a0f0987863b72080ea0f0d3b84fdc36ee12f70c31542b5d6ee1bbc0856ba9dc30c4d3b70c2fa4adc360e13370c78748dc315af3d70c3154b5c317993570c22e495c348e13970c5644a5c326753170c794c85c309533e70cc7d4b9c30a933670c7a4c99c30a253a70c2fcca9c308b33270c23cc89c309e93c70c7ba4b1c315653470c5bb442b148e18b709c3863dc250e1938689a32c1c309432070c56bcfec30c552fb0d7a84dec34da127b0d1d84eec30baf2bb0c2954cec32df9168251d86b6c27b61867c8203ab6c3097135b0c250c96c30ce539b0df184a6c3466131b0c2b1486c35e613eb0c772cbac30c3b36b0c2cec9ac316fb3ab0c2e34aac30a4332b0c7fd48ac31ee33cb0c2a8cb2c3340534b0c2fec92c31f4938b0c5814a2c317cb30b0c7f6c82c30cfb3f30c34d419055e6184b89b98612864e6186359d9863bf656618f8499986160a0aa2a330c250cf4c31d9b2d30c5e6cd4c31dcb2530c20ace4c31dfb2930c27ecc4c30aa32130d810414857c6184a19718611126c61bbd0931863b9674618efd95186a7426461855191186158a78618bcd9618610b668618415921862c56706184fd9418619766061852190186171a7fa1850197e8617ea6fa18ac793e862e725120bbd0c2cecaf4316fb33d0c2e348f430a433dd0c2fd4b743512135d0c5ce497430c6f39d0c240c2b1d53a184a198e862fb643a18efd9f68615465da18f719b686126a0c6ea6d0c250ceb430c232ad0c27e4cb435c2122d0d2884f34316432cd0c7becd34309fb24d0c5f2ce343082b28d0cb554c343090515e05068614aa7ea1979282af2bd4309713750c250c9d4357c13b50db084ad431ff13350c22248d4370a13d50cf104b543082b3550c27ec954316433950c290ca54316e33150d7084854309433e50c2a8cb9431dfb3650c772c99431d9b3a50c2ceca9430ac53250c213489430bf53c50da284b143327905d75a286a24248a18b9c8b162e1431e712850c250cc1430a552050c2234fe430baf2f90d2884de4376212790c290cee4316e32b90c2a8cce431dfb2390c2fecf6431dcb2d90c5f2cd64315db2590c24ece6431f0d2990c240cc643158f2190c5ce4fa4351212e90c7f54da431e512690c5e64ea435e212a90c594cca4309532290c224cf2431e932c90c574cd24316d32490c5fc4e2430c310ed8544863f5e6121855a904865b267e218bcc978862b226e2184c8938862dc22eb2bb10c250cac4316fb3310c27ec8c431dcb3d10c20acb4431dfb3510c5e6c68414a21846e9c886b84252218b21988862cc642218f7d9f0862f960a06ae10c55f4101d6c2184b893086f382742184a19508618d6642184b5910863b9678218b15960861a5668218575920863fd670218ecd9408612f660218b7d90086100e7fc1856297f062c866fc1852193f063bc677c1971a90102af83097133e0c7be48f8309f93de0c33e4b78365c135e0c223497833bc139e0c7c24a7830c6b31e0c772c87830aab3ee0c576cbb83177b36e0c5bec9b830bd13ae0c590cab831fd50f7e5970612e245c19eb09e70677821f08ace0c3004d3830a4d24e0c3394e3830b1128e0c7914c3830d4520e0c7d14fd831fc92f60c30a4dd83))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x49498f419c52611a6514985999852618e641498b269f9263c625e4985ec825a2dc931e532724c254cec9331f52b24c2a4ccc931e932324c2894f4930bf32d24c22ccd49315652524c27a4e4930ca510ac54926189a62498fff90926154a7c4984089712613226c498b29931261aa67449ac6895126112664498ac99112610a678498fa99612610e668498bf992126111670498545941262ae66049850690126626a7f89842297e262d2a6f898ab293e263d067789861295e263d9a6789847691e2612427b898eec824c2b7130d3935c4c216497130cb939c4c5abca71316752ec458e262df243898abe8598afb1309e1060c576263ffe6d89859c936262d1e758985fb95626e1126589af44916262ca6798984a996626112669898f4992626151671898585946264c1a6189b14490626154a7e8993c185592bd1315913744c26449d1309e13b44c5f84ad1309773344c33e48d130a053d44c2b14b5133a9d3544c766c9513169d3944c78f4a5131dcb1dcc58a261a664289a1089f22658025c898f299b22612a64c8985129d226152654898f49992262aca448985f99e2261166588986529a22642b2488984b485ba2e1130c4d2844dbc24c11356712044c9834fe1357312f84d06443ac96f09855293c26102277098eb295c261322670992a2898328e1308593d84d37c4b6134b093584c7ed4179d4b09ae849cc262b720bf6a984d0824c61362092184d59c4fa13417124c8574262f326d09a084934261972750985679542618aa6509864e914264e8a790984bb96426e81269098f6792426594a7109979294426834261099b62898d282131e1d3f04c2b3cbc130cb933045b826196a4e0985e79d826ad6215ceab04c778c5a016609862a918264e8a7a0984bb96826e8126a098f6792826594a72099792948264daa0bceb104dc6c4841308013e04c9264b81308213604c7594981326690f745d026f4225409ac049902693224409aac89e026154a5670ac04c32d4d0130bcf2404c573ce01356b12804c2cecc013173b2004c7cecffe30cbb2ff8c772cdfe317cb27f8c20acefe3162b2bf8c572ccfe30b1b23f8c326cf7e31fab2df8c216cd7e30bf725f8c3004e7e30cf929f8c7744c7e30c7121f8c59c4fbe338212ef8c2c84dbe317a906a0537c6149a75f18b57957c6177265f18b3a917c6c1e279f18f67967c610aa69f18bcc927c6e56271f1859c947c62d1e61f185fb907c6a5e27ef18b4e97bc6153a6ef1849693bc66b8276f18f5d95bc6109a66f18fc691bc610567af1850296bc657826af18b868cba295e30a253978c5974182952f1b27898bc647da42f18b029f3c6457209faae78c2134d9e31f8d2678cf104e9e316c92a78c5c34578164f184a1913c647da78f184fd963c6105668f18f9d923c63af670f18426943c66b521f8cb078cbc9481e33b2b3fb8ceaacbee3169d1b405bdc62b624f71a8d89ddc63d9e5771852a99dc611724771adb89edc618aa0aceadb8c2164d6e34c7125b8c5abce6e359c129b8d35c4c6e33b0b21b8cbc94fae33b2b2eb8cda04dae3169d1e92535c6116a75719652955c65e4a65719d95915c66daa79719b40965c6156a69718b4e925c62b9e717195ca945c6197a617185ee8bb9282e317733f38c23ccbce308933738c7a4c9ce32c013b38c254c693156718400999c61516467184c59e9c611265a7185c99a9c62ca64a718ec98b262e4e30b5d0ef2549c6100262718b69909c611e67c718fd8971c62c421d64b638c33b42b494c7185269d1c62f3254718fee991c6fb62447196529e1c65e4a5871865e9a1c6117a48718f0e9c1c62b5a507193a2981c67f6a407185679fec6125a5fb184bb9bec62dc24fb185f69dec63bda57b1846e99ec663ea47b193229eec613225bb18ee59aec6179e4bb18bf09cec6167653b18b0698ec67d0a43b18f2287e32fb6308012ed8c22d4db630acf26d8c3274eb633fb52ad8c5b84cb6371b122d8cc7d4f36324992cd8c2644d3631d6524d8c7f04d02171b1989c82002a3630a1530d8c2154836364b13f58c5e64b5615eb186269bac616da4eb18ab687762ed6315f5060a55ac63f1a66b1842691ac6121a7ab18f068d012b56308b93558dcac495631eb505675cac62ffe52b18fff98ac641e642b184499f2c684225cb186a99b2c62b264cb18ab99d2c6139654b1860982112c96346912258c573cf16308b92c58c2164d16362d12458c5abce1632a0b2858d6704c1635d312058c5b84fe630acf2f98c2894de637b312798c224cee630a8b2b98c5e64ce63260d2398de84416c97b318fff96cc62ca66b318bb992cc63be673318b8594cc61522633184b290cc62bea7d31848a82f92ba6356d13698d7b449a631fd13a98c2b3caa637bd13298d64c48a6308933c98c5e6441e5593184009a4c6180249318fff9c4c6111651319600984c62f82413184089f8c614625e318b109b8c62d1e4e3185e79d8c6141a56318481998c6afa2463185219e8c62df65a318f7d9a8c613f64a318ee59c8c62f9652318415988c62b964231858d9f0c62d365c318b2d9b0c62fb64c31855d9d0c63bb654318bcd990c61a82443185269e0c659d2583185029a0c6698a48318f369c0c6158a50318f2c980c616b2403186ac9ff46125a5fd18bd29bf461a4a4fd18f9a9df46111a0a34abe8c7874cfa31d6523e8c5e64f4217bd1840096f462f326bd1bd0892f4641e673d1844994f46580263d1aee890f462c427dd18f0e87592bba3080136e8c7ffc9ba317f33ae8c222caba32c0132e8c20448ba30a313ce8c5884b3a3168f34e8c2f3c93a30a0d38e8c240ca3a3169530e8c290c83a30add3f68ccbcc13f55ed1bf4887ec2dda30c4d2768c5a54eda308ed167455b46137266d18b4791b462f327ad1907996b4611266ad1843992b46580272d1851894b4614d215d8b168dfa4485a31fb13e68d034410e15cd184a19b34616764cd184bd9d3463f1a54d1842699346197a44d184f19e346121a3404ac68c594cd1a309532468c224ce1a31e932868c2a2cc1a3) (ReplayFast.packedGroup 6 0x7f998ebd97e66171a6f998f9e93e66101a7799856e87c52af33080133ccc31348f331e433dccda664b7331d9d35ccc5e7497331f9d39ccc5bdca7330b9931ccc2784873315913eccc594cbb331e5336ccc224c9b330a933accc7c4cab331db332ccc2fcc8b3315813cccc2064b33308c10bf25a666b2324999a8cc98862e3331e1d260c54666100261998626906663c867e998bff97a6617326e9984f093a66ace276998ac895a662ca666998f2991a6612a67a99844996a6615266a998f4992a663e2672998ae994a661a6662998b5990a6610e67c998eb9972662fe66c998fc5932663f2674998ba9952663b6664998f0591266116678998ac0962662bd26899b90c922663d9a70998f5e94266137a60998ade9026619867f198f6e97c663ce26f198f5493c6613d27719857495c663fd26719840c91c663c3a7b1984b496c662e0a6b1985bc92c66b652731985ec94c662fe263198ecf90c662c927d19862497466dda26d19854a93466134a75198b729546613ca651986329146619827919856a87d42b2330801348cc3134923317ff388cc31fca23309f7308cc2e64823309e13f0cd59c4bc331591370cc7b349c3316533b0cc794cac330893330cc2a4c8c331f133d0cc5accb4331db3350cc5604943315e9390cc2574a4331da9040c588662bee42198bcc9f066e3525c19ab389b06688324c198bbb9d06691c25419973a99066dc921590a20cc98342eed7819852696066128668198521920662c8670198b019406618066019984f824b2803309433ff4c290cbfd31e3537f4c300c9fd32af905c65dfa6116257e98486834d2cfd30aa523f4c2004f7d317ff2df4d2ba4d7d3171d25f4c2194e7d3313529f4c2a2cc7d31e8b21f4c262cfbd308932ef4c7a4cdbd30b9326f4c594cebd31df32af4c2e2ccbd309f322f4c764cf3d315812cf4c5b84d3d30a9124f4dbba4e3d328333f74547a63f6a081eb0f4c207c83d30bb50ff75fba6a0525ee985ae85f92ddd3091521d453ba62bf21f88bb74c250cadd31d7b3374c5fec8dd30cbd3d74c2af4b5d317dd171a5aba6c4d20c4ca574c2004e5d30c4d2974dcb24c5d31ecd2174c3094f9d30b652e74c5dccd9d31f732674c23cce9d30cf32a74dc6a4c9d308932274c2a4cf1d31e932c74c564cd1d317852474c7c4ce1d30bf32874c254cc1d30d4b2074c7e0cfed315812fb4c32b4ded316e12ab453da63fba7769852a832f2aed30d1933b4c22643e7947698b7085f92f6d309432db4c7f74d6d30a5525b4caaace6d3084d29b4c32f4c6d31d7b21b4cfc14fad3082b2eb4c5e8c40c96d6984a1935a613327569a76482b12aad30a9132b4de0a42fc9456984a19e5a62f3659698ebd9a5a62ff6496985629c5a63e7a51698b7c8ec7ac2d30c4d20b4c790cfcd31d9d2f34c7e74dcd316f72734c7a7cecd30b992b34c2784ccd30c192334cbe54cb517a698bd182a8ab4d30a4d3534c7aec94d309fb3934c24b4a4d316030521589a61732426984f09f1a64cea5c698ac89b1a63d9a4c698b299d1a63ca6546984ae991a61126446985499e1a62d6658698ed99a1a62bd27d88a434c2004e0d30c4d2834c7c4cc0d30a8b2034c5604ff5309250f6657ea6189a6fa9861293ea63f4a77a9855299ea2af530aa5396459ea6e5921ecca3d4c7cecf7531f8d2dd4c2134d7533c4125d4c2414b5e173a9857094ea673e663a98424994a287530c4d3ed4c7b34bb530a8b36d4c224c9b531df33ad4d40a4a55155a984fa87a22cb534c1122d4c5644f35316e11ac6566a6158a69a984fc82a8a93530c0305515c6a62ee651a98479986a6112641a98f499faa62ba65ea984a99baa698224ea98ac89daa6132256a99a3c99aa63dc23af2a354c7ed42bbd7aa98ee596aa62b960d40b554c7ffc955308df3954c21d412ad52a98bff98aa62ca642a98ef99f2a617165ca985489b2a616ba54c8a654c7f74e9530a550aca552a63ffe64a984df912a6b652179ebc54c338c104558a9846e9a2a613f248a9a8948f482e15309510ed8542a6189a60a98f21902a618227f2985a497ca6181a6f298b0a93ca6a05277298bf295ca63b3a0822b394c2a4c3ca5472984969eca614aa2ca4ad94c2954d6531fdd2594cbc94197973298fff94ca63d6e632998d490ca614aa0d36be94c3134ba531e433694c7ffc9a531d9d3a94c5d0caa5315f50ef2594a6183645298bcd9e4a63af659299da09a4a611ba492984fc9c4a62e3251298f9e984a611320ac4a094c27f4fc5309032f14c77642b1d6e298521938a62e6a76298b7d958a63b9617dab314c29348c5316fb3d14c27ecb4531dcb3514c20ac94530abb3914c75eca453092d3114c77743e79422984009f0a63ce25c298fff9b0a62fe24c298afa9d0a617a65429846a990a63d26442986608f912f05309152c14c7d94d05315a52414c7bcce0530a9305b9540a63c8660298bf2900a613460be4bfe4c79c4bf931e4337e4c5ffc9f931fff3be4c5ee4af931fb933e4c21e48f930c793de4c291cb793096735e4c2f5c97931fd739e4c5d3ca7931f4f31e4c7f3c87930c2f3ee4c58bcbb931e2f36e4c2cbc9b931f2f3ae4c22bcab93177132e4c33c48b9308c33ce4c7b0cb393171334e4dbdc49393159738e4c28a4a393470930e4c7e5483930a553f64c7b3cbd930acf3764c5e64de914ec984fc8ec7aed9316e12b64c2894cd930a912364cdd042ac97ac9847682482b5930ac53564c241476814ac985068e3a2e59308012964c2a2cc593098b2164c224cf9930b932e64c5dccd9931d932664c2d94e9930a250ac055326122a17e4b264c3134899317ff3c64c7ffcb193164d3464c3294919315653864c7dcca1930a933064c2fcc81931f0b3fa4c5e2cbe9315f533485bd26f4224f49adc49dd26e5625749a92499d26ace24749a4c89ed26626a5b4984009ad26189a4b4993a29cd26dc9253498ac898d26842243498b709f52611265d498ac09b5263c664d498b999d52612e655498649995263dd2454984f49e526108a594985499a5261752)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc4d2f42c7ffcdd0b15812742cae14ed0b0a692b42c5ab4cd0b0aad2342c7ab4f50b24fd2d42c7e0cd50b0c152542c7bd4136972858f8994a162d266285844990a163d267c858b299721617a66c859c1987a42990b08013a42c7ffca90b17e13242c2044890b0c113c42d3c14b10b15813442c7c4c910b16933842c224ca10b1e933042c594c810b0bd33f82ce0ccbe0b65a93782c29842c3d4f0586269dc163ffe5705867299c161622470585a09ec162f425b05a0029ac1647f24b0584f49cc163dd253058ad498c163d9a430586879f4162cd25d05867c9b416189e4d0585029d416158a55058bcd994163f36450584159e41618565905a5bc9a41615b6490585bd9c4163eba51058b2a82af2c20b76052082c3044fc0b6e052f02c5e845d896e058fff93816d80a161ebb02d4814ac0b38333302c574c8c0b0bd33d02c224cb40b1e933502c594c940b16933902cae942d2152058f48988164e8a42058b299f01653522ba4ae02c20ac8ad16c058530930164e8a740598fa950163b926405975985a42880b6ff928025e016626a580584c59a0164cea480585c99c0163b2655f8a802c7ffcc00b0c9d0b0f500164cea7ff98b7097fe63dc2270cb7fcd6ca49ff37af93bfcd2be4aff36af933fcd6be48ff346f93dfcdcfe4b7f34bf935fcc2154a7f14bf9864e85fbae7f30c9d056754fe6193a79f8b1fcc29c487f316c106385f7e6dad25df986229b7e61a0a4df996079d7e62c7a40f8aafcc2004cbf31da122fcc7e842b0179f9858f967e63c3e69f99ab2927e62f3271f98545947e63d1661f984c5907e611267ef98f4997be617266ef98b2993be617a676f98ec995be6706666f995d2996a28df30c9d060f5ebe6193a09aead7cc32742c6d6af9864e85d1a95f30c9d04735cbe6100252f9862698be63d8a42f984e29f3e62b8a5478ae7cc2004d9f30c4d267cc7b14e9f309c52a7cc5714c9f31d77227cc2e64f1f358792c7cc5724d1f33833247cc774ce1f30a93287cc7fccc1f30c8b291c503e612867f79863597de612d66f798ee593de62c56777984bd95de6100e4178b3bcc29348ef3092d3dbcc2674b6f30abb35bcc772c10f54b7986009cde6149a537984a198de63f9643798f5d9f5e63f765d7986a09b5e6125a4d7985b49d5e6174a55798eee995e62b3245798b0e9e5e6143659798b0d9a5e61a0649798ee59c5e62f96517984bd985e617f64179971a87cf2fcf31da12f3cc2a94dcf30c25273ccc4d4cd9176798b2c959e62b1e6679a094919e615626e28bd3cc59acb4f308eb27dc5a9e6189a4a798ae99c9e617a652798be9989e6112642798f499f1e62b265c798ad99b1e63d164c7984d99d1e694321eccaa3cc2f94c8f317e5223cc2bd4f0f3165d202c561e63d2268798b29921e63ca670798449941e6152660798bf9901e611167fb98ba597ee617e66fb9b02c948e29f731e713bdcc25c4af7317e133dcc3044c97147b984009eee6189a5bb9b35c9aee62d8a4bb984a39cee63e9e53b98fb798ee613de43b985bb9f6e617325db984f09b6e62b224db9933a9d6e62ca655b98f29996e612a645b984499e6e6152659b98f499a6e63e2649b98b599c6e63b6651b98459986e62b0241b98af49fae6e4325eb9ac9c87b32dd73160d275cc7f74ed730a552b5cc89e4995166b9840091ae6189a7ab98bff96ae6d8726ab986a692ae6169a72b98ba694ae6c17262b984c390ae612ee7cb984fb972e62dae6cb98bbb932e6f47274b98fbb952e685b258b8b25cc5fc4897374d93c5cc22243e1158b98bcc9a2e6163a48b98ac89c2e64cea50b9b8d49b922c1730801205cc2e64fe7309e12f9cc5644de731653279cc254cee7308932b9cc7a4cce731f13239cc5fccf673088b2d9cc22ccd6735139259cd64e42b01733984b894ce6128663398b3590ce63e767d398bfd974e6171a6d398551934e62fea753990f88af02aa730c11329cc30342d2945398bbc9e4e61aba0c18ac9cc3134d2732745249cc7aa4e2730b6d0574544e6100261398f38904e62ffe7e398ab0978e616c26e398543938e6124e76398478958e62e8e6639b91c918e6118e7a39852a968e62c1a6a399792928e650b23ad4b91cc3294a4731e43311cc7ffc847308953e1cc3254b8731f6305065b0e610024c398f389d0e6189a5439b5ec990e61502443984b09e0e62ac258398eb09a0e616c2483986139c0e6164e503984c3980e61522403985cc9ff662ca65fd98f299bf6611264fd985499df66151657d98ed999f6617e647d98f669ef6612ba5bd991ec82062d7b30c4d25ecc790ce7b37fc929ecdfd64c7b31dbd21ecd7764fbb368d90b7b57766b1b26dd9ac8c93766d1b275d9a96c957663c3a65d98bbb9176693b279d98bcc967664cea69d9b8d49c66293b3080138ecc3134a3b316e130ecc7b8483b315813f6cc7c4cbdb30c93376cc764c9db308933b6cc2a4cadb30b93336cc5dcc8db30b733d6cc262cb5b31ecd356cc309495b31565396cdb3642b4952d9ad9498b6699b21f76a16cc5b84f9b31ee12e6cc5604d9b3179910d6533662f3278d8ba6cc2414a9b308b1326cc24343d9144d98f0682a8af1b350d932d4563663aee68d985cc9236613c270d98ac8943662ca660d984499036617660a58bfacc2004beb30c4d37acc790c9eb317ff3bacd5e64aeb31ec533acc27148eb315c53dacc2dbcb6b30cef35acc5bbc96b31d7739acc2e64a6b309e131acc564486b316533eacc794cbab3095336acc224c9ab30a933aacc7a4caab31f5332acc574c8ab316b33cacc21ccb2b317f334acc5d2c92b31db338acc2fcca2b308f330acc57a482b317e53f2cd40a4bcb30be5372cc59749cb308233b2cc2bd4acb37a59332cc78748cb3156504d75e9663ce25a59ad949a9663b5e4a59a02c9c966105652598fd598966c0b242598f189f1662fe25c5985bc9b1663dea4c598ff49d1662f5e54598ffb991663ba2445986389e1661562585984c79a166135e48598ffc9c1662aca5059847485762c0b30c111720501663e76) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ebb214ac2eecf92b1f7b2e4ac29c4d92b1671264ac32c4e92b0d412a4ac5744c92b0bc1224ac7704f12b0ad12c4ac2744d12b1f09244ac31ace12b1dcb284ac7facc12b6715204ac7b34fe2b1e6d2f8ac24b4de2b1f5d278ac59b4ee2b1f192b8ac7e8c15f967158fff91c561a5a7b15ae7296c563f066b1584da92c562c4a7315860094c5612e26315852690c563c867d15b9d49745610566d158fe5934563f5675158f5d9545614e265158b3891456125a79158658964563ca269158eee924561a82711584ea9445615a261158b7a904563e127e158411978563cc640f8b70ac20049c2b0c4d3b0ac5e64ac2b0cb9330aca7748c2b40053d0ac86b4b42b09e9350ac7ba4942b1581390ac2884a42b1e21310ac79a4842b0a693e0ac7b34b82b277d360ac3134982b1e433a0ac5724a82b1f85320ace0cc882b15d33c0ac774cb02b0bd3340ac224c902b0a93380ac7a4ca02b0b53300ac582c802b090b3ff2c792cbfcb1ff337f2c322c9fcb0c0b3bf2d48e4afcb15e533f2c7b948fcb6be53df2c7af4b7cb09bd0ec15af96189a4be58fff9cf963d9a53e584aa98f962d5a43e58ba89f7963f065de584ea826d2dbcb5ee526f2c5724ebcb38332af2c2244cbcb39f322f2c574cf3cb1dd32cf2c2a94d3cb089324f2c2a4ce3cb177328f2c7fccc3cb0c8b20f2c5594fdcb1ee5291c57b9610026ee5862693b963c8676e5be7295b96173a66e58bce91b962f327ae5853096b9613226ae590d692b962ca672e58ac094b96112662e5855290b962fe60c94be72c2984a9c95ce58f219b39610fa4ce584119d39611f239c4aa72c5e64d6c964e58626913962ffe78e58f66963962d1668e58549923963fe670e5864594396109660e5844a90396192a7f65a91c97d96181a1edcb7b2c32d46fa94f658bee9dd961a0a0998abb2c79c4cecb0c4d23b2c2254f6cb0c952db2c5924f5916b65840092d963ce27365862694d962ffe63659ac690d9613227d65b8d497596435a6d658bf8935962ca675658ac0955961126656585529159610a679658bf9965963f1669658ab2925963dca7165844a94596192a61658b2490596181a7e659b4e82482bccb08113732c304473e54e6584009d996d88a56658bcc9999619724665a4d29e9963b925a658fc29a996110a4a659c199c9962ba652658ee99899617a642658fe99f19611265c6585499b1963d264c6585c99d1962ca654658b99991962ee644658ef99e196121658658b859a196171648658f259c1962d9650658b49981963d16406584659fe96574a5fa584f49be963dd24fa58b489de965d6657a5846099e96e74a47a58ab29ee9616ca5ba5865a9ae96122a4ba5be948e112e74b0c4d29d2c790cc74b1fff21d2c2c7cfb4b1e1f2ed2c8564db4b384526d2c2bb4eb4b08ed2ad2c3454cb4b178322d2c760cf34b0ce32cd2c26d4d34b0c7d041152696100271a5aae294696c84a61a58f0f90696c24a7ea58bf097a9610226ea5860893a968d4a76a595d295a962b0266a5ac5299ae28d4b0c013d52c7c4cb54b16933552c224c954b1e933952c594ca54b0bd33152c5644854b7a793e52c7a84b94b082b3652c7f2c994b1fab3a52c29c4a94b16713252c32c4894b0d413c52c2744181d58a586269a2963ffe48a586729c296168250a58bd098296800a40a5b2d49fc9647f25f258b299bc9612a64f2584f49dc963dd25725844999c963d2647258b549ec962b525b258ae99ac962e964b2585859cc96129653258f6698c96f4f243259aea9f4962cd25d2585769b49610564d259a2c9d4962f0655258ec19949614b6452585dd9e49696f2592584da9a4963f7a49258fae9c4962eaa51258b92859b2c24b08012092c3134fc4b17ff2f12c7ffcdc4b72852712c7a44ec4b76052b12cae94cc4b16532312c794cf44b09532d12d0014d44b29dd2512c224ce44b0a932912c7a4cc44b09e92112c7ba4f84b174b2e12c2fccd84b178b2612c2c2ce84b094b2a12cd754ab0964258400910963ce278258626960963c8668258fff9209614c27025a00294096cb526025b8d4900962ca67fc58f2997f16dc926fc5844993f16152677c58ece95f162f3a67c58ba191f163e267bc58bf996f1611166bc585f992f163e1673c58ff294f162fca63c5841290f16144a7dc58afa977162b026dc58ab893716102275c58552948e2ab8b0c4d32e2c790c8b8b17ff3ce2c7af4b38b09bd34e2c76f4938b09c338e2c7934a38b0b4d30e2c2d0c838b0cc33f62c2c7cbd8b0a613762d96a49d8b71a93b62c594cad8b1e533362c254c8d8b08933d62c2a4cb58b1e933562c7d4c958b0d333962c5acca58b08733162c5fcc858b1f8b3e62c24ccb98b1db33662c2fcc998b1f0b3a62c5e2ca98b08b33262c252c898b15e93c62c7b74b18b09e93462c7ba4918b0b833862c760ca18b0cb53062c3214818b1e853fa2d4d14be8b0b5d37a2c2ea49e8b08013ba2c79c4ae8b1fff33a2c28048e8b0a253da2c25a4b68b0c1535a2c2f64968b15f539a2c55c43c61534585f498d1618324345a3dc9f51610225d4585529b5162aca4d458b7283252ea8b1f852aa2c5614ca8b383322a2ca24c3b0579458ab296516122a6945a8149c942928b080138a2c7724a28b168530a2ce0cc828b15d33f22c2f4cbc8b17d33722c224c9c8b1e933b22c564cac8b16533322c56cc8c8b17733d22c5a4cb48b09b33522d57e4948b15e93922c5a44a48b2eb33122c7fa4848b6a793e22c2304b88b0ca50ab25b1163ffe4c45845f9d1162d7e54458bcc991161002444586269e1162ffe58458fff9a11619724845b0829c11615ee5045a64298116e50a404595d29fe16800a5f858b489be1653ba4f858b299de163ca6578584a999e1613d247858f749ee1611265b8585499ae163d264b858ae99ce162e96538585f998e162f16438584799f61616165d8584a59b61670664d859aea9d616dc925585a0c29961642b245858ad49e6161182598585769a6162f0649858ec19c616136a5185863e986163eaa6690a0c2c2004fd0b) (ReplayFast.packedGroup 6 0x470d85c69ec363e7a5b0d8f869ac363bba4b0d849d9cc36125a530d8be585aeac61b0cfb2186c7f2cfa1b1ebb225a5743612866d0d8bcc93436800a750db19a954361056650d8fe5914363d56790d8ed5964363f56690d8af5924362e36710d84cd944363d76610d857d9043613f67e0db9fa97836901a6e0db67a938363dd2760d84f4958362eee660d8634918362d527a0da60696836c7ea6a0d850d928362c36720d8ee5948362f96620d8ff5908363b367c0d84bd9703617f66c0dac5482a8a981b17dd3a06c3414a81b15993206c286c881b1dcb3c06c766cb01b0ac53406c33e4181d480d865c9c0361672500d8f8f980363b1e400d91f68303affeb09712ffadb3d4dfeb1ee927fac5ddcefeb0c692bfac5664cfeb0a1b23fac586cf7eb1dcb2dfac5f2cd7eb1d9b25fac29ac7b0973f591fc94fd6182229dcb1fac25c487eb09433efad99d4bbeb0c4536fac28149beb09053afacd164abeb0b3932fad35d48beb74f53cfadb3d4b3eb177734fad7bd493eb0b3b38fac772ca3eb0c6b30fac77ec83eb1f093f7ade3d415455ef584b89bbd6171a4ef58fc69dbd65aaa56f58ec499bd62f9646f58f849ebd617365af586359abd612d64af5a07c9cbd63b9652f58b1598bd6113242f586959f3d63fd65cf584039f7e2d9eb2745267ac7724b6e974f58600953d618e264f58b38913d6164209b0bc7ac2934b1eb17f5347ac237491eb0b8d387ac5ceca1eb08bb307ac5f2c81eb0c2b3fbac206cbeeb0a0737bac2dec9eeb16633bbac7cf4aeeb1ddd33bac22648eeb092d3dbac31b41a315b7584f09add6ec0a4b7586089cdd65d8a3f0ca9bac78ecc6eb093b21bac772cfaeb17cb2ebac2cecdaeb2d5505c6535d61002757584b8955d6189a65758406915d63e1a7975950c965d61276697591fc925d62f9671758f74945d613d261758535905d614d27e758b34979d63e126e758f66939d6111276758ad4959d6435a1580b33ac25c48ceb09433d3ad12d4b4eb1f1f353ac32e494eb4db5393ac2a8ca4eb77b5313ad91d484eb1f0d3e3ac78ecb8eb093b363ac772c98eb17cb3a3ac766ca8eb0a6b201a591d6c0ea447585629e1d617365875842d9a1d62f9648758b159c1d65aaa5075865d82e32c0eb0971203ac250cff6b0a632fdac57e4df6b0b8d27dac8b043e1177b5862695ed6149a67b5842491ed647f27bb58f7496ed618d26bb58acc92ed63bba73b5849694ed63e0663b5869690ed63d9a7db58b34976d63b1e6db58f98824e29b6b0c4d3adac2934ab6b1dfb32dac2fec8b6b1ffb3cdac201cb36b1dcb34dac5f2c936b0c2b38dac58aca36b1d9b30dac2cec836b093b3f5ac5facbd6b096b375ac2b149d6b74b53b5ac2124ad6b23f9335ac7ba48d6b0c693d5ac2a64b56b1599355ac77a4956b1ddd395ac33e4a56b092d315ac7c0c856b1e593e5ac34b4b96b0a39365ac7b34996b16690ec75d2d612e254b58f86992d6a66a1f08a25ac25c4f16b0a4d2c5ac250cd16b1643245ac290ce16b4a35285ad78d4c16b092d205ac79f4fe6b17ad2f9ac2a8cde6b369f279ac77ecee6b0bfb2b9ac7c24ce6b1dcb239ac5f2cf66b1d9b2d9ac2cecd66b093b259ac2b14e66b1f0d299ac5e241719633584a190cd617d67d358f0d974d62f366d35869d934d63af675358bfd954d6e26a6535b99c914d6154679358f86964d6120a69358607924d62df20ac4b89ac5f74a26b0d05309ad3d94826b1f3d3f1ace6a415895e3584b89b8d63fe24e3584829d8d6e46a56358f98998d62e624635a51a9e8d619065a358bb49a8d62fba1598a51ac90dc149972358600948d6149a62358538908d618e27c358b60970d61a826c358b90930d62b3274358eee950d6125a6435b41a910d616fa17d0bc1ac590cb06b1fa305625a0d6149a48358f5d8832ae06b16690f74540d62d22603585c282a42806b1f093feac57e415895fd5bbea9bf563ffe4fd5abea830baefab67d52beac7ed4b7a967d58fff91f563f8e7bd5840b9cf52b7ab1ec735eac579c97ab0bcf39eadca14abf153d5a9aa9fe52c7ab0ad106a050f563cc67dd58b6e977564f4a7338b6eac31349bab17993aeac32e4abab169132eac594c8bab1e533ceac254cb3ab58d134eac224c93ab0a9338eac7a4ca3ab0cb530eac34cc83ab16b33f6ac2a2cbdab174b376ac24cc9dab1db33b6ac2fccadab1f0b336ac312c8dab08b33d6ac23ccb5ab094b356ac7b9c95ab15e9396acd754a5ab09e9316ac7ba485ab16a93e6ad9354b9ab09a9366ad14e499ab1ecd3a6ac59f4a9ab0aed0ec1593562f4e44d5ac6a9e356499a1564ac6ac3134d1ab1fff246ac3294e1ab1fa5286ac7b34c1ab0969206ac2ab4feab1ed92faac3054deab086727aac57d4eeab0cf92baac7744ceab16a323aadcd54f6ab082b2daac5c6cd6ab0a9b25aac25643eb173558bcd96b22a6ab080131aac79c486ab0a813eaac2584baab156136aac2d849aab0c273aaac2c9caaab0b7132aac23c48aab17473caac5e64b2ab0a6134aac5a4492ab165338aac794ca2ab58d130aac224c82ab0a933f2ac32d4bcab6a55372ac2fcc9cab1fa53b2ad40a4b4a156558449999562fe6465584459e95615165a55b91c87b32d4ab17f3252ac222ca4717255840094956189a6255bfca909563d8a7c5584e2971561a026c55844093156c8aa09aeba2acb004a8ab2a690ab2591562f32445585309e1562aca58558bb99a15611e6485584499c1563d2650558ae99815612a640559c1995042ff2b0c012fcac25c4df2b0c4d27cac2934ef2b09432bcad3994cf2b0ae123cac5b84f72b1ee12dcac2784d72b5e6525cadb794e72b1e1f29cac2c7cc72b179921cac32e4fb2b6e152ecac7a84db2b089126cacae94eb2b15a12acac7c4ccb2b169322cac264cf32b1d932ccace7ccd32b089324cac7a4ce32b159328cac2e4cc32b084920cac29ccfd2b09732f4ac582cdd2b090b274ac792ced2b1f4b2b4ac282ccd2b098b234acd754f52b09552d4ac5ddcd52b73a9254ac20ace52b1fcb294ac7eacc52b)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x63d4bf0ec2004bc3b0c4d370ed50749c3b1ec53b0ec2714ac3b16cd330ec791c8c3b1d673d0ec5d3cb43b0a6f350ec3404943b0881390ec76bca43b09af310ec2154843b64553e0edebe4b83b1def360ec590c983b5a693a0ec2df43fed541dbdf699076183e441d8ba39e07611ce581d85679a0762fde481da4069c07610aa501d8bcc98076e7ea401dabf69ffb6880a5fed8f8f9bfb62c864fedad349dfb616fa0c0eabf6c27a4cfdb0c0f23f6c5aa4d2d97bed862a96fb6f3da6bedaaf692fb6149a73ed867294fb69bda63ed849690fb63bba7ded8f9e977b619ba6dedb2368219a9bdb0a4d3af6d96b410cd55ed8b21997b6b4d245ed85be8219af3db08012cf6c3134d3db7e2d24f6d5bb4e3db092928f6c34a4c3db0c8720f6c2f5cfddb09372f76c575cdddb17992776c2ce4eddb73f5057455bb6c6da66eda20291bb62f327aed858e96bb6113a6aeda45692bb699da72ed840094bb63ce262ed862690bb612c27ced8ab0973b6164e6ced9332940d299db1e713a76c3134a9db1e433276dedb489db1ecd3c76c5a2cb1db40053476c2a4c91db0c793876c33c4a1db1ec33076dff2481db168f3fb6c234cbedb0c7337b6c592c9edb15853bb6c5ff4aedb1dd933b6c2f648edb0a690f185edb63cfe5b6d8b219adb6b4d24b6d85be8223ae6db089329b6c574c7065636d8f2190db692da7d6d8ee1975b6164e6d6d8ecf935b6129e756d8bcc955b61672656db9fa915b613d2796d8b54965b6111e696d8b6887d6292db71ad38b6c2a0ca2db59ad30b6d99b482db1e9f3f36c7b3cbcdb0b8f3736c5e649cdb0b393b36ca1d4acdb09e12470599b6149a466d8f219e9b619ca5a6db92a9a9b62c5e4a6d84619c9b62d1e526d8bcc989b61672426dac369f1b61a5a5c6d84969b1b63bba4c6d8f9e9d1b619ba546d85fb991b62da2446da5f89e1b619fa0cd8ac36c2004d0db0c4d2436c2934e0db1fff2836dd6b4c0db092d2036c79b4ff5b1ddd2fd6c7b34df5b1f3d27d6c2a2cef5b098b2bd6c5974cf5b089323d6c2e4cf75b17332dd6c77ccd75b170b25d6c764ce75b1ee929d6c27a4c75b0a6921d6dcb24fb5b15812ed6c32d4db5b16e126d6c2304ed6175ad8526956b617ee65ad8b68916b619b279ad863687d62b35b1e7134d6c57c4935b53d504635c6b6100251ad8f38986b6189a41ada5569fab612c25ead8ab09bab616c24ead86139dab611e256ad846399ab6194e46ada81a9eab6b4d25aad8b299aab61a5a5654a556c2004e55b17992956d0cb4c55b40052156d22b4f95b40ad2e56c34b4d95b5a692656d52a4e95b0b4f2a56dcfd4c95b21ad2256c2ce4f15b1ee92c56c27a4d15b0a691be0522b63f7e70ad8b21942b6b4d260ad85be82c3a815b0c4d3f96c7b34be5b70cd3796c79b49e5b68353b96cbd94ae5b0a0f3396d54b48e5b0ca53d96c5724b65b65a93596dc6a4965b6e493996c5594a65b0b393196c20942f1d432d8b579f4b62c865d2dad349b4b616fa0bf6a696c7fa4ea5b3ef104f4554b63ce2652d8626914b63ffe792da002964b62fe2692d8f66924b62ba6712d8652944b61126612d8bb9904b612162f82bf16c79c4bc5b1e433716c25d49c5b15753b16c2dd4ac5b15c73316c7cdc8c5b17df3d16c78fcb45b0af13516c5b0c945b0c9f3916c7e3ca45b17993116c2ce4845b742d3e16c5cfcb85b16433616d69a4985b0b7d0f075d0b6189a542d8526990b62ffe442d864e9e0b6f39a582d84499a0b63ea6482d84399c0b62fe6502d8545980b63f16402da1e69ff362c9a5fcd86969bf36184a4fcd8f6e9df36125a57cd8f8a99f363bba47cd85529ef363e7a5bcd96009af362cba4bcd8ad49cf363bca53cd84f498f3677420bf2a1e6c3134fb9b38692ee6c7b34db9b1f6d26e6c5db4eb9b08ed2ae6c2254cb9b17d922e6c20443c6179cd8400967362e6669cd8ef992736171671cd8f749473613d261cd9c229073614d27ecd8b3497b36440a3358b766c30049d9b09713b66c2b14ad9b4d4d3366c77748d9b6ccd3d66dd2d4b59b1f093566c5624959b1ef93966c31c4a59b16713166c77a4859b0b213e66c2ac4b99b1769054c5b336e9b24ccdbba69d33644d20a98aa66c2004c99b09812266c321cf19b0a772c66d6be4d19b17992466c32e45b3170cd862694336a95260cd85a79033616727f4d8bcc97d36800a6f4db9fa93d36e06a1eccbba6d1d34ae9b173133a6c7cc42ed1474d86009ed3616225b4d85389ad36871a4b4d8b9085982e69b097129a6c3394c69b1f8d21a6c2134fa9b08c92ea6c7fd4da9b1dd10638535363e7a754d9cd482662aa9b0c0132a6c25c48a9b0b113ca6dc534b29b0d1134a6c3504929b174921c65c5361802514d86909853611420a70a0a6c25c4fc9b0b112f26c7fc4dc9b17492726c2b24ec9b16112b26d5a34cc9b724d2326c772cf49b1e2b2d26c2eacd49b0a712526d0e342cc1724d860094936149a624d8672909362b967c4d8b6d9713615766c4d8f03931361a82744d85aa9513617c6644da1c6911362f56784d8fd5961362f96684d8415921363bb6704d851d941362cf6604d8bcd901363e767f8d8ebd97e36158a6f8d85c693e363e7a778d8ffa95e362ba2678dadc691e362f5a7b8d8fd6830d2b71b0a4d35c6c3394971b092d39c6c3374a71b0c1d31c6c58645741438db1fc83002fb1b0a4d2ec6c3394db1b17ad26c6c75f4eb1b1f3d2ac6c55eccb1b0b7b22c6c5f2cf31b0c2b2cc6c28ecd31b08bb24c6c7fd41719718d8672946361756618d861d9063616767e8d8b7d97a3618e26e8d85c693a362c86768d85ea87fd2ad1b0c013346c286c8d1b161b3d46c772cb51b17cb3546c2eac951b0bcb3946c29c4a51b251f063858a3617d6428d8f0d9f2362f365c8d8ebd9c4d2d91b1dfb2646cf304c919748d855195236de1a1642b246c25c4891b0bfb3c46c201cb11b17cb3446c58ac911b15ab3846c24eca11b096b3046dd3d4811b1f0d3f86c7c24be1b1d8905c65bc36149a4f0d84a19dc363cfa570d8bd199c361746) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x71a92401d38f4e0070be92801d6cf4c007082b2001c7aecfffb09fb2ffed33f4dffb1dfb27fec201ceffb1dcb2bfec58accffb1d9b23fec25acf7fb75fd2dfec7874d7fb0d1f25fedf7f4e7fb0b3929fec793cc7fb1f0f21fec281456157dfd8400977f612e26dfd8626937f62ffe49fcbafec2004abfb097132fec31348bfb17ff3cfece164b3fb260d34fed0bf493fb62fd38fecfed4a3fb16e130fece7cc83fb15813f7ec2124bdfb1f13377ec324c9dfb1f093b7ec224cadfb0a93337ec7be48dfb17333d7ec2dccb5fb0ac5357ec7ba495fb0a05397ece7d4a5fb717d0f2758bf6dc9265a8a17ec5ffcf9fb0b392e7ec793cd9fb23ed0f87533f6100274fd8f38953f62ffe64fdb55e913f62b3e78fdb1de963f62dc268fd9cf9923f62b0270fd8424943f63e2660fd8649903f611267f7d854997df62ca66f7d8f1993df62e66777d848595df618e6677d85b991df613227b7d8bf096df618926b7d8f2492df686fa79dcb9bec250ca6fb097d31bece19cd069437d86269f5f612865d7d8bff9b5f63c3a4d7d868f9d5f6d8fa557d8551995f613f2457db53e9e5f6a2fa597d85029a5f63c9e497d859c978f2e2fb16690f66545f6c8ea617d8562905f63b367e7d85cd979f610b66e7d8ee5939f62f96767d8b15959f61436667d96aa919f619767a7d8acc969f63d2a084cb53ec293494fb0c69393ec2fb4a4fb1ee9313ec24b484fb08b93e3ec34b4b8fb38431fc15b1f6189a4c7d85269d1f62ffe547d8682991f61a1a447d861e9e1f6ef7a587d86129a1f63d9a487d8f369c1f6125a507d8ed6981f61886407d84fe9fef614065fbd8f279bef616724fbd8b3485f62ef7b17ff2bdec5594cf7b08a523dedaef4f77b1dcb2ddec766cfa796bbd867292ef612b673bd8bad94ef611ca1794b1dec2004877b0c4d3edec5ffcbb7b159136dec594c9b7b1e533adec254cab7b089332dec2a4c8b7b1e933cdec7c4cb37b0d3334dec5bcc937b0bf338dec5e2ca37b08b330dec5604837b28333f5ed42f4bd7b3845375ec78749d7b09e93b5ec5ba4ad7b0d1f335ec2ce48d7b09693d5ec2894b57b16ed0ab25aaf610024abd8bff9caf6e7ea52bdb2d498af62ca642bd8f299f2f611265cbd85499b2f63e264cbd86999d2f617e654bd8ac0992f6a17a44bd8f0e9e2f61a3e58bdb7249a2f6144a48bd8ab29c2f616725888a85ec2934c17b0943205ec5ffcfe7b16432f9ec290cde7b473d279ec2a8cee7b08032b9ec24b4ce7b0b7d0f8751cf62ffe7b3d8abe87c3ab67b179b359ec5ffc967b0d1f399ed6774a67b260d319ec2854867b6d3d3e9ec2b14ba7b0cf90f875b4f610024d3d86269d4f62ffe553d8502994f63c9e453d859c9e4f650ea593d8b709a4f62b02493d8f899c4f61926513d8449984f61526413d8b999f8f616e65e3d8f749b8f62cd220f4a71ec2004ec7b17ff2b1ec27dccc7b5919231ec2784f47b15912d1ec594cd47b1e53251ec254ce47b0893291ec2a4cc47b1e93211ec7c4cf87b16b32e1ec76ccd87b08b3261ec5604e87b15e92a1ec7aa4c87b5939221ec2a143fd1783d8bff960f6116a683d9c2c920f62cea703d863a940f64c1a603d8bab900f63cbe7fdd85e497f76fdba3174b7eec57249fbb38333beece7ccafbb15d333eec774c8fbb08933deec2a4cb7bb165335eec294c97bb0a11281a5cf762ffe53dd901198f7618d643dd8b359f77612d65ddd8ee59b77610564ddd8b159d7762dbe55dd8b7d997763d7645dd84039e062f3bb78190b6f5677619ca69dd8588927762cd671dd866d947763e7661dd8bfd907763caa6cdcbf6ec2004bdbb1e71376ec5dcc9dbb08f33b6ec33ccadbb71a9336ec224c8dbb1e933d6ec564cb5bb0985356ec7c4c95bb0953396ec7b4ca5bb1fb1316ed327485bb15813e6ec3124b9bb16e1281a5b37612e24cddbc6e8250ae9bb17ff2a6ec7ffcc9bb2a65226ed3d74157d78dd8426963763f1a68ddad7892376120a70dd86828b402a1bb0b65306ec759481bb0ca52fd45fd7619b65f5d8ebd9bd762ff66b5ca7aec7ffceebb17132baec344c137d675d84b891d7612867b5d8bba96d763eea0b8cb5aec250c96bb1fff39aec3394a6bb0b1131aec28bc86bb0bdf3eaec5954babb76e936aec32f49abb0abd3aaec7774aabb17dd32aece414562d455d8fff9e5768d5209beacaec5dccd2bb1f7324aec224ce2bb0a9328aecb004c2bb0bf320aec5b84fcbb0a2505f25797610026e5da92e93976123a765d989a959761316665da0029197617267a5d85cc969763b266a5da3f4929762b02725d851282592a4bb0801312ec313484bb0b653e2ec7594b8bb0a25362ed2ba498bb15813a2ec33b4a8bb1f13322ec5a4c88bb08933c2ec7a4cb0bb1e4b342ec7d2c90bb35d50bc15c1761126505d8ac9981761726405d85459fe762e965f9d86799be7616964f9d989a9de763d9a579d9aea99e763aca479d867685e0af73b69910ab256e7610026b9d8bb992e7611e6739d867994e761126639d8f4990e762b267d9d8f89976762ba66d9d84a9936763da6759d8fd895676f33a659d8ac091676b0224c9cbccedf2743ce1599d86529a676154a4ae8a4ced2644e33b57a90eb2546761002619d8f3890676123a7e9d989a97a76cfd26e9d854593a763d16769d84c595a761126669d8f4991a7617267a9d866996a762ee66a9d85e992a763b26729d8fd894a7612ca629d851290a762b027c9d84089727610626c9d9dd4940d2993b08013a4ec79c4a93b1773324ec33cc893b08933c4ec564cb13b1f13344ec574c913b1ed3384ec5604a13b17f1304ec254410e1409d8bf89fc7612a21580af8ec2004de3b0b65278ed49c4e991771d8f3895c7617e2671d8acb91c7617927fc8bd8ec2044b63b0aa5358ed0794a0694b1d84309cc7614c21f96a98ec2184172d631d860090c7612e27d1d8ad897476aa9a6d1db7669347617f2751d862295476140a651d84829147612b2791db646964763e12691d844492476fc3a711d8f509447614e2611d8b38904761962) (ReplayFast.packedGroup 6 0x15b906875db8e3b720d0eab71c7ffccdc77ae32371c31542c3d7ae3a00296b8ed9c6381cb571c790c95c709633971c558c2d2952e3862698b8e3ada42e38b7687ba2f9c709f52e71c7de43d116ce38fff9338e4c1a74e3a3b19538ee35264e3ba0c9138e117278e3859c9638e197268e386879238e12ae70e386279438e137e60e3b5549038e47da7f638b7d97d8e13f66f638ee593d8e10567763863595d8efeba6763bcb194e8a8ec715c93db1c7724b6c7158535b1ce0cc96c723f939b1cddd4a6c715d331b1c224c86c717733eb1c77ccbac7440313465b58e12864d6385ee9d58e4a4a556385519958e3eba4563a4b1877eaf2c709712cb1c5f24d2c708290f845258e4ae20abcb8b1ddba4a2c7362530b1c293482c70cbd3f31c2af4bcc71f5d3731c777412594e638f959d98e115656638ee59998e2f96466384bd9e98e17f6318aad31c7ffcd4c70bdf2531c7cfce4c70a292931d67043cad62638f5a99e8a84c71dcb3e31c2cec17195c6386269b18e3c864c638efe9d18e17fa546384119918e10fa1ecca231d6344f0c709652c31c5dccd0c70cf32431c224ce0c715932831c574cc0c70a8b2031c5d2cff470d4b2fd1ce0ccdf474c1127d1cc4d4ef4735d52bd1c2614dec967a3855c91e8eb1a27ba3a8ce96e8eb73a50dcb5d1c315c97470bb5052b5ce8e864671a2a9d1c7f74b94563a3857090e8e2dc27da38f709708abb471fff36d1c22fc9b475b290f4f5d68e3ce255a38fff9968e19a645a38ef99e68e2e1659a384389a68e3fca49a38544857d2e347080128d1c79c4c347096120d1c558415217ea3bf6e97972bd470a973751c5ed42bcd4ea386539da8e2f6a1ec6ab51c5cfccd4717b50baf51a8e189a7aa3842996a8e15166aa39dbe82482954708013951c7c4ca5470a8b3151c5604854731353b645f28e4ae21f3cae51c250cd9471d7b2651c5fece9471f3d2a51c2374c9470aa32251ced04f147091131465628e17920a56b451c215491470c550bf75c28e100250a38b299828e12a640a384499fc8e3d265f238f899bc8e2da64f239a7e85602ee476a832b91c20acce4716072391d1ea4f64767c32d91c2434d647088d2591ced04e64709f92991c2374c647097d0b3150c8e2ca67d238f299748e12a66d2384499348e152675238f499548e2fe6652384459148e17e6792384799648e92466923b91c9cbb292470c4d3891c3094a24717e53091d40a482470b2d3f11d6944bc470ab505b25b88e10024e238f389d88e2ca6562384a99988e112646238f499e88e3e265a238ae99a88e2da64a238ac09c88ee15217f0a911c7b34c4470c2516925088eca527c23848699f0ab84708013611c5604984739f33a11c7c4ca8470c933211c764c884708493c11c5724b04708933411c2a4c90470b933811c594ca0470cd33011c5ccc80470c733fe1c262cbf8717993b615bf0e12864fc38bfd9df0e1a0e57c3ade182a8acf870d0723e1dcce4f7870d052de1c300c55996bc384b892f0e128673c38b3594f0e16d663c38bfd90f0e9d867dc3b1469770e3e126dc384469370e9dd20aa2bae1c250cab870bab32e1c7eac8b87086b3ce1c772cb387082b34e1c58ac93870abb38e1c77eca3871f3b30e1c75ec8387628d3f61c57ecbd8778193a465bb0e2bf67818a761d8a34e67176c38f3895b0e10b266c390d691b0e13227ac38f2496b0e18926ac3a16192b0e116a72c393e194b0e78ca62c3845c87ec285871fff3e61d630cb98774c33661c32fc9987082734615d30e898654c390199930e14aa099ea261da30cf18727c30fa35630e4f86171eb461dc30c918727c306735c30e818650c3bfa19830e4f8615aea061c9f0c3c6d7f43a9a19bd0abe872aab11fa5bd0e3ffe4f4390e19dd0e4f865743850f99d0e2c3e47438b679ed0ed6865b439f2587c7ad68717ef25a1cbc94e68728591b6a54d0e3ffe6343869c90d0e3e8a7d43aca19750e3d5e6d4384df9350e2f3e75438f9f9550e14aa654397929150e50b279439b068db52b2871db934a1c26e49287414338a1cd834a2870a1f30a1c5b3cfc8541438fff8343afc870a4d2f21de90cdc87169d2721c2a74ec87092d2b21cd834cc8721c32321ca1642fdd7a43b4219690e189a6a4385269290e438672439e209490e105662438f5d9090ec8867c438f669710e1a5a6c4384969310e3bba7443865e9510e5e4a0a0eb221c3134888716693c21c7ba4b087156d0bec5a10eb6520b8ea421c3134e0871f2d2821c7ab413d160438bff9010e3ffe7f83863f97e0e14fe6f83849393e0e1a4e7783868b95e0e162e67838bdb91e0e165e7b838b9796e0e19de6b83857792e0e147e73838b1f94e0e2b7e63838edf90e0e157e7d838b3f9760e9b066d838edc87c3a9b075c833ac1c7664ab07798332c1c5ffc8b0709e11f625e60e93065983b7ee9a60e3f324e3ca4c1c2004e3070c4d28c1c5ffcc30773f520c1c7e64fd0709f72f41d38f4dd071dc92741c5614ed0738332b41d6dd4cd0721ad2341c5604f5071ea92d41dc4e4d4f16a83852692a0eb4d2728384e69a0d2a5070c4d3141c33b48507156d0ab25f20e3bc60aa2ae41c2004d9070a4d2641c5ffce90717992a41d0014c907783d2241d980cf10709c92c41c7914d1070d452441c28a4e10720232841dc6a4c1074e3d2041c5d5cfe070c6b2f81c29acde07166b2781c25acee070be92b81c22e4ce071dcb2381c5f2cf607082b2d81c58acd6071feb2581c21ece60716fb2981c586cc6071ebb2181c201cfa076abd2e81d8ef4da07159f2681c2b84ea0716e12a81c5604ca071f132281c224cf20716532c81c78ccd20717332481c242ce20709912881c5f84c20738592081c9834fc0773dd2f01dc504dc076a7d2701c56b4ec0715992b01c20f43d39660384009180e2ffe7a03ac019680e2b926a038ee49280e2b0a72039c199480edfba620391fc9080e2ba67c0390d69700e11266c038ac09300e2ee674038ef99500e88060d1eb201c7aa43fd1440393069e00e144a6a48ac01c5ffcd007))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b7392e196dce17720996b5b9d194c96e716cf39b9c287ca6e715af31b9c7d1c86e70ce73eb9c307cbae70acf36b9dad0c9ae708553ab9ce0ccaae715d332b9c5f4c8ae708933cb9c564cb2e7165334b9c56cc92e709b338b9c5a44a2e72eb330b9c57a4c80541738f53939cafce71ea72f39c2ee4dce758730638539ce110e7673a5a18215aace77cb33339d9ecc8ce715913d39c2154b4e726f33539c5c7c94e71e373939c247ca4e75ee13139c25c484e76c733e39c5c24b8e775b32a395b1ceeb667472a639c287cef657473850f991caa8e716cf3239ddecc88e70cc53c39cdd2c3e3d587385d59a1ce3f56487384359c1ce3b9650738415981ce2c5640738efd9fece3e765fb38afd9bece109a4fb3aa2987e32ef671f472bd9c339cd68567b38b2991ece3ca67bb386a996ece11266bb3854992ece2b2673b38f8994ece2d6663b38bf990ece2e967db38ed990acabb671e4336d9c5d2c9b670acb3c545d6ce3e8a55b3a2d9996ce86661f3ea2d9c56bcf3671f1f2cd9c76e4d3671e0f24d9c319ce36717f728d9c7d1cc36776b320d9c76ccfd670a932f59c794cdd677ee32759d2d0c141d76b3a59995ace10aa66b3b2d491ace2ca67ab386a996ace11266ab38ac992ace3e2672b38b5994ace2fe662b38ba590ace2ae65d32be59c79c4b9670bf13fe45b2ce198a36a6a659c25c4e9671f3b2e78552ce100264b38626912ce3c8678b3ac29962ce3d9a68b3bc19922ce3b0a70b38f82942ce2bd260b3a29c902ce3fd27f33841197cce3d526f33867493cce3ed277338b6e95cce2b026733840891cce8d467b338f5296cce8c266b3385b187bb296671f453999c76e4a6670a0f3199c2e1c968543338edc8243afa6767130626574ce2d9e6d33848f934ce3c6e7533850f954ce2b5e65338b8f914ce3e8e79338673964ce183e69338f8f924ce189a7133ac29944ce3d9a61339379904ce8fa67e33b5a1978ce10aa6e33bc19938ce1a727633859c958ce3b1e66338607918ce10027a338f21968ce2bd26a339a2c928ce8a7272338ff4948ce10b262338411908ce3d527c33b278970ce2b026c338b4e930ce42d274338408950ce3d4a64338f5d910ce105643d4bc19c2004b0670c4d3419c790c906727453819d64e4a06752e33019c25b4806715e93fe9c5604bfa7453937e9c20449fa708233be9c5a54afa76ae333e9c238c108947d38fa29ef4e198a374aade9c5ffcd7a70c9125e9c594ce7a71e5329e9c254cc7a70d5321e9c224cfba70a932ee9c7a4cdba7159326e9c574ceba716b32ae9c2a2ccba7174b22e9c76ccf3a708b32ce9c55ccd3a74ad324e9c347ce3a716cf28e9c5fbcc3a7091f20e9c78dcfda70a1f2f69c5c7cdda71f472769c339ceda76ad32b69c7c7ccda7169d2369c85a4f5a726f3165256b4ea3d21f96b569d614cb2a54ad38f389cb4e3c8652d38bff98b4eaaa642d385fc9f34e3e0a5cd38af49b34e8a724cd3860c9d34e104654d384ae9934e100a44d38bf89e34e111258d38b8f9a34ea1a648d38edf9c34e2e264652a869d034cc1a720553a6e5034e12e27f538bff97d4e2b5e6f53868f93d4e2d9e77538bf795d4e3c6e6753850f91d4e3e8e7b53867396d4e10b26b538fee92d4e57167353a7b494d4e3e12635384bd90d4e12227d538ee59754e3bd66d53850d9354e3bd20998baa9c2164b6515553bca99954e2fc64553ba299d372f2a756531c2c5654e19722054b4a9c76e492a70b7d38a9cbd94a2a7164330a9c5bec82a709fb3f29c772cbca7082b3729c31ac9ca71f3b3b29c808cd9b95653a3299a94acca7085920d05194e149a7a5386169694e10b22032b529c5b3c94a717ef3929c287ca4a7171f3129c7d1c84a70ce73e29c2164b8a75b293629c9bcc98a735d53a29c32e41089545384a19914e148644538b219e14e2dc67a68ac29c2574d0a709a9050c5214e2ffe70538fff9414e197e6053855f9014e3d7e7f93841397e4e182e6f938f5b93e4e145e77938eb795e4e17be6793a78991e4e1a727b93854296e4ef5266b9384f094e4a9727095d39c9c76a414315393845c98e4e197243939c0e9f64e18aa5d93a0029b64e4c1a4d9384009d64e3ffe5593862a9964e2b224593b8d49e64ed5d259938b299a64e3ca6499384a99c64e1126519385499864e3d2641938f899fa4e2d665e938ed99ba4e16164e938af49da4e3fd256938f5499a4e2b0246938b528be0af5271fff2d49c2bdcd5270c592549d7c4ce5270a4d2949c7ffcc52708b92149c2ce4f9270cb92e49c343cd92709572649c313ce92774dd2a49c26fcc9270cf92249c2814f127169d2c49c2a74d127092d2449c2aece1271ebb2849c772cc127082b2049c766cfe27166b210957c4e9bc66f13865c93d729e271fff3b89dec4cae2746e3200259c4e3d9a471393ec8de92f6271fff2d89d1b8caa256b1384f092c4e1352731384ae94c4e13d263138b9990c4e3e667d1384499744e15266d138b599344e3b6675138af482062aa271fff3289dc6a48a2752133c89c9d14b22774190b0f5a44e3ce2491386269c44e3ffe51138b769844e15da41138ab29f84e3aca5e1386719b84e144a4e1384129d84e2c92561386689984e3b6215b4a309c2004f4270c4d2d09c338cd42716952509c33b4e427162104d25484e3ffe621393068587a8427796305625f04e2d6a37d4ae09c57f43b056c138f389304e3dd274138b999504e47f26413b9fa9104e53ba781384499604e2ae268139fda9204e2dc23af2b809c7ffca0274de3057b5804ecb524013b9fa9ff8e2ca65fe384f49bf8e11264fe38f899778aefc72d5d0f8955f8e49fa67e386448e9928fc716b53df1c7a8c2cf95be39c199af8e17a64be38f499cf8e3d1663e2a9f1d718c3f0563e38fff90f8e2c3e7de3862a91d8abbc7080136f1c808418994de38fff9d78eadc655e3869c9978e2c3e45e3862a9e78e800a59e3af719a78e3ffe49e3a0f19c78e137e51e3989a9878ee3527418a0f1c7ffcedc57ee3842a996a2bdc70bc93771c255c9dc7) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb752b35c2f94ccd70a252335c7e94f4d715812d35c2044f6956a6b8526929ae2ffe726b8fff949aeca56626b85e3909ae3fce7c6b8417971ae3bbe6c6b851f931ae8956173eba35c2724a8d715c93235c772488d715853c35dc1acb0d7173f3435c5abc90d74945143a5c1ae149a506b84a1981ae2ffe406b8fff9feaea5565fabbb559beae2f724fab85239deae12ce57ab861799eae165e47abbb8e9eeae2d3a5bab854e9aeae17724bab84969ceaeb71653ab855d98eae2d7643ab8f5d9f6ae2d225dab85fb9b6ae3b964dab8be59d6ae105655ab8bf0996ae167645ab86039e6ae2c3659ab8b359a6ae17d649ab8bfd9c6ae3bd251ab842c986ae9eca41abb66e9faaee6725eab85519baae1a7a4eab844698e22ed5749452b55c79c4cd571e432355c25d4f55715752d55c2dd4d5575b8b2555c5a44e55708112f4554aae149a62ab8bff90aae3ffe7cabb455972ae50ea6cab85e3932ae3fce74ab8417952ae3bbe64ab851f912ae193e78ab8b4e962ae153a4728b455c5ffc91571fff3855c291ca15709673055c30bc81570b2f3f95c7b3cbe57169d3795c2a749e570a551b405dcae8a56572b852399cae178e472ba0029ecaeba165b2b8ae49acae3b924b2b8ac29ccae7066532b91fc98cae2ba6432b84499f4ae2ca65d2b8bb99b4ae3be64d2b8b489d4ae5cea552ba2018bacaca5720c726c9514ae1802792b84b8964ae2ffe692b8fff924aea796712b8428944ae18a2612b8f04904ae12ce7e2b8ff3978ae182e6e2b858b938ae1012762b8504958ae2d2e662ba002918ae80567a2b8b73968ae14aa6a2ba815928ae2b22722b8b29948ae3ca6622b8449908ae15267c2b8b79970ae3b666c2b85f9930aefa66742b8f36950aee056642ba415910ae198a782bac39960ae418e682bb90587a9a90572aab1bd55c0ae1a7232baa815c2724c0570bc93f39500ae142a7fcbae8597f2e13926fcb85e493f2e706677cb8f5395f2e2ba667cb85dc91f2e18e27bcb844996f2e2ca66bcb8b4892f2e2fc273cb842c9d70aa79717ff31e5d472c8797173f3ee5c5abcbb971eaf36e5c59fc9b9740053ae5dc72cab9749cb2e855972e100245cba7a59e72ee69659cb84089a72e2e821580a4e5c9834928971cb842c952a2a3970c4d30e5ddc2c8397754b3f65df2ccbd9715913765c594c9d971e533b65c254cad9708933365c2a4c8d971e933d65c5fccb5970a8b3565c76cc959708f33965c9834a59758533165c9d1485971ecd3e65c22e4b9970b393665dc32c89954ccb8f389d32e3c8654cb84ba9932e16ea1fe4a265c7ffcf1974d932c65c20bcd1971ddf2465dd54c193d70cb8f389432e194a60cba6c99032e3ee27f4b857897d2ef6966f4b840898a229e971e433ba5c3294ae977b4b33a5c208c8e9716dd3be95ed2e3ce25b4b8f219ad2e2aea4b4b85ba82252e6971e7129a5c790cc697082321a5c5fc4fa971e892ea5c2794da971f1526a5c558ccfa5754b8f389552e3c86654b8fff9152e1392794b8ae49652e3b92694b85e49252e2b0a714bbec59452e2f72614b853c9052e185e7e4bbb8e9792e17726e4b84009392e10b2764bbdb49592e3d9e664badc59192e2d227a4b84089692eb8966a4b85459292e1316724b84499492e1726624b8ad99092e3b267c4b9fd287fa2b8970c4d3625c983498970bf73a25d34b4a89709a93225c7aa488971ecd3c25cb004b0971e6d3425c3294909708933825c5ccca09715b33025c5dcc80971ee93fc5c3064bf17156537c5c59a49f17165d3bc5c2094af17168f33c5c573c8f170a053dc5d7014d0695b8b8b299ae2e12a64b8b84499ce2e3d26538b854598e2e11e6438b93069b922fb171e712ec5c790cdb171fff26c5d7c2ceb1709752ac5c55d4cb170b7522c5c20bcf3171ddf2cc5c595cd3170bb924c5c2164e3177b6928c5c327cc3175e8b20c5c2044fd170aa5304557a2eb2ba6e8bab4593a2e4c1a768bb58994a2aad1708013345c2a2c8d17098b3d45c224cb5170b933545c77cc95171d933945dd32417c9528b840098a2e189a428b93069f22e3d9a5c8b86529b22e2aca4c8b85129d22e2b02548b96009922e1926448b84499e22e1526588b8b999a22e3fe6488b8f749c22e11da1f14a845c224c5801608ba81a9022e112a7f0b96348594abe1740053785c98349e175b75173a5dc2e2ffe570b859799c2e147e470bb0219ec2e800a5b0bae859ac2e2b0a4b0b9c199cc2e2ba6530b844998c2e2ca6430b8b489f42e10222e74ae85c831cdb256d0b9c2c9342e11ce750b8ba39942aaa171f4536595942e3ffe450b8b0f9e42ec416590b84599a42e3d26490b84a99c42e3c6e510b93799842e2e3e410b848f9f82eec165e0b84e49ffcadc171f4f2705c79bc7065760b8ac89582e3f2a660b842a9182ebdc27a0bbb799682e3e8a6a0b86629282e143e7872b905c3004a41779f304b85882eade6420b85459f02e3d165c0b84499b02e3d264c0b8b299d02e17a6540bb5f99902e1392440b85e49e02e78ca580babf99a02ec016480bbff99c02e115e500b849f8e0cac0171fd72005c32dc70657ff3bbf997fce10aa6ff3860f93fce159e40f2bbf9ce1948fe557f38f1799fce3fbe3832a3f9c5b3cf7e70a1f2df9c56bcef656bf38ac892fce192273f38fca94fce10aa63f38bf090fce2e3e7df3a329977ce4de66df3af70937ce3c6e75f3b4f9957ce2d9e65f38f8f917ced5e677b2bcf9c2144b3e70c5106385a7ce12e249f384a19c7ce3eea51f3867a987ce47ea41f3854f9fbce16765ef38ee59bbce2eb64ef38fee82e52ede716cf263955bcefee666f38fca91bce70ca7af3860f96bce159e62f2b579c272495e70cc53979c28a4a5e759c10fcb58bce81e642f38ac89f3ce2ca65cf38f299b3ce1aa64cf384499d3ce152654f38ac9993ce3e2644f38b599e3ce3ae658f38bf99a3ce3b1648f38ba59c3ce159650f38ed9983ce2ae654b2a079c7724eae57f73ab3997dce13926f738ee493dce179277739e3295dce2e3e6773b5b991dce2cee) (ReplayFast.packedGroup 6 0x801263dc79c4e8f71fff2a3dc2e44c8f71791223dc205cf0f716752c3dc5a9cd0f70bc9243dca7141761707b8400941ee3ce2607b8fff901ee2ac27fbb8fe397eeea06a6fbb863a93eee2ca677bb84a995eee158e67bb844991eee3d267bbb841296eee15166bbb847992eee4c1a0b64b9ddc7ffca7776dbb31ddc59d487770c2f3eddd214cbb77400526f55b6eedd764dbbbb8e9d6ee2b0a55bba0029742acb771e7122ddc790cf3771fff2cddc25d4d3770b7524ddc777ce3770c7528ddc59d4c377085f20ddc595cfd7708252f5dc2f246a716ebbbb8e93aee800a2e74bb5dc79c4ad7717ff335dc7ffc8d77765b3d5dc7644b57716f1355dc7bc4957709f1395dc5c1ca57715a7315dc799c85770b673e5dc5f9cb9770817365dc585c99770d173a5dc7c5ca9770a97325ddacec89770ae73c5dc2954b1772ca5345dcbc9491774f3b385dd542ca17740bb305dc76e410cd40bb906a9fcee746a5f3b8fc69bcee2c1a15e6a79dcd4d41499773b84a195cee572a673b906a91cee2e7a7b3b8bd196cee16fa2524b59ddf0ec96771591399dc594ca6771e53319dc254c86770d533e9dc224cba770a93369dc7a4c9a7715933a9dc5accaa7717f3329dc2a2c8a771d8b3c9dc5d2cb2771db3349dc23cc92771573389dc3134a2771e43309dc9834827758533f1dc7b34bc770ca5371dc55949c7715e93b1dd14e4ac770c19331dc7fa48c7708233d1dc5b94b47716dd351dc7c5494770b63391dc558ca47708e3311dc7bb484771f6904225f0ee149a5c3b8f219b0ee13924c3b85e49d0ee3f0a543b8442990ee2b0a443b8b539e0ee1772583bb36d9a0ee1516483b8b459c0ee3d16503b8449980ee1526403b8f499ff6e2ca65fdb8ad99bf6e2d964fdb8f599df6e3e9657db8b4899f6e2bd247db842c9ef6e8a725bdb860c9af6e2bce4bdb84119cf6e2cba53db8f3198f6e10ce43dbbaed9f76ee6b65ddb84e69b76e2c064ddbb3148290aebb70a4d2aedc250ccbb71e1d22edc2a74f3b7169d2cedd4d6cd3b7092d24edc2c54e3b7171528edc2aecc3b71ebb20edc338cfdb71dcb2f6dc20acddb709fd276dc5becedb717fb2b6dcd994188566db862691b6e3ffe7adb930696b6ed6266adb842c92b6e3d9a72db843394b6e3cda62db865290b6ea25a7cdb85269736e3c866cdb84a19336e2d6674db8ba59536e2bd264dba9ad9136e152678db8ed99636e8a7268db860c9236e104670db8b2e9436e3cc660dbb9ad9036e2d3a7f5b849697d6e15766f5b8f5d93d6e3b96775b841595d6e1676675b860391d6e2cd67b5b8bfd96d6ed9ba6b5bb99c92d6e9d560aa2b9adcbd94fab5535b8fff98d6e3ee6435b86858be0afab71e432eadc250cdab7453926adc3064eab708232aadc5974cab71e6322adc2a8cf2b7157d2cadc5be4d2b7164324adc7bece2b709fb28add98a4c2b717cb20adc20acfcb769532f2dc281cdcb77339272dc22342cc5765b85269596e1286665b8bff9196e3ffe7a5bb4cd9696e177a6a5b8bde9296e1646725b8b919496e3e46625b8b939096e114e7c5b864b9716e115e6c5b849f9316e1446745b86919516e14fe645b8f5f9116e12fe785ba0029616eab96685b85cf9216e14aa705bae859416e12e2605b84e49016e17927f9b9c1997e6e11ae6f9b8ae993e6e2fa6779b85dc95e6e1126679b8ac991e6e18867b9b8ef996e6e2be66b9b8b7d92e6e13f6739b8fb294e6e3b96639b841590e6e18d67d9b8efd9766e3e766d9b8fc69366e109a759b94609566e15ea659b8f849166e17ca799b85fa9666e104a0d5eb4cdc5ffc93371fff38cdd9a6ca3370a2730cdc78bc83371fdf3f4dc76fcbd370cbf374dd00149d3755cb3b4dc267cad370a55232959a6e2ffe469bba4d9ea6e150e5a9b8feb9aa6e196e4a9b8bdb9ca6e2cee529ba00298a6eab96429b93069f26eca565c9b84e49b26e17924c9badb99cca2e93708012a4dc79c4c9370c4d224dc2934f1371e432c4dc5ffcd1371fff244dd786ce1371e61284dc5584c1371d61204dc2d84fe3715f12f8dc77c4de370b07278dc311cee3709472b8dc771cce371fc7238dc249cf6370ca72d8dd40d4d6371653258dc794ce6370893298dc2a4cc63717f3218dc2a2cfa37174b2e8dc76ccda374539268dc3064ea3708232a8dc5974ca37095d228dc7b34f2371e6d2c8dd046cd23708c7248dc2954e2373eeb288dc24b4c237169d33295046e2dba7e1b865283252bc370c01370dc29349c377beb3b0dc2f14ac371fc5330dc7d3c8c371e6f3d0dc2fbcb4374005350ddb7ac9437621b2e855c86e2b62521bace096f82c4370c4d210dc7724f8370bc92e0dc2214d8371585260ddb82ce83717972a0dc574cc8371dd3220dc2f4cf0370bb92c0dc224cd0370a93240dc7a4ce0371653280dc31ccc03717b3200dc5a44ffd72eb32ff5d2514dfd76a7927f5c7874efd70b6d2bf5c2964cfd75eb123f5dd9e418dd7beb8bff96fae3ffe6bebb07592fae3cea73eb8fe794fae17be63eb8b1f90fae3e7e7deba002977aeebd66debae85937ae2b0a2e74baf5d272cabd70a4d32f5c790c8bd715913cf5c594cb3d71e5334f5c354c93d7089338f5c2a4ca3d7159330f5c7c4c83d715d33f75c5accbdd717f33775c5d2c9dd70c333b75c76ccadd715733375c57a48dd76ae93d75d14e4b5d71fe93575c306495d71e6d3975c3294a5d708593175c208c85d75a633e75c5b74b9d7675d3675d54e499d70b3b3a75c7ceca9d765cb3275c772c89d7082b3c75c34e4b1d70abb3475c27ec91d7092d3875c5a74a1d720df0b21583ae100240eb8f219fdaeee565f6b8f0e9bdaee8d64f6bbe599ddae2b22576b8b2999dae3ca6476b84a99edae11265b6b85499adae3d264b6b8f899cdae2d66536b8bf998dae2e96436b8ed99f5ae17e65d6b84799b5aed4d64d6ba86e9d5aefcd6556b8af4995aed5d2456ba29c9e5ae1832596b86529a5ae1046496b8ab29c5ae2dba516b8512985ae2dca416b9b4683252fcd708012f35c79c4dcd71e432735c25d4ecd7)))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85525d3df69ce74f159129d3d634411cd63a7865c90e9e9b4e7da785e49769e2d4e6da78fda8579a9b4f0c4d3ad3c239cab4f0c5532d3c56448b4f16533cd3c794cb34f095334d3c224c934f0a9338d3c7a4ca34f16f330d3c2a2c834f174b3f53c2fccbd4f08f33753c252c9d4f1f653b53d161cad4f31353353cd7548d4f0c253d53c5e0cb54f27950eb25aa9e3ce24aa78f219ca9ee9ba52a7ae7d98a9e3f7242a785429f29e2d0a5ca78f429b29e2e0a4ca785bc9d29e2ef254a7a2139929ef24e44a78fca9e29e10aa58a7862a9a29e4de648a78bff9c29e2e3e50a7b7939829e2f6e40a785779fc9e3b7e5f27b393859fade4f46532793d7b84ee4f1e372b93dc31c3e3d67278bff91c9ee18e0d1ebd93c5becb64f1efb3593c27ec964f1dcb3993c5f2ca64f082b3193c31ac864f2d553e93c7cecba4f202304265b49e3ffe4d2784ae9d49e3b525527840a9949e56e20cc0a293c20c42fe179278ac89649e2ca669278f299249e12a6712784499449e152661278f499049e3e267e2784299789e2ba66e2785199389e2d6676278eb99589e2de666278bf99189e10167a2785459689e2e966a2785659289e3f2672278ba99489e3b66622785f99089e3c167c278f859709e2da66c2784599309e11e6742785859509ef68e6427a41393b1a884f1fff3c13c7f1cb04f08173413c777c90a5482784739c09e183e502784009809e3ce2402786269ff1e3c865fc784119bf1e978e4fc78ab09df1e3ac257c785b099f1ed78e47c78f669ef1e2dba5bc7a97183252d78f7bd9062652f1e100273c78f3894f1e189a63c78fff90f1e2fe27dc786069771e18226dc785a49371e8c2675c78b6e9571e3d9a65c78af49171e12ba79c7b90c9671e103269c78ac09271e2d5a71c78f569471e106261c7860a9071e2ea27ec784aa97b1e3b6a6ec78f6a857d29d8f1e433b63c307cad8f08233363c239c8d8f1e713d63c3134b58f17473563c7d94958f17f13963df31ca58f17e53163c2574858f48c70f665f31e3ce25cc78bf89b31e918e4cc786269d31e3ffe54c78f669931e90d244c784ae9e31e2c4a58c78ff09a31e2bea2230a463d431c4e8970c7b5799dbcaa18f08013063c79c4818f0c4d3fa3c75b4be8f096d37a3c2db49e8f156d3ba3d64e4ae8f0ce333a3c56048e8f3af321035ed1e2ffe5b478fff9ad1e8ff64b47b7239cd1e3cea534785e398d1e3fce4347865b9f51e105e5d478f379b51e3bbe4d478fef9d51e147e5547849f9951e2e7e4547864f9e51e3c1e5947a6659a51eb1f64947852a9c51e3b7251478b2e9851e594a414797929f91e9e765e47aa859dceadc8f08012723c79c4ec8f1e432b23c5ffccc8f1fff2323c208cf48f1e632d23d5e1cd48f1d912523c2e44e48f17912923c5bc4c48f17072123c569cf88f1e672e23c2d9cd88f17e72623c205ce88f16172a23c345cc88f1f172223c2a5cf08f0ae72c23c76c4d08f0a552423c5a9ce08f6c872823c59d4c08f1ee72023cb294ff0f2f252fc3c2094df0f4f3b27c3ca414ef0f0af515ca55e1e100267878f3891e1e189a7b87a64396e1ef30e6b878bf892e1e3eca7387a2c394e1e144a6387861290e1e75e67d878ac09761e3d9a6d878b529361e3aca758784b69561e16da65878ab69881a8b0f628706265e61e100259878f389a61e189a49878bff9c61e3ffe51878f309861e16c2418785839fa1e150e5e8786239ba1e128e4e878ee39da1e3f8e5687851399a1e124e46878b939ea1e194e5a8784639aa1e14aa4a87b6439ca1e158e5287841298a1e2fca428784b29f21e16ca5c8784ae8f6cad90f0c7529835321e189a74878bff9521e3ffe6487845a9121ef20e788785129621e184a688784129221e2cca70878fd29421e3d9a6087a1839021e3cc27f07858397c1e150e6f07862393c1e128e77078ee395c1e3f8e6707851391c1e124e7b078b9396c1e194e6b07846392c1e158e7307852a94c1e594a6307977295fea860f08013e83c79c4ba0f17f13683cebcc9a0f15813a83d941caa0f3f651fc15941e189a450784769a44af20f08012c83c79c4d20f0c4d2483c7ffce20f7c072883c5fc4c20f29052083c7d94fc0f15f52f03c2354dc0f17e52703c2574ec0f17e92b03c7b34cc0f0cc12303d4a0cf40f3af32d03c5604d40f16a52503c5594e40f096d2903c2db4c40f0ce32103c592412417c0784009701e3ce26c078bff9301e3ffe74078f309501e16c2640785839101e150e780786239601e128e68078ee39201e3f8e700785139401e124e60078b939001e194e7ffb846397fee17ca6ffb852a93fee594a77fb857a95fee5e4a67fba79d8ae528ff708013dfdc79c4b7f70c4d35fdc790c97f76dfb39fdd6e2ca7f7156131fdc2d8487f71df13efdc208cbbf7411b29115b7ee10024dfb8f389d7ee3ffe55fb85c8997ee2f2245fb8fc89e7ee13e259fb8ed89a7eeddf649fb93c19c7ee189a51fb9306987ee3dd241fb84f49fbee2aca5efb8b768be92ddf70c4d277dc7ffcedf74afb2b7dc7b34cdf70c25237dd4becf5f70b652d7dc57d4d5f7172d0f6a52bee194a72fb930687592a5f70c4d317dc259485f70c153e7dc329477495cfbb6859b3ee18aa4cfbbb5d9d3ee116a54fbaebd993eefaf644fbb47d9e3eee1f658fbb2dd85cfad1f71fff247dd3a8c3f8d70fb8fff943eeb6f660fb84df903ee2d5e7f7ba3bd97dee2b226f7b84a993dee3d26777b847995deed5d2677b86529a5ea8ef70bc93dbdd157419ad5b7b8fff9adeea2f64b7b8bda9cdee2cea537bbb8e98deeb146437bb8088295afaf76c7b054b575ee92f66d7b854b935ee2e7e757b8653955ee2d5e657ba0029b7aa8af715c93cbdc7724b2f715851bba5a5ee7ae60964a4bdd96ece2f76c7b2e3d545ee185e617ba429905ee17926aa8bf3dc2004bcf71653373dc794c9cf709533b3dc224cacf70a93333dc7a4c8cf71f133d3dc5bccb4f71db3353dc2fcc94f708f3393ddf4cca4f70b65313dc759484f70a253e3dc5a942b015c7bb83d9ceead8f7) (ReplayFast.packedGroup 6 0x66b785f691ade10567ab78ee596ade2c566ab7947492ade3b5672b78fd594ade167662b784b590ade140a7cb78426972de3e126cb78ec49d3d2996f54b73a5bde2dc800954b7bc5b89a32c96f68b7225bca1d4f16f1fcf2fcb562de196a3174b45bc79d4df2d48b7ab9b9c2de3cea50b78b9f982de570240b79cfc9fcde9e765f379d559bcde18b24f37847b9dcde13c26aa6ab9bd88dcce6f7637239bd0014f66f260d2d9bca1d4d66f1585259bc2ce4e66f1591299bc594cc66f1e53219bc224cfa6f0a932e9bc5bccda6f0bf3269bc7d94ea6f08592a9bd14dcca6f5f430f9f514de149a793795c0964de73f269379d9a924de49ea7137a79d944de125a613785a7904de107a7e378eb4978de140a6e379d6a938de71aa08bcbb1bc79c4ac6f1e43331bc7ee48c6f1fcf3d1bc5abcb46f7cb3351bda2ac946f60f1391bdd52ca46f0c5904bb588de2dc242378f709f0de13c25c37b21b9b0de3f9e4c378b579d0de12ee5437862c983c2c86f4005221bd8e8cf06f260d2c1bd2384d06f0801241bc79c4e06f1585281bc7c14c06f3b83201bc2644ffaf29dd2febc594cdfaf1e5327ebc254cefaf08932bebc2a4ccfaf1e9323ebc574cf7af0a332debc24ccd7af08f325ebc5fc4e7af085929ebc980cc7af0c2521ebc5594fbaf16212eebc2d24dbaf080d26ebc7e34ebaf2aab2aebc577ccbaf1f3f3d1c5175e180279d784b89675e128669d78bdc9275e2cf271d78abc9475e3cce61d784179075e125e7ed7865797b5e18126ed78b6793b5e800a76d7930695b5e96ae66d78f5791b5ed6ae7ad78ac296b5e150a6ad7859c92b5e2fee72d7a26b94b5e15c262d784f090b5ec7467cd78abb9735e2f826cd7862c9335e598274d794e19535e3b3664d78bd49eaa289af15913c6bd94acb1af1653346bc794c91af1577386bc224ca1af0a93306bc316481af16f33fabc2fccbeaf2cc137abcaaac9eaf1f653babc2e6caeaf084d33abc5f2c8eaf0af53dabcdbbcb6af165d0ff25ad5ea6ae2874a5abc32e4e6af5a5729abc5b84c6af1ee121abc27844d197d578bff9755e162e6d57852a85b9a9aaf17ff3bcb5d55e118e55578f839955e3d8e455785149e8e2f2af1f172cabc22bcd2af093f20025255e2b72715786009455e12e261578ee89055e18e27e578b389795e19626e5785589395e1162765786a09595e12b266578f849195e3d827a57857c87d62b4af0cb9143a5a95e4ff21670a52bd5ac4e4af1dd1292bc2ac4a8ad62578b639095e138e7c578fc39715e170e6c578b069315e156274578ee89015aa8af278506385915e1802445784b89e15e10a2585786289a15e2dce48578f539c15e3bce50578b069815e1452405786389fe5e4f0a1f8cafcbde8e4179d6f97bd1c85d7a9f2f7a390af35de5e124e5797852a8231acf2f08b523cbdea5cf72f1f952dcbd9a5cd72f4e9725cbdfa5ce72f519729cbda65cc72f659721cbde014fb2f40052ecbd565cdb2f159126cbdb79ceb2f0a853f3d5565e2d0a42e6b2cbc20048b2f1e713ccbc5584b32f0b613e4b5a65e2ffe499785979c65e14aa1ecea8cbc5ffcc32f0a3f20cbc2954193d7e978bff97a5e1a2e6e97852a82b9a9d2f71673b4bd6344ad2f7da70ac859a5e70ca469784739c59af52f08012d4bc79c4d52f57a7254bdc59ce52f4097294bc5584c52f0b61214bc5d1cf92f0c552e4bc5a44d92f1653264bc794ce92f09532a4bc224cc92f0a93224bc7a4cf12f0a8b2c4bc2fccd12f08f3244bd161ce12f0825284bc2b1cc12f0bb50f635025eb1ce7f17b57397c5ef9666f17b58b93c5e150a7717855c95c5eb5a66717862a91c5ef00a7b178ac896c5e800a7e7ab58bdb79c962f5ad3398bdff9ca62f61e9318bd505c862f08933e8bc574cba2f16f3368bc202c9a2f0a8b3a8bc5d2caa2f1f65328bc25548a2f2ce53c8bc79c4b22f0c4d348bc5fc4922f2d93388bc3244a22f3af3308bc3124822f09493f0bc7924bc2f0b51370bc78949c2f79673b0bc7ec4ac2f16f5330bc2b4c8c2f09d33d0bc2a4cb42f0b93350bc7e4c942f0bf3390bc782ca42f1f0b310bc2d2c842f6d273e0bc7b54b82f37d5360bc7b34982f16833a0bc25b4bb65541784009905e3ce244178b299e05e19a6581786489a05e10e248178fd89c05e16a2501786a89805e3f82401786248e402ffcf08012ff3c79c4dfcf1e8527f3cd754efcf5bd32bf3c5d2ccfcf1f4b23f3c232cf7cf08932df3c7a4cd7cf0b9325f3c334ce7cf169329f3c7f4cc7cf087121f3c7ec4fbcf1fc12ef3c312481396de7862a9379e2b2275e7bc029579e800a65e78b299179e3ca679e784a99679efcf669e784499279e152671e78f499479e3d0a61e78bbc9079e2d667ee78b7997b9e2e966ee78ed993b9e17e676e7862595b9e129666e78af491b9e3eca7ae7b7b296b9ed78e6850b573c2f2495cf16853973d6b4ca5cf0c553173d419c85cf78053e73d339cb9cf40053673df9eca0694ce784009d39e706654e7bc029939edfba44e78ae99e39e18423468ac73c79c4d1cf1e432473c25d4e1cf0b752873c7dc4c1cf0af12073c307cfecf0c552fb3d9d9cdecf159127b3c2f24eecf16572bb3c7ed42ebd6767862691d9e2ca67b678f2996d9e12a66b67844992d9e152673678f4994d9e1516636785f990d9e11e67d67989a9759e99966d6785f29359e3aca756784ae9559e144a65678f669159e2d4a2c00bcb3c7894b2cf0b5134b3c21c492cf2e450b6a5c59e10aa5167b7339859e2b0a4167855c9f99e2b225e67ac6896b4adccf5c672733c5644eccf09532b33d6344cccf1e932333c5b4cf4cf17472d33c2b3cd4cf0c1f2533d6b4ce4cf08712933c207cc4cf0bb52133c7fbcf8cf0d5116c95719e2b926c678ee49319e17927467ad699519e100264678f389119eb1a278678b489619e2ac2686784089219ec0ce7067bbd39419ed612771cb033c79c480cf1e433fd3c25d4bf4f0b7537d3d65749f4f568b24c85de9ef00a4944abd3c79c4cf4f16f123d3c7bc4f74f09f12dd3d8e9cd74f)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa433f97c772cbe5f17cb3797c5e8c9e5f0c3b3b97c24ecae5f1ff53397c7c348e5f1d893d97c78d418e15b2f85dc9f4bad65f25c32597d32cce65f082b2997c7aecc65f09fb2197de4bcfa5f4d2f2e97dd4bcda5f0c9d0fdf534be95f20a96ba97c3274aa5f1e7f3297c5cfc8a5f16af3d175e4be149a592f8b219a4be1486492fb6179c4beb45e512f8fc6984be109a412faa299f8be3bf65e2f8ee59b8be12f6254aa717c2d9cec5f1f4f2b17c79bccc5f1f6f2317c27bcf45f58cf1306568be12866a2f859d928be1176722f8ee5948be1856622f8efd908be16f67c2f8551970be17460abcb617c250c985f16e33a17c2b8ca85f1f8d3217c88041979442f86009e0be149a582f8bff9a0be142a482fade79c0be178a502f8be2980be199e402f84b79ff3e11de5fcf85779bf3e2bde4fcf842c9ef3aef9f09712be7c250ccf9f0c6b23e7c77ec5a017bcfb75c831bab79f0a4d35e7c250c979f17ff39e7d5b3ca79f16bd31e7c2ef4879f17bd3ee7c7c5cbb9f1fb736e7c22bc9b9f1eef3ae7c24fcab9f0bbf32e7c29fc8b9f0a553ce7c5c7cb39f0c5534e7c5e64939f58cf38e7dbb3ca39f097f30e7cc4d4839f0a613f67c32e4bd9f566d2d2b5bb3e17724ecf86219db3e5cf209faab67c5ffccd9f6e0f2367c31fcf59f0d172d67c2edcd59f17b72567c2cbce59f172f2967c33bcc59f0a3f2167c58fcf99f15bf2e67c76fcd99f778f2667c7e54e99f38652a67c5e64c99f7f4f2267c59fcf19f0bb93ba75633e131668cfa40290012919f0c013867c7f2ca19f1fab3067c3504819f09d10b385fd3e14c25f4f864e9bd3e800a4f4fba8797c3aee9f08012ba7c5ffcce9f1fff23a7c59fcf69f744f2da7c5614d69f0a6125a7c2ce4e69f4d8329a7d0014c69f704f21a7c7c3cfa9f1e4f2ea7c2804da9f260d26a7c2fa4ea9f0cf92aa7d423cca9f1e5322a7c254cf29f0a932ca7c7a4cd29f093324a7c22cce29f08f328a7c2c2cc29f260320a7c3094fc9f15652f27c2d94dc9f08a52727c5b7cec9f15b52b27c5834cc9f0ab12327c5d54f49f234b2d27c7e64d49f0a051e6c5293e1802724f8ebe9493e2c86624f8b7d9093e2bf67c4f8ee59713e2c566c4f8ae59313e10d66a56ba27c2004a89f0a613227d360c889f40053c27c2804b09f260d3427cc7d4909f457b28475c13e2ffe504fbb9b827dac09f0c4d2027c7594ff1f5e5d2fc7c2d94df1f16a515e853e3ea7c61782bbc7cae04af1f388133c7c5e648f1f34453dc7c5ffcb71f0d1f35c7c2004971f0c0139c7c5ffca71f0c5531c7c2984871f40053ec7dd43cbb1f260d36c7d7c3c9b1f167f3ac7d810cab1f17c132c7c28048b1f0d413cc7d15ecb31f508f34c7c794c931f095338c7cc7d4a31f0a9330c7c7a4c831f0a853f47c2ce4bd1f09333747c22cc9d1f1f0f3b47c793cad1f09d13347c28148d1f7c8f3d47d0bf4b51f58733547c27ec951f0c713947c20aca51f1f313147c7cec851f3d053d935f23ebc1e5c8f85269b23e2ffe4c8f84fb9d23e4c06548f8fcc9923e19f2448f86969e23e125a588f85f69a23e2bda488f9d6c9c23e156216dea847c2644c11f15912047c7b84fe1f09e11dc157c3e10026f0f865c93c3eb4ae770f8b7095c3e3dc2670f84f091c3e63ea7b0f9bba96c3e2b926b0fb60992c3e1322730f841094c3e730a630f8ac090c3e11267d0f86499743e3c666d0f8b999343e152637f4ba87c5dccaa1f736d38d45943e3e76450f8bfd9b372f21f09712c87c2cecd21f1f3b2487c772ce21f082b2887c31acc21f1fab2087c7c24fc1f1f3105385783e13c2652ab707c30049c1f0a4d3b07c2954ac1f680f3307c22a48c1f0ca93d07c20dcb41f0ab73507c76dc941f25c33907c5d14a41f0a453107c7f74841f3d793e07c5a64b81f0a1b3607c586c981f1dcb3a07c5f2ca81f0b3b3207c7e34881f084d3c07c34345aa9580fa00294ddad01f17992407d803ce01f0c552807d194cede5600fabfb9003e14c27ff7b3fb97fde119e6ff78b3793fde2ede77f7bd1c821baafef091f3b7959fde100247f78f389efde189a5bf7aebb9afde1a724bf78ba29cfde148a53f785dc98fde2b7243f78f5c9f7de40665df7bb799b7debdee4df7b77b9d7de125255f78694997de2e5245f785eb9e7de3e6e59f7aa669a7de2bae49f785749c7de53ba51f78624987de3c9241f78b999fbde67f215d8af7bc799cdf6d6ef7ab7b93bde3cea76f784179be5aadef0801337bc30048def0a4d3d7bc790cb5ef0ce5357bd6ddc95ef17c3397bc24bca5ef083f317bc7efc85ef0a4f3e7bcae04b9ef3881367bce7e499ef0c9d3a7bc7f74a9ef3ad5327bd6ca489ef08bd3c7bc3434b1ef15ad347bc975491ef6779387bc2394a1ef0bed307bc77b481ef2eb93fbbc5f84beef1e1137bbca7749eef0d413bbbc7ba4aeef0b4133bbc29a48eef15813dbbdbf74efc55b7785fb9adde800a4b77a9bb9cdde195e57b6a9bbcb9d4c6ef16e121bbc7b84faef09e11b06575de8ca66d778400935de189a7577bb79955dee0ee65778494915de1a52797784d3965de17ae69778beb925de3e6e7177845b945de570261779cfc905deb4ee7e778459979de47f26e778f49939de2b92767784a9959de10b266778ac8919de13c27a77aadb82b5ab4ef0ce5353bc2ba494ef16e9393bc32e4a4ef0b39313bc787484ef0a773e3bc575cb8ef1ed7363bceaac98ef20d53a3bc8fb4a8ef157d323bc2df488ef773b3c3bc3164b0ef1efb343bc337490ef17cb0b3d5c1de8bae6076a83bc28942ac96077afdb901de107e7fb7bd1c8337abf6f77b737dbc5f9c9f2d4fb785ae87f92ef6f7bb72bdbc34fccf6f2b8123dbce7e442e97bb7a45b96ede19726bb7864e92edec96e73b78b7094ede3dc263b784f090ede996e7db78f3a976de11ee6db795c0936de73f275b7862c956de12e265b78526916de128679b7bd1c966de9ed269b78fee926de75aa71b79ebc946de117a61b78686906de2b5a7eb7846e97ade15466eb7849693ade768276b78efd95ade100e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f8d229fc2134f27f082b2c9fc59acd27f17fb2737524fe1002713f8626944fe8c7e613f8f62904fe138a7e3f8b66978fe3ace6e3f8ba7938fe14de763f8680958fe1102663fb22a876ba8c7f5fdf3d1fc34e4b47f15b9351fd10fc947f0a61391fc219ca47f1799311fc223c847f1e0f3e1fd30fcb87f1ecf361fc7a7cb01d4c3f85fb9d0feea1e543fa002990fe161e659ea21fc2004f07f0c4d2c1fc34a4d07f09a7241fc2f5ce07f1f37281fc24dcc07f1799201fc2984ffbf73f50f7457f7e10026fdf862693f7e4b8677df8bcc95f7e14c267dfb1ef91f7e12527bdf869496f7e134e6bdf85eb92f7e3e6e73df849b94f7ee7ea16e8b1efc200487bf0c4d3eefc5ffcbbbf72ef36efd3d7c9bbf0c7f3aefc345cabbf0b2f32efc28fc8bbf15bf3cefc567cb3bf750f34efd001493bf73f538efdcb7ca3bf704f30efd810c83bf0be93f6fc2804bdbf0aa5376fc55949dbf0c253b6fc7b34adbf1e69336fc7ba48dbf16e93d6fc5614b5bf0ba9356fd96a495bf672904995cb7e2ffe52df865c98b7eb16e42dfb67a9f37e3cbe5cdf8b6f9b37e13ee4cdfab589d37e3f3254df859d9937e2e7644df8f9d9e37e197658df8ee59a37e2f9648df84159c37e2c5650df8f879837e2b9640df858d9fd7e19365f5f8fd59bd7e10b64bf0a7afc2004eebf0c4d2bafc790ccebf085923afd32ccf6bf79af2dafc20acd6bf1fcb25afc7eace6bf171b29afc2a6cc6bf1ebb21afd7fbcfabf585f2eafdee7cdabf0b9d26afc5e74eabf0bc32aafc5f0ccabf0d4d22afc7a7cf2bf1fbf2cafdd43cd2bf400524afdcfd4e2bf0cb928afc27a4c2bf525f20afd96a4fcbf15c92f2fc7724dcbf3833272fc86b4ecbf15d32b2fc774cccbf0893232fc2a4cf4bf1df32d2fc7fccd4bf0c8b252fc8564e4bf7b1d0ac05497e1002625f8b299097e3ca67c5f84499717e15266c5f8f899317e2fe6745f85f99517e42b2645f8ac09117e1022785f855283252b0bf1e43342fc570c90bf1dc3382fc79fca0bf750f302fd62dc80bf095f3fcfc7b7cbf3f5cd137cfd5ac49f3f1dcb3bcfc22ecaf3f1dfb33cfc30ac8f3f0b7b18c55ee7ef33e5b9f8bcf9ae7e2d5e4b9f8b9f9ce7eea1e539fa00298e7ecb3e439f859c9f67e151e5d9f85a79b67eeb3e4d9f85029567aeb3f77370efb5567e48b26162b2cfdb3d48b3f4763317e5e67e1972599fa8cf9a67e3d9e499f864f9c67ea63e5376a8cfd6e2cc33f661f20cfd4c7cfd3f4e9f2f4fd96a4dd3f6cf523b153a7e3ce2769f8f2195a7e2aea669f85ba91a7e3ee27a9f857896a7e57166a9fb84f92a7e2e66729f8f9994a7e1566629f844990a7e15267c9f85c99727e3e266c9f8bf99327e8422749f85f99527e15e6649fa86e9127efcd6789f8b709627e2e22689f96009227e154a7b9cb84fc7ba4a13f09e9304fd1c7c813f08933f8fd0844be3f1f85378fc783c9e3f5c1f3b8fc32d4ae3f175f338fdc55c10bd471f86269ec7e2ee65b1f8ef99ac7e66b24b1f8b269cc7e3cd2528aa98fc2004c63f1e71218fc790cfa3f0a8b2e8fc262cda3f58cf268fc224cea3f0b932a8fc2dd4ca3f1733228fc5dccf23f1df32c8fc2e2cd23f79cd248fc764ce23f09e9288fd62dcc23f1f8f208fce114fc3f085f2f0fc5d7cdc3f0ab1270fc5604ec3f56b12b0fc5f044f79661fbe599187e3f0a7a1f95c59687ed03e6a1f8f749287e13d2721fbe0f9487e933a621fae0f9087e4b0a1772be0fc32d4c03d5c1f86269b07e933a4c1f86799d07e2b26541f86a59907e3f06441f8bc19e07e2d5a581f857687b32d03f0ab3240fc2e4ce03f0af3280fd62dcc03f15cf200fc2f3cffdf715705fb57fbe3ce26fef8f7893fbe13e277ef850b95fbe2e2e67ef857391fbe152e7bef865c96fbed3de6befb9f785e9a97df0ab106385cfbe9cc653efb0b198fbeaa9a43ef84bd9f7be16f65def8af39b7be3b964def86159d7be2ed655ef845d997bee9b245ef8fc69e7be109a59ef8f069df3ad3df09e124f7c219ce3df2b8b28f7c579cc3df715720f7c7b9cfddf58b72f77c32d4dddf17732777c33cceddf58d12b77c224ccddf15932377c5644f5df0a8b2d77c5d2cd5df0d4b2577c7e14dec972ef860094bbe149a62ef8bff90bbe3b8a7cef85e2973be3f8a6cef85b3933be3e9e74ef8f37953be15de64ef8fc0913be10b278efa659963be105668ef8f55923be3f5670ef85ed943be107660ef84fd903be9ede7f6f85f797dbeea1e6f6fac5b935ba9edf09713bb7c250caedf0a4333b7c590c8edf6c2f3db7d68bcb6df1f8d35b7c213496df44af39b7c5e8ca6df1ff131b7c232486df2ca13eb7c31c4badf175936b7c2f542fa14d6f8fd79d5bee2de556f8637995be12e2456fbbf49e5be72aa5cd0acb7c2094d2df0cb524b7d667488c5716f85fa945be3da21fd4b0b7c59ac82df1f3b3f37c5fecbcdf1f8d3737c21349cdf5af13b37c5b24ac11566f8400999be3c3a466fa9d79e9beb75e5a6f92e19a9bec4de4a6fbe379c9be2d02526f8bcc9c6bac4df17ff2137d194c3b7d7c6f8400971be189a6c6f8bff931be2f32746f8530951bed75e646fb8d7911be1252786f8694961be1652686f85eb921be186e706f8f9b941be176e606f849b901bee7ea7fafbcd797ebe15d26faf862c93ebe2b0a77af854295ebe15ae67af84f091ebe3fd27baf97ca85642b75f0bb935d7c5e64975f0c9d39d7c29dce35d53af8bff98ebe2d8a43af851b9f6be2ede5daf86779b6beab5e4daf85dc9d6be193a1deeaad7c3274cb5f1def22d7c2164f35f4cb32cd7c20acd35f1ebb24d7c27ecf25d71af8bff946be9c5e61afad97906bead5e7eaf863f97abe1a2e6eaf859793abe147e76af8adf9e8baad5f42af3357c285c8d5f16173d57c5c5cb55f6b2f3557c3164955f17a73957d2be4a55f09e13157c2984d54d42afba579f2be2b3a5caf8f179b2be3fbe4caf8bdf9e8bae95f08593597552be3e5e64afbb9b825da895f09713c57c250cb15f0ce53457dec9c915f34053857ddf3ca15f2d553057c590c815f) (ReplayFast.packedGroup 6 0x74d8e620c25c518830a4d7a20c2c4568830bed6a20c27b5288315ed7220c77b5488315996220c34450883174917d07e1061002b8418626b61063ffe98418ae4ba1063b92a8418b42b21067066884190d6bc1062ba6b0418ee9b4106112690418549b81062f26a0418b29b01062b6680418ef9bfe061216bf818b85b7e0617169f81a9adbbe06154aaf818fd2b3e06194a8f818ac0bde0673e6b7818f66b5e062b6a97818b48b9e069726a781848ab1e0617ca8781a814bee064a164228ddc0c2005b7030c4d4dc0c790dd70358cf55c0dd43d970350dd45c0d62dde7038e0159c0c224da7031f1349c0c214dc7031f5351c0c574d87030a3341c0c5fcdfb03088b5ec0c292dbb03174b4ec0c2b2ddb03383356c0cd7559b037ee346c0c794deb0309535ac0c354dab030a934ac0c7a4dcb03159352c0c7e4d8b03175342c0c30cdf3030bf35cc0c7c2db303158b4cc0c312dd3030ccb54c0c252d9303157344c0e9205e3031f0558c0c2a15a3031f3948c0c260dc303158350c0fea0583030a0140c0c2045fd030aa55f40c2345bd0315654f40c3095dd031ecd5740e5a059d0357654740f3805ed030ae55b40c5b95ad031da3041165a063ce2e6818bf8a9a06a472c6818f70a1a0615ca1e88fd40c200575031e716d40c313535031e437540c560555030d316540c5b8515030a257940c559565030ca56940d42a525031ecd7140c5fc545039c816140c3305050309ad7e40c2a2579031e5d6e40f520417c99c818400bb206189aac818f21b32062e828c818556bd206f9c6b4818bf2b5206104694818b0ab92063c2a0ce2d240c200589031e714240c3135f1031e435c40c7ffdb103e3014c40c5fc5d1031f515440c304591038f014440c5605e1034aa35840c5b85a1030a254840c3305c1030ca55040c7b3581030aad4040c5ab5fe030c155f80c760dbe0315f54f80c568dde030d435780c21159e0317f90ffe63c063ce2f7018626adc063c86d7018552a5c062acae7018612a9c063d9ac701e700a1c061046fb01c580aec063b06db018f51a6c06108aeb018524aac061a92cb01b76891a8b16031e717980c31356603176d6980c2bb5260342070b4a78c061002a3018626b0c063c8683018f70bf4076a02bd018ac0b740611a29d018408bb406fcf2ad01be71b34063d9a8d018b3ebd406b8260822da80c79c5aa030c4d4a80c790dca030a255280c55958a030ca54280c7b35f203b1015c80c3305b2030a894c80c3225d2030c155480c211592031e5d4480c32b5e20327c104116c4061002d1018f38a4406189ae1018f21a84062e82c1018556a04062d5afe01be71af806182ade018ec1a78061046ee018b44ab8062ec60844e700c5b74aa718e018400bd8063ffeb6018b29b58063be696018b85b9806cb52a6018ae4b18063b9286019c19be806435aba018ee9b680615269a018ff9ba8061916aa01bd8eb28062b028a019cf9bc806144ab201bca285a43a4031e714900c790dc40317ff5100c5e6584030a614100deffdf80315755e00c2dd5b8031fc34e00c32ddd8031e6f5600c5f7d98030a3f4600c78fde8031f715a00c2bc5a8030c9f4a00e1005c803173f5200c2ee588036f37219f610061972f801adc5ae006953ed801f800a60061516e801a98faa0061126c8018f5ca2006f39a1f8ef800f4005600315b90f077400613d290018f74b80068e3ea0018449b00063e268001a1089fffebbc65fff8fc29bffe3c1e4fff8fc79dffeb83e57ff865a99ffe2ebe47ffa52b8217af7ff1e432dffc5ffcd7ff6eff25ffc770ce7ff087729ffc27bcc7ff0c7f21ffdd43cfbff4aff2effc79fcdbff58b726ffc257cebff1edf2affd5ac4cbff0b3b22ffc5cecf3ff1f3b2cffc772cd3ff17cb24ffc20ace3ff15cb28ffc31acc3ff0b1b20ffc326cfdff1fab2f7fd255c111d6eff8bff93bfea5fe76ff8f6795bfe1a6e66ff85d791bfe2b3e7aff8f4f96bfefd9e6aff8bcf92bfe10b272ff85dc90cfaa5ff0801317fc79c485ff1e433e7fc5ffcb9ff1fff367fddefc99ff1fd73a7fc7d3ca9ff162f327fc2cbc89ff17713c7fc33c4b1ff08c3347fdf2cc91ff1f85387fc5614a1ff5b8b307fd7efc81ff457f3fbfc27a4beff627f37bfc2a2c9eff168b3bbfc262caeff089333bfc2a4c8eff0b933dbfc5dccb6ff1df335bfc5c2c96ff0b8b39bfc7fcca6ff0c8b31bfc764c86ff58b73ebfdec74baff15f536bfc56049aff16e13abfc2894aaff15a932bfc7aa4cd21457f84009e5fe3ffe597f8b999a5fe3e66497f85599c5fe1126517f8549985fe1726417f8f899f9fe2fe65e7f84459b9fe17e64e7f8f859d9fe15e6567fac5b999fef63a467f8afa9e9fe2b025a7f8b709a9fe144a4a7f8b489c9fe17ca527f848a85592c4ff09e9213fc7ba4f8ff5c1f2e3fdb824d8ff0cb5263fc2cece8ff173b2a3fc7cecc8ff0bcf223fc573cf0ff1dcb2c3fc5f2cd0ff082b243fc572ce0ff0c6b283fc2c6cc0ff0c9b203fc7eacff7f73093ff757efe2d5e6fbfaa5793efe17726f3ebbdfd633caf7f750f33dfdcfd48f7f52bf3ddfc27a4b77f1ee935dfd66fc977f6cf539dfd8bf4a77f1dc931dfce0cc877f21ad3edfc574cbb7f1dd336dfd778c9b7f08933adfc2a4cab7f1e3332dfc77cc8b7f0b333cdfd2cfc8e7d59bf84009a6fe189a49bf8f219c6fe173a51bf8bce986fe1a9a41bfa92f9fafecb525ebf8ee49bafe70664ebf90d69dafe2ba656bf8ee999afe112646bf85499eafe3be65abf8ff99aafe42b24abf8ac09cafe7e1a785ea95fc5ffcc57f0d39215fc5614f97f0a852e5fc32e4d97f0b39265fc970ce97f7ee32a5fc594cc97f1e53225fc224cf17f0a932c5fc7c4cd17f0d33245fc24cce17f0bf3285fd3cfcc17f1f6f205fc56fcfe7f1fbf2f9fd85a4de7f0c59219f53cfe8e7e773fa59f95cfe17d2673f84f09786a8e7f08013d9fc5604b67f0a25359fd62242ac94b3f84009ccfe1402533f855298cfe46322602a19fc25c4fa7f09432e9fc5a74da7f0a9d269fd3cecea7f35c12a9fc7aecca7f)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d9b5030c25ed80c3161b4030c5fadff434d4d05626fe86149adfa184a1a7e861486efa18b21abe861006cfa18571a3e86fb1af7a18496ade863d76d7a1841593b0b2f430a4d73d0c250d4f430ce563d0eb6850f43718d7dd0c772d774315cb6dd0c7cad3743176b75d0c2aed57431dfb65d0c7b2517430aa379d0d5535674317ab69d0c7ead2743086b71d0c5f2d4743082b61d0c58ad07430a3b7ed0c7ced7b4315fb6ed0c2e353b430a4376d0f4a842c85ada184b8b3686111a8da18486bd6862e1ab5a18564b9683ab43c4a10ad765687b5821f1ef2d0c250d4b4386a162d0c29c50b430c717cd0d0e3573431ea16cd0dd43d3343400574d0c8fe55343aea164d0f7a8513430aa378d0c77ed63430bfb68d0c5fed23431dcb70d0c5f2d4343082b60d0c2aad034316fb7f50c27ad7d43161b318677a871d429ea184fcbba8611ba5220d750ddcdd9d43c4a10bbb63a861286f6a18fd1ada8612fad6a18abea5a86158ae6a18be8a9a861736c6a18be585aab0d4309437d50c2ead75431fab6d50c21ad35431dcb7550c20ad5543162b6550c77ed1543179b7950c57ed65437835055174a863fea92a1840189a73c54317a30ffa68a862c52c2a18ad3a0a863faefca1851baf286196edca18adba72863b6eeca1843bab2861a6ecca18f1ba328614c2f4a18bccb528369431fa3055175286b19e94a1b9fab9286ea1ea4a1df90b12864c1a84a1a86ebe286cb3eb8a1fc20b6286150a98a1859cba286fdc6a8a18b29b22863ca688a18449bc2861526b0a18f89b42861a6690a18499b828617e6a0a1a39fb0286967e80a185f4bfc8613c2669adf90cc4d57701df21d8e0a7c863c6eef218b1babc862e3ecf21b451a3c862d9ef7218473adc877642d721858fa5c870e42e72184d7a9c86159ec7218f0facc830e431f4f7d90c7dbdd641bb218bffb6c86165e9b218adfbac862ffeab21868fb2c86163e8b2184d7bcc862b5eb321f4e0b4c862f329321a329b8c86143ea321bb79b0c86183e8321d4e0bf48610b2bd21e890b748610569d21e690bb4863e3ead21a19f9e6bb9a430a834690c32e5ea4335655a90f9f05aa431ea14a90cae95ca4315a15290c7c4d8a430c934290c5a4df24308935c90c2a4db2431e934c90c20cdd24309735490c58cd92430bd34490c7d2de24338335890cd755c241d12184b8a4486c2de0942f090c7ead42430a716090c59c502431fd17f10c79457c431e716f10c25c53c431e437710c250d5c43f4216710c21351c430b3b7b10c32ed6c431dcb6b10c58ad2c430c6b7310c77ed4c43085b6310f48850c430ac57d10c2fe5744309056d10c341534431f097510c2a8d544308896510c5a8d144317f17910c208d64430c111fee748863ce2922184b8b88863c86a2218ebcb08862b1282218422bf086f21ebc218f84b70863b1e9c218424bb0863ff2ac219cf9b30862fe28c21aad48208be8431e715a10c25c5a8430af54a10c7625c84390215210c7e3588430b3b4210c32edf0431dcb5c10c58adb0430c6b4c10c216dd0431f095410c2125904309054410ce7cde04317f15810c2b15a0431d790f446408612e2e0218464a80863e12c0218635a008614d6ffc18ee5aff062f96dfc1861da7f061276efc18607abf061286cfc18672a3f06919ef7c18ee8adf061962d7c18ffaa5f0618461f0cf3e0dcfd54f8309e963e0db3d50f831ee97de0c5ddd77830c696de0e67053783082b75e0c7f2d57831fab65e0c266d17831ebb79e0c2bed67830c0f69e0c33e527839dc171e0cd16547830ac561e0c216d0783162b7ee0c32ed7b831f8d6ee0f370410999dc1aef1bb706c026adc18ee4886b39b83094346e0c2b15eb831d9b5ae0c2e6dab831dcb4ae0c5f2dcb831f2b52e0c286d8b83554d42e0c5665f38309e35ce0cb555b383090d3bda667062cd6650ef4e0c56e4181da9c184c5b2706800a89c185c9bc7063b262ba4d8e0c3155a3838ec148e0f5305c3831e7550e0c5f9d838308b740e0c2addfd831fcf5f60c59bdbd83083f4f60c30fddd830d3f5760c2cfd9d83dac1054f63b062f72f6c18f33adb062faed6c1841ba5b06119ee6c18417a9b06125ec6c18697a1b06195efac18557aeb06139edac1c660a6b062f32eac1ac67aab064c1acac18530a2b06e7eaf2c1ba87acb06a1bad2c1fc20a4b06cb3ee2c1bf71a8b06150ac2c1859ca0b062ca6fcc18f29af3061126dcc18549a73063e26ecc18699ab3061266ccc185f993cfb19830c9d7a60c5e6569830a615dc075306149a94c184a1b93078682a4c18b5eb1306177a84c18bdebe3063e2eb8c18fdbb6306115e98c18f77ba306127ea8c185dfb2306144688c18691bc306173eb0c184b8b43062f3290c18530b8306f2aea0c1ba87b03064c1a80c1a86ebfd077702bf4184bfb7d07f0829f4185dcbbd06c5faaf418621b3d0616728f418b7dbdd063df6b74184fdb5d062bf697418647b9d061a9ea7418ee5b1d062f9687418415bed062c56bb418635b6d063c769b41851dbad063e76ab418435b2d063f1a8b418426bcd07c682b3418f84b4d063e1a93418ec492fbbc683097151a0c7fc4e699c3418400a0d06189afd41ab37af506c4dedd41a49fa7507ca82ed418494ab5061a52cd4184d3a350617aef5418f9bad506126ed5418bcca550614c253def2a0c20054a831e7162a0c5ffd0a83fc417ca0c7a0572831ef16ca0c27c5328315a774a0c2d9d52830a1764a0c345d1283171778a0f4505628315b90433745062f3291418530b85078282a141ef208579b82830a9740a0d0cfdfc830c595f20ddcdc2f4dde41865ca79076c82ee418ba5ab9061126ce418bb9a3906b16ef641cd2087b9b6c8335d56b20e69052c831ee77320d62dd4c8317736320c33cd0c8308937d20c564d74830a8b6d20c352cdec99a41ab58ba9061676aa418b9db29063e768a418ee5bc9062f96b2418415b49062b9692418635b89061636a241864db09063f568241b8ab8219bf88308015e20c3135b883d2014e20c7b15d88309c5371f6b1062c22) (ReplayFast.packedGroup 6 0x97d7dc8c55f577230a9d6dc8c210d37230d5575c8c79655723ed9165c8f0e4517230cb179c8c35056723176969c8c2b4527231e9971c8c7e25472315e10ef470e46180283918588bf64614e2bd91a1c6b76462e6a9d918f9085983db230ab156c8d1d343c71cd91cf08a3646111af591cad0ad64612e2d59184a1a56471322e5918611a96462dc6c5918521a16462bf6f991bb10ae6462c56d9918ac4a66463df2e9918435aa6462ce2c9918f50be2431323f29178c8e1a856323fa9168c8c290d2323164370c8e064543231f0d60c8f65851d21819184a1bfa463c76be91849db7a463b969e918be5bba463b36ae9185fdb3a4769420ac4c748c25c5ed231e355b48c31c5ad2315894b48c2b15cd231d9b5348c772d8d230abb4348c77ecf031fa9184a1aea462df6da9184fda6a463b96ea918415aaa463bf6ca918bcda2a46ffaa0aa2f948c300565230c456948f65852523eb117148e62454523082b6148c34ed05231f3b7e48c5fed79231f0d6e48fe24539231ea17648e524559230a716648c59c5192340197a48c32c569230ad16a48deaa42df5949185d5b924610d6a4918ee5b12462c568491855d9bb0bf123750f5c48d0015b12373f5575066246149ae89184a1aa2463f96c8918495a22463f56f0918af5ac2462e36d091854da42463d76e0918fbda824613f6c0918521a02462c86ff11ef88afc4617468510ef88c250d3e230aa37788c77ed5e230bfb6788c7fed1e2308077b88c772d6e2317cb6b88c30ad2e23162b7388c766d4e230b3b6388c29ed0e23097b7d88c22ad76231f6b6d88c586d3623093b61f07ac46149aab1184a1b2c471a228b118551bcc46ec42b3118efdb4c4617f693118bfdb8c462c86a3118ee5b0c462f9683118415bf4463fd6bd1184bdb744612769d118f86bb446b4d2ad118faeb344618da5768c688c2935ea2308dd5a88ea445aa23082b4a88c7aedca2309fb5288c290d8a2316434288c79f5f2235a695c88c24b5b2231f0d4c88c5fb5d2237ca30f1d6a4461a76c9118ebda24462c0ef1118f86ac4463e7ad1118b31a44463cfae111a6eda844612e2c1118f1aa04461932fe11bae1af846ca52de1184c4831c33c23d96147087b8461286ae118f9db38462ff64fe8c708e5685ec23d6115b08f88457fc1d6118526a58461286e6118bfaa9846171ac611859da18463e76fa11845dae8463b96da118415a68461856ea11855daa84613f6ca1185bda28461486f2118b21ac8461746d2118f3ea484662961f3cf108c3415442309716108ee04504230b8d7e08c2ced78231f3b6e08c32ed38231dcb7608c20ad5823162b6608c26ad18230abb7a08c77ed68231fab6a08c27ed2823085b7208c290d482378196208c2b1508230a037c08c5624e9e9b81184b8b60463b1298118bc4ba046158aa8118ecdb20462f3688118ee5bc0461056b01184d5b4046157690118efdb80463f56a01184fdb004614868011bc0cbff86140674f4dff0c250dbfc30aa34ff0d4dd5dfc31dfb57f0c2fed9fc317fb47f0c7fedefc308075bf0c772dafc317cb4bf0c20adcfc30c2b53f0c58ad8fc31e2b43f0c2eadf7c3089b5df0c766db7c30b3b4df0c29edd7c3097b55f0c5ded97c316fb45f0c22ade7c31f6b59f0c27ada7c3161b49f0c7f2dc7c3171b51f0c7aed87c317eb41f0c25acc639fde184b8af7861286dde18672a77863e12ede18635ab78614d6cde18b35a378612d6f5e18ee5ad7862f96d5e18415a57862c56e5e18555a97861756c5e1861da17861676f9e18b7dae7862b56d9e1849da67863d76e9e18403aa787d5c2c9e1ff70a27872b42f1e18521ac7862c86d1e1b9bea4786f032e1e1e0f0a8787c5420b8ce0f0c250d03c316e30f867fb861802bee184a1b7b863f029ee18520bbb8617deaee18521b3b862c868ee1c370bdb862dc6b6e18f86b5b86154696e18f1ab9b8612faa6e18abeb1b862fa20c70c370c250df5c30b8d5d70c5e8db5c30aa34d70cab44e319eae1ecb0aab869e7695a0e570c25c515c308497970c7fc565c393616970c78f525c395a17170c293545c3169d6170c2a7505c3d9617e70c24b579c30abb6e70c5aed39c31ebb7670c26ed59c315bb6670c772d19c317cb7a70c20ad69c30c2b6a70c58ad29c30aab7270c2ead49c31d9b6270c316d09c315db7c70c30ed71c30b3b6c70c22ad31c31f6b7470c241d51c317fb6470c276d11c30a2b7870d553561c3e7616870c2e3521c309057070c300541c309436070c339501c3a5617fb0c7b257ec30c236fb0c2f8d3ec3173177b0c22c55ec31ff567b0c210d1ec30d417bb0c2d556ec315d16bb0c59c52ec309c1061a79d8612e2a76184a1b1d86111a87618486bed862e1abb618b64b6d8611929b6185aabad861546ab618562b2d8618e28b61a1c6bcd863f46b3618b7cb4d8655fe17d0c9b0c25c5c6c395a151b0f658586c3bd6141b0c5b25fac308c956d06f586120add6184a1a75870ac2ed618611ab5874ac2cd618415a358613f6f5618b21ad5862f46d5618fd1a5586171ae561975882b134ac31f3b62b0caf0417198561de30be5863d42b961ccb0a2983b2c3dac10ad7665861802e9618672aa5872f42c9618b98a25871cc2f1618b7dac5863df6d16184fda45862bf6e1618ee5a85862f96c1618415a05862c56fe618ae5af9861476de618f9da798610d6ee6186a0ab986171ace6191bc859c31cc30a4d7b30c250d6cc30ce56b30c290d2cc316437330c200d4cc30ae36330df6350cc3092d7d30c2aed74c31dcb6d30c2ead34c30c3b7530c2ced54c316716530dda3417198a6184a1bc98619cab2618551b49870d4292618efdb89862ce2a2618ee5b098618768261859dbf1862df66e8cde30c25c5b8c30a4d4e30c250dd8c3750f5630d001598c323f94630f5685e8c397a15a30c2325a8c31f314a30c22c5c8c317495230d3b0d88c3082b4230c2bedf0c309fb5c30c290db0c3bfa14c30c2a8dd0c30c835430c77ed90c30bfb4430c7fede0c317ed5830c772da0c317cb4830c30adc0c3)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xadb18ecdb36c616768db18ad5bd6c63cb6b5b18fedb56c613b695b1a79bb96c7cca22d84d2d8c25c58b638eb142d8c78f5f3634f3b5cd8c2aedb36316bb4cd8c7aedd36309bb54d8c56ed93631dcb44d8c5f2de363082b58d8c30ada363162b48d8c2eadc36315db50d8c30ed83630b3b40d8c22adfd631f6b5f58c241dbd63166b4f58c276ddd630a2b5758c2e359d63554d40e863ac76062f6b1f3e8adac614c2d6b18bcca5ac69e6ee6b18482a9ac6158ac6b184fca1ac70da2fab184a1aeac61546dab18efda6ac63b96eab1b8c6aaac61162175ee558c22351563e4b17958e4ac56563e9316958c24342ebd92b184b8b8ac69e76a2b18b4eb0ac6157682b18f5dbf2c61376bcb18ee5b72c610569cb18615bb2c61556acb185d5b32c63b368cb1862dbd2c62bb6b4b18b35b52c62ff694b184eda7b43c96309715258c250d89631ff14258f7cc5f1630d3d5c58d3cedb1630abb4c58c7aedd1631dcb5458c20ad916317994458c2985e1631d9b5858c301da16317fb4858d3cddc1631ef95058c2b1581631de34058c2a8dfe6316635f98c55f43c1ddf3184a1a7cc7ae62ef31e168abcc61846cf318b71a3cc61486f731bb10adcc63df2c730eb98c250d2e630c457398c778d4e63eb116398c23dd0e63179929577ecc61802bb3184b8b6cc619ca9b318588bacc74da2ab3184f7b2cc63cfe8b31d5e8bccc79262b3318446b4cc7b26293318ff8b8cc74a62a331e168b0cc7312283318622bf4c7d622bd318415b74c62e569d3185b5bb4c61a76ad318bfdb34c63e1a8d31ca48bd4c7ca62b5318b38b54c63f129531856082f83ca6316d10447694c61286c5318611a14c62dc6f9318521ae4c79da27620ec98fa4c53263090d0f6f7a4c612e2a931f66887c23926309714498c250de2639bd15898e5f45a263b0314898c2b15c263ae315098c7c25826360754098c59adfc63096b5f18c20adbc63162b4f18ec345dc63080705516b8c61286ce31dd18a38c74ac2f6318415ad8c613f6d6318b21a58c63f46e6318551a98c63bf6c6318ee5a18c6e31afa31845887b7b74630c016d18c2935346309437518c339554630c236518ec3451463082b7918c32ad646308eb6918c58ed24631f3b7118c341d44630b8d6118c7fd5046388317e18c58f5786309dd6e18c2b8d38630a437618c5bed58631efb6618c57ed18631dcb7a18c5f2d6863162b6a18c572d28630abb7218c76ed4863086b6218c24b50863554d7c18c75f570631ec96c18c5cc530630d417418d293d506309c16418c7b042cd9883185f1bc0c618061eded818c250da0630ce54818c766dc0630b9b5018c5e6d8063085b4018c772dffa317cb5fe8c20adbfa3162b4fe8c77eddfa30a3b57e8c27ed9fa30cbb47e8c290defa316435be8c2e35afa3737d715065f46120ae7d184b8a9f461286c7d1e7a8a1f463e12fbd18611aef462cd6dbd18415ac34337a3097175e8c7fc5ec21abd184b8b2f463c7a8bd1869ebcf469e76b3d18b4eb4f46153a93d1855db8f462d76a3d18f5db0f46137683d18addbf7463b96bdd18be5b774610569dd18615bb7462c56add18555b374617568dd18ecdbd74618b6b5d18aedb5746187695d1859db9746180ea5d18455b17462b5685d18fb5be7463cb6b9d18fedb6746120e99d18b35ba7462ff6a9d184edb2746145689d1aaa6bc747fda2b1d185c6b474783a291d18ff8b87462f12a1d1f32882b1383a3097140e8e43843e11fed184b8afb46111aded1f768a7b47cec21f08f768e3b455da30ac56768c2be4111d8ed184a1bdb46188ab6d18ef1b5b46154696d18b31b9b462afa088ed368c5e6595a1c6d1ecb082ebb0da309437d68c308d75a317dd6d68ec34535a3082b7568d3b0d55a36fc320a672b4744a28ad18bf7bcb46175eb2d18bcfb4b46b19e92d1e1a8b8b47bea2d8d0d168e8845e6a1c2d1c350a0b47f522fcd18521af3462c86dcd1c748a73470322c1e0f668c31ad59a30a6b6668c59ad19a3096b7a68c772d69a317cb6a68c20ad29a3162b7268c5bed49a3093b6268c7aed09a308077c68c290d71a3781960f07634614c298d1a9bbba3461672a8d18507b2346171e88d19d4ebc346ee6e1f76d868c2935a1a309434868c7aedc1a309fb5068c290d81a316434068c2b8dfea308035fa8df6341259df518622a7d461a0aef51d5a8abd46120acf5184b8a3d461286f7518f84add4618d6d7518b35a5d4612d6e7518ee5a9d461056c7518b15a1d461676fb518b7daed473122db518403a6d46171aeb51bd348590b56a3097165a8c7fc516a3b35179a8f58457fc1b35184a1b4d46111a93518ef1b8d47d622a351a95787ddb86a3097141a8c250dfaa31e3d5ea8c34f5baa34f3b4ea8c5a75daa30a9d56a8c2aed9aa316bb46a8c7aedeaa309bb5aa8c56edaaa31dcb4aa8c5f2dcaa3082b52a8c30ad8aa3162b42a8c2aadf2a30bab5ca8c766db2a30c5b4ca8c576dd2a30c3b54a8c2ced92a30c0744a8c22ade2a315ab58a8c7dada2a31e5b48a8c7f6dc2a3090750a8c59ad82a317fb40a8c276dfca30a2b5f28d5535bca3ca514f28c3115dca309055728c7c259ca3e6514728c2235eca31de35b28c2a8daca316634b28c55f4141de65184b8a99461286c65185c6a1947dc22fa518ec4ae94617eada518f71a69463c0aea5186aaaa94666de74f4e528c25c514a30ac57928f894564a31f096928f9d8524a3e0e105c67894615f20a0ed128c25c584a3cae14128ff785f8a3cd915e28c78f5b8a30d3d4e28fab85d8a30abb5628c5aed98a31ebb4628c26ede8a315bb5a28c772da8a317cb4a28c20adc8a30c2b5228c58ad88a31e2b4228c2eadf0a3156b5c28c766db0a30c074c28c22add0a309eb5428c586d90a31e9b4428c7f6de0a3093b5828c2fada0a317fb4828c7c6dc0a309db5028c28ad80a3d9614028e7e45ff230ac55fc8c5625bf231ef954c867e46188aef91aaa6abe471f22cf918682bb8431f230c017bc8c250d6f23088d6bc8c778d2f230aa373c8c7c354f23166363c8e56850f23) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb189864fadfc3a313e18948c4c223db581e1898f1fa322343131e7160c4c790d031308497f44eb2257d13b2896f44c55d53d131e3f7744c7dc55d135b8b6744d2a7d1d131ee97b44c31a56d13175f6b44c30052d1308b17344c24354d13a5616344c20ad0d131fcb7d44c7ead7513438d6d44c29c535130d417544c34855513ac416544c566515130ceb7944c30ac1235b289ba87b4a27b5829289ac5bb8a263dbea28984afb0a26116282898486bf2274ac2bc898415b72263f569c898638bb2263ba2088ed644c327d99131d9f2c07632263c1edac0fa44c200569131e716a44c2e4529131f917244c239d49130a616244c25c5091309437c44ebc257113ef096c44c2a8d31131dfb7444c2fed511317fb6444c201d11131dcb7844c5f2d6113082b6844c58ad21130bab7044c22ad41131f6b6044c7f2d0113096b7f84d55357e131f096f84f8dc53e1393710f647bc262df20866d784c25c59e1309434784c2b15ee131d9b5b84c216dae131dcb4b84c58adce130c6b5384c77ed8e130cbb4384c7c25f6130aa35d84e7825b613e37105c666c261002eb098f38aac2612e2cb0984a1a2c2617f2f3098622acc26120ad3098f84a4c2618d6e3098535a8c262cd6c3098f35a0c2612d6fd098ee5af4262f96dd098415a74261856ed098b15ab4261a56cd0985d5a34263fd6f509844dad4262bb6d509859da54262ef6e5098603a94261156c5098b0da14263fb6f909849dae4263f96d9098b8da64263db6e9098bf5aa426100ec909aaa6a24261546f1098b51ac427b812d10985c8a44263f22e1098473a842614c2c109cf04a0426171afe098f86af826140ade0984aca58233c130af57704c77d55c131ee76704d62dd1c1308257b04c32d56c131f736b04cd9142da996098526b9826111aa6098b31b18263b5a8609b3bcbe8262bdaba0985f6b68263bda9a098f4cba8263bd2aa09d904b282618e28a098b9abc8263baa0d54d904c3005a41316354904c32c5c4130d415104ff025841316fd4104c5745d811fc098bd4af02613a21f58ee04f97c53813abf166047b0262ce2ac0984e087f5398131e714604c790de8130ce55a04c2c45a81317994a04c32e5c813eff15204c55d588130b754204c78fdf0131f715c04c2bc5b0130c9f4c04c307dd0135b8b5404d2a7d90131ee94404c27a5e0130c695804c5aa5a0130a054804c7a65c0131f8f5004c77a580130a694004de735ffe31f195ff8c224dbfe31de14ff8c2d045801eff1d4e0abfc6ea1ecff1c3f8a3fc6b16ef7f1ebf8adfc63b3e7eceebf8efc852fe3095f73f8cd0154fe3166363f8c23f4111d87f19c32befc6163ebbf1b9fab6fc63dd29bf184f4bafc73b823458d5f8c790d97e31ea145f8c29c5e7e31fd159f8c2985a7e30cb949f8cae95c7e30c1f51f8c2c7d87e30c9341f8c5a4dfbe309935ef8c2a4dbbe31e934ef8c564ddbe30c7356f8c7d2d9be31fb346f8c208debe395f15af8c763dabe30ab1040f657c63bfa24c4f2f8c20054be30c4d62f8c7b150be309c57cf8c29bd73e30d016cf8c220533e3663f04d77a7c61002a9f184b8b27c746e289f18f40bc7c616ceb1f18b8bb47c611ce91f1854bb87c711e2a1f18f1eb07c61a7a81f1a79dbfbc6153abef1855db7bc62d769ef18f5dbbbc61376aef18addb3bc63b968ef18be5bdbc61056b6f18615b5bc62c5696f18530b9bc63c56a6f185d5b1bc63b3686f18aedbebc61876baf1859db6bc6180e9af18455babc62b56aaf18fb5b2bc63cb68af18fedbcbc61276b2f18483b4bc62cd692f18bfdb8bc613b6a2f18515b0bc7aee282f1aaa6bf3c739e2bcf18f84b73c72562d0e0ce78c3005d9e309715678c250d99e31ff14678c7be5e9e30ac55a78f9945a9e3088d4a78c778dc9e30aa35278c7c3589e316634278c210df1e3097d5c78c3555b1e3c3914c78c32c5d1e30d415478c2b4591e315e11cec623c612e2f0f184a1ac3c7cee2d0f18ff8a43c7dee2e0f1d168a83c785a2c0f18611a03c62dc6ff718521afdc6ec42df718f7ca7dc614c2d770f7b8c31155ee30a6167b8f5dc51ee30d057bb8fcd456ee3088d758875dc62f4e977185ccaf903cee3a47153b8c24158ee3e37143b8ec0c5f6e30ac55db8c5e65b6e30a614db8ef905d6e309f955b8e1b4596e3094345b8c2a8de6e31dfb59b8c772da6e3718d49b8c22c42bcde37184868579b46e3080161b8c25c506e30c4d7eb8f1ec57ae316c56eb8c7b153ae309c576b8c29bd5ae316ef66b8c34051ae308817ab8c26bd6ae31daf6ab8c77bd2ae3b87172b8f11c54ae3a47162b8e69c50ae30ac97cb8c232572e3170d6cb8c5b2532e3090d74b8e1a8552e30c7164b8d0e3512e3094378b8e05c562e3082b68b8c5e6d22e317fb70b8c2b1542e30aa360b8c5be43fed817184a1bf9c63f96be718f55b79c62bd69e718f5dbb9c615f6ae7184fdb39c6896a8e718b21bd9c62c36b671c750b59c62f963aa4cb38c2255cce317f35338c7fcd8ce308934338c2a4df4e316535d38c774db4e3383304c8669c76062ea718482aa9c612e2ca7184a1a29c6158af271c368ac9c74ac2d271c350a49c61056e2718fe5a89c63d56c2718af5a09c63d76fc71857daf1c613f6dc718b21a71c63f46ec718551ab1c63bf6cc7185fda31c63b96f4718be5ad1c6e31ad4718b0da51c62e92e4718458912d348e3e93173e8711c612e284718ff8be1c61112d870dc38c7874c8a9d87184a1a61c7ec22e8718446aa1c7c0e2c871e168a21c61846f0718b71ac1c61486d071bb10a41c615f21ff6f038c79c540e309436038c311500e31de37fd8e62457f63eb116fd8c20ad3f631d7777d8c27855f635cf967d8c30451f6317f17bd8cb0056f631dd36bd8c224d2f630a9373d8c77cd4f631ff3397c71ec612e287b1fd98beec63cdebbb18f1fb6ec6183e9bb18b9fbaec79562abb1d2d8b2ec63fe28bb1fb08bcec69e76b3b1854eb4ec6157693b18b5db8ec63d76a3b184ddb0ec63b9683b18be5bf6c61056bdb18615b76c62f329db18530bb6c61756) (ReplayFast.packedGroup 6 0xf6a98568adaa62bc21f88eb54c79c52d530c4d7354c790d4d531fff6354f97c50d53c3297d54ce195755315af6d54c307d35530b1f7554c5e6555530cb96554ea705155387f17954c7a85655317a16954cae9525531f137154c324d455316936154c264d055308937e54c2a4d79531e936e54c564d39530b537654c25cd5953160b6654c242d19531e4b7a54c58cd69530bd36a54c7d2d29530a0b7254ce0cd495317f16254cd755095308457c54c3045715372856c54c2b85315309e17454c5ddd5153081f6454c25551153cf297854c7f4561530ab16854c2d2521531d8f7054c303541534f8f6054c208d015309b57f94c568d7e531ea36f94c5d453e531d837794c27555e530bfd153c73ca6149a8f298538bdca61756b7298bd5b5ca63f5697298ee5b9ca62f96a7298415b1ca62db687298bedbeca63ad6bb29840db6ca6140e9b298f8cbaca6175aab29b3bcb2ca61a0a8b299da0bcca62bdab3298ef6b4ca6ef9e93298b31b8ca62e6aa329f90487e238653d9294194fe4a5fa530a615e94e74a5ba531d9f6e14674a7b582ed298626ab4a63c86cd298f5ea34a6137af5298edead4a6ea8ad529865ca54a62f32e529af10a94a63dbec5298b29a14a667f2ee48fc94c79c57253c9290f21764a63ce299298f21ba4a7cbe2a929f714b24a62aea892985babc4a63c7eb1298578b44a6193e91298bccb84a61972a1298530b04a6b7168129a54fbf8a63dd2be2984f4b78a6140a9e29c3a487e3bdc5309435714ff0a59c531d9f4714c5e65ec530cb95b14c2985ac53750f4b14dcfd5cc5358b75314c27a58c53095f4314c5aa5f4530bf55d14c7b45b4530c714d14c2eadd45317ab5514c7ead94531dcb4514c5f2de453082b5914c223da4531dfb4914c326dc4531f3b5114c5b6584530b8d4114c23f4f905fc298530af0a7b582dc298bcc9fb3b3853f4297614c5b1558530b676614c79bd185309ef63687d0a61802b42984b8b50a6149a942984a1b90a619caa429c324b10a618468429c4e4be0a61a0ab8298af3b60a63c1a9829c6e4ba0a7fb92a829f5e4b20a63e128829ede4bc0a61756b0298bd5b40a63f5690298ee5b80a62f96a0298415b00a62b9680298f95bff262ed6bfc9850db7f2616369fc98bedbbf261936afc9851db3f263e768fc9d620bdf2612b2b7c985c6b5f27988297c986a0b9f263feaa7c9b3bcb1f262ba287c98ed6bef26175abbc9856c8219bb7930c014de4e392414e1ebc98635aaf2614d6cbc98b35a2f263b96f3c98be5acf261056d3c98f15a4f261756e3c98455a8f262c36c3c98fe5a0f268e9ad0c8fee4e9d257b9317036ee4c2f8d3b931e0776e4c772d5b931e2b66e4c2eac8e998dc98558bd72612e2b5c98588b57262bce95c98458b97261962a5c98f84b172614d685c98be5be7261156b9c984f5b67262c3699c98fedba7279882a9c98688b27262ed21598c4e4f97c5e393179958e4c32e5a393ecc948e4c7a85c3930a6150e4c568583932ba540e4c307dfd931f135f64c5a4dbd9308934f64c7a4ddd9316535764c2f4d9d9338334764c3415ed9309715b64fcb25ad93081f4b64c7835cd9308b15364c7c258d930c6b4364c772df5930bab5d64c30edb5930b3b4d64c59c5d5930ce55564c2e3595931ff54564c7744181df2c984b8acb2614e2d2c985d5a4b263b96e2c98635a8b262ed6c2c98f84a0b261092fcc98b86af3263d92dcc99cf9a73262fc21e90f664e4325599338656664c307d19930b1f7a64ea70569936cf56a64dcfd5299387f17264c303d499317776264c7ba509930cf97c64c31a571930ac56c64c766d3193179b7464c772d5193082b6464c572d11931f2b7864c286d61931fab6864d55342b3190c98f38b83263c86a0c9c5a4b03262aea80c985babfd263c7ebf498fb8b7d2615e29f49864fbbd26b716af49a54fb3d263dd28f4984f4bdd2618d2b7498682b5d270e9297498fc7b9d262ebea7498f06b1d2615629b48c3a4de735f69308935da4c7c4db6930a8b2ef166d262e06eb4985f1aad261272cb4992fa8341b1693a9c179a4dd43d669358b769a4edfc526930c4d71a4c293546931e4361a4dcfd50693659f7ea4c27a57a931ebd6ea4c26f53a931dbd76a4c257d5a931edf66a4c5aa51a9375457aa4c78356a937ee36aa4e38052a93095372a4c224d4a931e9362a4c21cd0a93094b7ca4c760d72930c856ca4c223d32931dd174a4fb92552930c7164a4c2ead129317ab78a4c772d629317cb68a4c2c6d22931e0770a4d798542930c9b60a4c2f8d029317037f24c57b57c9309596f24d9de53c931dad056c7b9263fa2ae498558b392617b2094ec724d0e35ec9396495b24c3485ac9317215544659261802e6498588a99261a82c6499779859830c939b097d24fd2257493e5f16d24ebe2534931ea17524c2985549309716524c307d149317997924c568564932ba56924c7c4d249316937124c224d44931e936124c594d04930bd37e24ce0cd7893d8496e24c7c2538930c6b7624c29ad5893166b6624c79ad1893dd897a24c772d689317cb6a24c20ad28930c2b7224c2ead489308ab6224c586d08931fcb7c24c5fad7093554d26a976126128698498424ba12673e6a8498f48b21262fc28849dfc4bc1261056b04985f5b41263c3690498bcdb81262ff6a04984ccb0126158a80498551bfe2613f21de8dfc4c7eadbf130a714fc4c5cc5df1348cf06076be2612e2cf898526a3e276b12f7899c32ade26183ed789858fa5e262f32e789865ca9e275382c789b9faa1e26d9eafb898f74aee2613d2db898bbba6e26181eeb898634aae273b82cb89eec4a2e2619f2f3898ec7ace263e12d3898562a4e263e62e389eb44a8e263b36c3899d6ca0e263b96fd898af6af62611f61f02eec4c250d3b130c6b76c4c25ad5b131dcb66c4c58ad1b131d9b7ac4c201cb351b58984b8b5626128695898bccb96261972a589d0c4b16263e1285898635be62612d6b9898ee5b66262c5699898ecdba626100ea9898562b2626154689898b7cbc627a312))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbf89694cc59c525337285714cc7c25453317e1614cc7c4505330c6b7e4cc29ad79331e6b6e4cd1a9539331dcb764cc5f2d59330c2b664cc766d19330b3b7a4cc25ed6933161b6a4cc24ed293317eb724cdc4d54933dd89624cc7c34bde9849984b8be2670fe2b8998607b626619f298998562ba2663b36a8998ee5b22663e5688998635bc2662ed6b099aaa6b42663e129099ba6c97433c13309e1504ce7c6581330cb9404ccae95fe3376055f8cc7c45be3346a5040f67c6619726cf4f78cc25c55e331ff1678cc22251e33a7197b8cc32756e3338656b8cc26bd2e330c1f738cc239cf3f1a7198400b1c663ce28719e80cbec663d02bb1985c8b6c663f229b1984f8bac6616ceab198b8bb2c663c028b198b80bcc6611ceb3198573b4c6770d29319c60cb8c66158aa3198600b0c661a0a83198530bf46700d2bd198af3b7467bc329d198bd3bb46613c2ad198433b3466dbaa8d198502bd4662fc2b519cc8cb5466105695198fd5b94662e36a519854db14662ce285198638be4661962b9199c10b64663d829648cc8cc3005d2330ce5548cc2c459233172b448cdaf0de2330be1588cc2b05a23315c1488cc59c5c2330bab508cc5ead82331dcb408cc5f2dfc330b1b5f0cc326c96a9de1984a1a7867c432ee198415ab86616d6ce198ebda38662ff6f6198b03ad867dc22d6198551a5866111ae619846ea9867ed52c6198f9ea18662cc6fa198fdeae8678f52da198f73a68663efaea19f90caa8662ce2ca198638a286619629648f90cc293564330bab690cc772d24330abb3731788661802a2198fe5b08663f5682198b8dbf0661536bc198b38b706618e29c198590bb0666042ac1986a0b3067f8120866c60cc3005e8331d9b5a0cc2e6da833179b4a0cc772dc83317cb520cc20ad883315cb420cc2c6df0330c9b5c0cc7eadb03380694c0cc59c5d0330c71540cc579d90330b21440cc2ac5e0330d41580cc2565ab51d019d674a4067ffd2e0199c32a8066135ec019860fa0066ff2a081efff4c2985bfd1bfe98408940d3bfd3e5f14ff4e19a5dfd3fe6957f4c79c59fd30a4d47f4c790defd317ff5bf4f47a5afd309754bf4c55d5cfd30b7553f4c78fd8fd30af143f4c7d0df7d317995df4c32e5b7d3c1294df4d6e2dd7d30ac555f4d2a7d97d31d9b45f4c2e6de7d3179b59f4c27a5a7d31ee949f4c772dc7d317cb51f4c20ad87d316a941f4c31a5fbd315cb5ef4c7cadbbd30c6b4ef4c77addbd30a1b56f4c2c6d9bd30abb46f4c206debd30c9b5af4c7eadabd3554d4af4dc27dcbd3159952f4c2a658bd30a8b42f4c58f5f3d31ddd5cf4c77a5b3d308934cf4c7c65d3d3092d54f4c2fa593d31df344f4c2e2de3d30ae158f4c34b49f6dd1e98626a47a63c86e1e984a1a87a62f32c1e9ddc0a07a6e7eafee9ba87afba63d7adee984dea7ba63b7aeee98f6fabba6b16ecee9baa2a3ba61972f6e984f4adba71c02d6e984afa5ba6bc42e6e98b54a9ba61126c6e985faa1ba63da2fae984a9aeba610e6dae98f49a6ba61296eae98ec1aaba6190acae9f724a2ba618e2f2e98447acba61756d2e98bd5a4ba63f56e2e98ee5a8ba62f96c2e98415a0ba63bf6fce9864daf3a63e76dce98b6ca73a6171aece9847e9136359d316c56614733a618028ce984b8bd3a6149ab4e98f0eb53a63c7a94e9869eb93a73852a4e98ff8b13a6111284e9ec34be3a75ed2b8e98b62b63a63b8a98e98fe2ba3a616cea8e98f37b23a613de88e985d7bc3a62b5eb0e98530b43a7770290e985ccb83a6170aa0e984c2b03a616ee80e9acb7bfda63df2bf698fd7b7da6158a9f69b8b7bbda679ca0b9ad7b4fc9a59ed31e7147b4c2935eed3e5f15bb4e55a5aed31ea14bb4c2985ced3386553b4c307d8ed3179943b4cae95f6d31f135db4c5a4db6d308934db4c7a4dd6d3165355b4c2f4d96d317f145b4ce0cde6d30c1159b4f29a5a6d31e9149b4c5dddc6d30ae151b4c7be586d30ac541b4c2e6dfad3179b5eb4c5f2dbad3082b4eb4c5baddad3081b56b4c7ead9ad31f1946b4c59c5ead30bad5ab4c2b45aad316d10434655a742d2e5699c32a95a6183ec569858fa15a62f32f969865cae5a6e7ead9698607a65a615f2e969bffaaa5a6158ac9698ecda25a62f36f1698ee5ac5a61056d1698ae5a45a63e56e1698fd59553342d3e5f160b4e19a502d3be697f34c2be5a311be698562b79a63b369e6985cdbb9a62f36ae698ee5b39a62f968e698415bd9a62b96b6698f95b59a63bd69669850db99a61036a6698fd5b19a6aa9afa68c334c327dba51fa69ed34ae9a62da2d188ed34c300534d316717534c31c554d30b215234729a617328a6984f087a43e4d380695934c3005a4d315e74934ee1a5c4d30ac55134c766d84d30b9b4134c5e6df8d31dcb5e34c5f2db8d3082b4e34c572dd8d31f2b5634c77ad98d30a1b4634c206de8d31fab5a34c31c5a8d316714a34d5535c8d30cb15234c350588d30ac14234c7b05f0d32d1b04cc6e1a615f20866ec34c200530d31e717434c2fe550d30c456434f5aa510d30b917834c7e4560d30b676834c239d20d30d057034c298540d315e76034f0ea5ff5180698b688219bff5309435fd4c2815bf539ba94fd4c20addf5317fb57d4c581d9f53733947d4c2a8def53088d5bd4c598daf531fbd4bd4f1ea5cf531ee753d4c23f410cdc7a9865aa1ea6b16efba98412aeea63ee6dba99b2287b5337530a4d75d4c24ad57531fab65d4c7b6d1753083b79d4c2bed67530c7169d4c7b4527530d5571d4f0e45475315ed044170ea6180283a98658bf6a7cb52bda98415b76a63f969da98fd5bb6a62e36ada9854db36a61a828da99810bd6a615a2b5a98b38b56a63d8295a98fac8219bcb530c0152d4c29358b53094342d4c2c45f3530cab5cd4c2dadb3530beb4cd4c786dd35317fb54d4c581d9353733944d4c3445e3530aa358d4c2235a353166348d4c76b5c353677950d4c2fb583531e9940d4c77a5fd53f6a95f54c3505bd5396494f54c572ddd531dcb5754c2ead9d53177b4754c9c842ce1) (ReplayFast.packedGroup 6 0xae1525cc5b8589731ee5425cc25ddf17315655c5cca9a5e471d8b98408a62e62e22e8b9f01caa2e7a172c8b984bba22e6fb12f0b98f54ac2e62dca7454e85cc2fa52173ff39705cc559541730a25605cc309501732fbd16007fce62ee6bf398fb9b7ce611269f398549bbce61516af399600b3ce617e68f39ae0fbdce6144ab73990acb5ce6196a64c8cb9cc5abdce7354af539ce64e58e730811439cc2455f67395395d9cc2895b673fd394d9cc5dcdd6730af3559cc224d96730b93459cc7c4de6730a8b599cc2acda673260d499cc27a5c6731ee9519cc2fdd86735de3419cd18442d1dfd398ab2af4e64c1add39858ea74e62d16ed398549ab4e611a6cd398639a34e62c96f5398f18ad4e62ffad53985ec958432a730801729cc56054a730c93629cc764d0a730a937c9cc2e4d7273098b6c9cc9834a6b599398400ba4e6a06aa9398570b24e62dc289398f72bc4e7e472b1398449b44e62e6691398bb9b84e78c72a1398552b04e6194a81398ac0bf8e61926be398ec9b78e615269e3985c9bb8e611a6ae398599b38e618e68e398b25bd8e61316b6398f18b58e62ffa96399306b98e617b2a63984b487ba38c731565431cc9835f4730b1d5d1cc5a2db4730a934d1cc7fcdd4730c8b551cc212d947317ff451cc7ffc9591f2398f89ac8e62fe6d2398545a48e65802e2399306a88e62f82c2398552a08e62acafc398579af0e61726dc398559a70e613d2ec398f74ab0e617eecc39aef1a30e6dda2f439867cad0e62d1ed43984068bb7328730c4d721cc278548735035621cc594d08731e537c1cc254d707308936c1cc2a4d30731e93741cc2a2d50731db3641cc23cd10733135781cdf625607316e5681cc257520737a910ab2780e62b66a0398ed9b00e6112680398549bff661516bfd99600b7f663ee69fd9989a941dbdfb30c4d57ecc790d9fb3e1d947ecc7d35efb31d9d5becc2e75afb3179d4becc2f0dcfb30a1753ecc2b0d8fb31e9f43ecc787df7b30a615decc5e65b7b308014decea765d7b3cdd955ecc224d97b31f1345ecc574de7b3383359ecdfb8da7b31e5349ecc2a4dc7b30bf351ecf776587b30c9541ecc2a95fbb315815eecc5b85b3b1ddd98400a77661022edd9af32ab767b3b21580e6ecc594d1bb31df37aecd96a56bb315c96aecc77252bb3383372ecc774d4bb30a9362ecc322d0bb399d97cecd799573b32eb36cecc28942fc999d98fffba766141a0a94d4ecc5fcd93b31ff344ecc224de3b30a9358ecc594da3b31dd348ecce0cccb51e1d9f4f8a87661506c1d9e674a0767de32fed9f614b7b637db358cf5f9077b6610029ed98f38bbb6712b2aed98f40b3b6613e28ed98b8bbdb663c02b6d98b80b5b663ae296d98473b9b6615cea6d98530b1b669a5e86d98bccbeb661972bad98af3b6b6612e29ad98626bab663c86aad984a1b2b6766b28ad98415bcb663f96b2d98fd5b4b662e3692d9854db8b663db6a2d9841db0b67ceb282d98f84bf36618d6bcd98535b73663cd69cd984b5bb3663b96acd98be5b336618568cd98b15bd3661a56b4d98ff5b53663b3694d984bdb93661156a4d98b0db13662fd684d98403be366aa9ab8d9b89ab6366154698d98b51ba367de12a8d98562b2366140a88d98533bc36612b2b0d9cbacb43662f4e90d9b589b836610cea0d9f7acb0366112680d98545bfd662e96bf599c34b7d663d9a9f598b6e8208bdeb3173357acc5dcd9eb309e947acd62ddeeb316a95bacc7b9daeb31dd10fac65d676d327df8f3acc30054eb308b163acc24350eb3438d7dacc29c576b30c716dacc350536b31f2175aceb10556b30d3565acc5dad16b30d5579acc575484c5b35984b8b4d66128693598b35b8d6611d6a3598f0db0d662f3683598f9dbf5663cf6bd598ebdb75661a0e9d598f84bb566e9b2ad598458b3566121a8d598482bd5662fc2b55985c6b55674ac295598562b9566dbaaa5598531b15662fba855984f0be5663e7ab95985f1b6567b79299598bd3ba5663ebaa95985d5b256678b25b8cc4acf0e65e2b391597f2c6c5662ca6d159f0ac8794b22b30c9d72f8785661126a1598549b05662fe6815985f99cbe3fcb31e715f2cc790dbcb3ab994f2cc25d5dcb31575572cc2dd59cb31e3f472cc7dc5ecb30af15b2cc327dacb30a614b2cc5e65ccb30971532cd1be58cb30cb9432cf04a5f4b35b8b5d2cd2a7db4b31ee94d2cc27a5d4b30c69552ce1d2594b31f8f452ce6e65e4b308f7592cf9e65a4b30ae1492cf1165c4b31f09512cd94a584b30c6b412cc29adf8b31e6b5e2cf7625b8b3082b4e2cc772dd8b317cb562cc30ad98b31fcb462cc7eade8b31d9b5a2cc25eda8b308ab4a2cc586dc8b317eb522cd5534e269c4598600a11663e62f859c02cae1661056d8598fe5a61663f56e8598b8daa1661336c859a1c6a216618e2f059861cac1661a82d0598f2ca41662f82e0598ee8a8166b2bac059ac5b8217b00b309437fccc2fad7f331e1b6fccc5e6d3f331d7b77ccc5fed5f330ac567ccc27e51f330aa37bccc5c356f3371356bccc5f752f33fdc920a679e66a06aa7998408b1e66b2ba8799ab45bee66a516bb99a38fb6e662b52508acdccc2785d733bfe92f456ae662f32cb99ac67a2e672732f3998ecface66626ad3998530a19a32733dac171ccc3275473353d50f6f70e6670ca839984d7bf666183ebd99858fb7666f3f29d998bccbb667c132ad998bbbb3667ad328d998570bd6662dc2b5998f70b5667cb329599a0028c7f3cb33097152ccc56858b3339f342ccdcea5f33308495cccc20adb3331f094cccc7f2dd3331fab54ccc31ad93330a6b44ccc79ade333096b58ccc772da33317cb48ccc30adc333162b50ccc34ad83331feb40ccc766dfd33097b5f4cc22adbd33161b4f4cc5faddd330807574cd55359d337135474cdf7e5ed33dd895b4cc226481f1d69984b8a5a661972e699d4e0a9a673532c6998415a1a662cd6fa998bcdaea663e12da9984829603335330971754cc7f2d55331fab654ce126515331ea1794ccae956533)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xff05868fafc1618aa9f04ef82c31541a3d9f058bcc9fd3bde0b0cd35782c7b4d9e0b08934782c564dee0b0a8b5b82c33cdae0b3135302765c162ffee705842aa9c161a3ec705ed82a1c16e9bafb05c660aec1618c26262ed82fb815360b0c617582c22e5560b17996582d6e2cfdc58b058400bcc163ce2b3058bf1b4c16e9ba9305855cb8c166acaa30584f4b0c163dd28305cee0bf417f20abd058422b74171a0a9d058bf8bb4161912ad059d32b341614420b30c682c79c5ea0b0c4d5a82c790daa0b15714a82ca095ca0b0d435282c7a8d8a0b1d834282c2bb43ff9f9058400ae4163ce2d9058b82a6417a20ae9058ab8aa4161492c9059f45a24163b62f1058b5aac4162e820cd0e882c79c5220b0c4d7082c790d420b17f16082c3015020b3e537f02c350d7c0b17636f02c760d3c0b16ad0b3e7b8171982ae058bccb381614c28e05b021bd8178c0ab605ac67b5816ea1e96059306b9816a1baa605fc2098bf38c0b09854302c5615f40b58cf5d02dd43db40b73f54d02f1fe5d40b65a95502c794d940b0a934502c24cde40b260d259f6c817080ad205869ca48161772e2058adca8817f80ac2058433a08162f329c04fe02c58dd780b0a776e02c3274887d9c0585fbbb017980aac0585308303b980b0c0f4602ed015e80b1e0f6a026d01722b21deeea02d6cbd280ba4057202c223ce87da4058f4fb10170cd2179ec202c2165f00b87f95c02c5675b00b16174c02c26ddd00b1e2f5402c5dbd900b1fdf4402c5efde00b099f5802c247da00b17994802ea705c00b260d5002c2985800bbb814002dcfd5fff3750f5ffcd967dbff315854ffcc2ce5dff37ee357fcc594d9ff31e5347fcc224deff30a935bfcc7c4daff30d334bfcc24cdcff30bf353fcde6fd8ff30be93b9b61fe61002fbf98626aefe7a3f2dbf98494a6fe61a52ebf984d3aafe617aecbf9861ba2fe63e6ef3f9849bacfe62c6ed3f98530a4fe787f2e3f98f0ea8fe62f3253dee1fcc5e6507f373f57efcc5ba57bf30ae96efcd6be53bf30b3976fcc29dd5bf31ed766fcc575d1bf323ed7afcc5bed6bf309fb6afcc57ed2bf31dcb72fcc20ad4bf3162b62fcc572d0bf31f2b7cfcc77ed73f3179b6cfcc21ad33f3554d74fcc250d53f3628d64fcc281513f3456978fcc2a8d63f30c630562747e63ce291f98f21b87e7dfb2a1f985f8b07e63f7281f9843cbfbe618f2bef9853cb7be62cce9ef98ba7bbbe63e9eaef98b17b3be63e5e8ef98bb8bdbe619e2b6f98461b5be63d8696f98567b9be63d9ea6f98530b1be6100286f9be59bebe63f0abaf98ac2b6be6170a9af9e9bcbabe63c3aaaf98f1eb2be61a7a8af9d87cbcbe7e1f2b2f9adc5b4be68afe92f984f4b8be63dd2a2f98b54b0be7697282f98552bf3e6194abcf9848ab73e793729cf9a81abb3e72872acf98449b33e615c28cf98b70bd3e612eeb4f98bb9b53e62b0294f9ac5bb93e61926a4f98ae7b13e6152684f98599be3e612d2b8f98f6cb63e617ee98f9867cba3e63ba2a8f98f8cb23e6b6aa88f984158306be1f35b8b67dc6c3e612e2d0f98b57a43e6a95ee0f9a79da83e6153ac0f9855da03e62d76ff798f5dafde61376df798adda7de63b96ef798be5abde61056cf798615a3de62c56f7798f15adde61756d7798ecda5de62bb6e779861da9de61676c7798603a1de61156fb798ad5aede63ed6db798f2da6de63fb6eb79849daade6120ecb798b35a2de62ff6f37984edacde6145682f0e9bcd6e2d26f3deb971bcf3ee546f316af61bcd52bd06f30be97ebce19e57af308936ebcc78cd3af3173376bcc5dcd5af31df366bcc242d1af30b8b7abcf45e56af3a5796abcc27a52af3156572bcce1144999a5798bffb15e64c1a8579844ebe5e6163ab9798b45b65e616ba99798549ba5e63fe6a9798425b25e77bb28979ca9cbc5e61022b1798f6e83253a2f317ff48bcc2a95c2f30ca550bcc2f3d82f39e7940bcc2275fcf308655f3ce0ee5bcf30b5d23b4679e63ffeee7984f4ab9e6a1bace79afd4a39e6708af6798adaad9e70772d6799285a59e61a5ae6798570a99e6b4d2c67984159088b0cf308017d3cc313574f31f136d3cc7d4d34f30873753cc5fcd54f3088b653cc2a2d14f31f8b793cc292d64f3260d693ce61e524f30aa5713cc329544f30bcf613cc5ff504f315817e3cc78c578f31ecd6e3cc2f6538f316e1763cc34b558f3168f663cd40d518f35a697a3cc240d68f317e16a3cc20ad28f30a43723cc786d48f3179b623cc5fed08f366297c3cd088d70f30a056c3cc7864dad198798bffba1e73f72a8798fb9b21e615e688798549bc1e61726b07985f9b41e62f1690798559b81e613d2a0798f74b01e6708a8079ca9cbfee61022bfb98f34b7ee63dba99d8cfdcc5595df730a2557dcdec752a71cfb98626a3ee63ffef7b9864eadee68afed7b984f4a5ee63dd2e7b9dadca9ee79772c7b98449a1ee63e26fbb98bf9aeee61116dbb98545a6ee6bbc6ebb98506aaee6e1163f18e5dcc5dcd17731df379dcc2e2d6773156569dcce11527730c2571dce0ee54773081161dcc79a4c9c983b98400bf6e63ffebdb98ac0b76e619269db98ec9bb6e61526adb985c9b36e619168db984c5bd6e6141a528adadcc7ffdab730aa54adcc3295cb735fa952dcf26e58b73089342dcc5dcdf3731df35cdcc5c2db37358b74cdcc57d5d373d1b954dcc278417c9c9b98f89a26e61a66f1b98545ac6e6bbc60968e8dcc3135237317ff70dcc7ffd43731df360dcc5c2d03730b8b7f5cc57d57d73360b0ef277ae610029eb984b8bbae72e72aeb9864eb3ae68afe8eb984f4bdae63dd2b6b98b54b5ae7697296b98552b9ae6194aa6b9848ab1ae6179e86b9a81abeae72872bab98570b6ae62dc29ab984bbbaae65802aab98ac0b2ae611268ab98649bcae62ee6b2b98549b4ae6b16e92b98599b8ae62b9ea2b984b4b0ae63db282b985fbbf2e619f2bcb98ee8b72e6b6aa9cb98415bb2e611d6acb98bcdb32e6ca528cb98562bd2e6199274d8da5cf62e5a97350354a5ce50e5c973) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xed25858fab496be3acd258f6fa34963d6af525855aad4963cfed52584afa5496153ae5258b4ea9496b382c5259ae095ac30a4b5b8b7c92c78dd724b6c136c92c27a5324b60137492f4495524b0c0f6492c763d124b1f1f7892c5ae5624b59c1219f74496189a91258f21b84966baaa125f542b0497f20a81258422bf8975c4abe258b26b789615da9e258ec1bb8968fc61782d712c20059c4b1e714712c25a5ec4b21595b12c2884afc5d6258b5ea5896177ee625845ca98970c4ac625a9bb85c7b0c4b7ee37d12d6e2c2e3dba258b5ab68967a262d92cd12c7ad5ae09ea258526aa8963c5aca2585a3a2896199ef2258477ac8962bdebc44e912c224d244b1df37112c5c2cd289a22595c5b0896404682259d00bf096109abc258beeb70963bba5990ce12c2005d84b0c4d5612c5b15984b1ec54612c2715e84b15c55a12c351da84b17674a12c28ddc84b08cf5212c59bd884b0b6f4212c5dbdf04b1eef5c12c3405b04b08814c12c2535d04b174d5412f4095904b0ab94412c5e65e04b09af5812c7ad5fd89d0258ef7a40962f32e025845ca8097158ac02584d7a0097fd8affc5855aaff162f5edfc58437a7f17a38aefc58ed7abf1770e2cfc5d3e2a3f1613c2f7c58ac8adf1762b2d7c58415a5f16d506e7c58edc87fdb4f8b1e4363e2c5ffd0f8b1fff7de2e3715778b4c116de2c2645378b159175e2d5045578b1dd365e2c3045178b1ee179e2c224d678b0a9369e2c77cd278b170b71e2c2e2d478b1ff361e2c322d078b084b7ee2fb7157b8b0d436ee2c28353b8b1edd0f8a7b7162ffeadc58fffb371616ba5528c6e2c79c5eb8b17ff5ae2c594dab8b1e534ae2c224dcb8b0a9352e2c574d8b8b17f342e2c7e2df38b0bf35ce2c5e2db38bc9c54ce2c3045d38b17f154e2c7b84fdd1c9c58bffa27172ce2f1c5b52aac716beca0c94e8e2c2955238b6c8770e2cbc95438b2ca560e2c2f75038b4f3b065e7fb163ce2bec584b2b7b162ee69ec58479bbb1619e6aec58449b3b163d268ec58ac9bdb1618a6b6c58ae9b5b1612a696c58f69b9b169822a6c584c8b1b163f6286c5862482843f58b0a775d62c59d43d2ddac584a1a6b163c1aeac58446aab161546cac584fc98c8b158b0a297962d6704172db2c58514910bba58b550b3cd764b163ffee2c58b5f9214b458b17ff6162c31fd058b0d277e62c2c5d798b15bf6e62c59fd398bf4c57662c5d5d598b8cc56662c22e5b8898cc58bff9b60be98b17ff5a62c56c53909d4c58bffa53161392e4c585e4a93162b0ac4c585c2a13167066f8c58ae9ae31617a6d8c58449a63163d26e8c58bb9aa3163d16c8c5e862a2317b88af0c58b3fac31617721756e862ec515218bcf457062c7e55418b0c556062ffd15018bd3456ca27fd1611aebf458ecbb7d1616ae9f458bcbbbd163caeaf4584cb905cb9e8beb4547a2c7d5dee8b0d575ba2c235dae8b1d974ba2c2d5dce8b179753a2c221d8e8b1e5743a2c265df68b1ea75da2c215db68b0a554da2d4ddc9685eb45d4a2aad17a68acb45d1a2a2d16114ef345864bacd16885e0b9ee9a2c7a1d268b0ba771a2d10bc1a6da345dca2b0d175a8a8345dea2bf5163e4e5376dea2d10bdba8bb1c14ea2c2a7dda8b09cf59026b5161802cd4584b8a351610a2f5458628ad5163c12d5458484a5516122ee545844ba95162d2ec545beaba1516a056f9458f0e915eb728b38656ca2c7d1d328b0ce774a2d10bd5e41a9458b13b25163c2e89458fb7bc516b79e1e9ed8a2c3135a28b1e4348a2c2855c28b085550a2ed915828b1d9d40a2c2e75fc8b179d5f22c589dbc8b1e174f22c56dddc8b083f5722c2efd9c8b0ac34722c355dec8bdbd975226d917948ad645d32287e5b2c8b1e0d7322c2434ef9da6458f1bb19162e3e86458673b6913f48b1f275d22f1fe42b0dda45850fa69163e8eea45f790aa9162d9eb204e522e5815148b16bd7922c7c9d648b08976922c21dd248b0caf7122c34fd448b1f576122ec815868182459a19bf1162cea455cde22dc86c17dddc458bffa71163ffeec45863fab11614fecc458693a3116162ef4458bdbad116165ed4458b97a511619dee4458577a9116147ec4458b1fa11162b7ef8458edfae116157ed845d6c2a6116116ae8458bffaa1170f0ac8459a85a21176f0af04585e4ac1163f0ad0459c19a41162eaee0458ae9a811617a6c0458fe9a011614eaff858449afe163d26df8585c9a7e161a3eef858f2fabe163c96cf858f45a3e161196f785989a9bd936f0b17ff6bc2f7c152f0b17ff73c2d00154f0b750f63c2f5c141a3d878585c2bee17610abb859a85b6e162ffe9b85868fbae17de0aab85f9c2b2e162eae8b858fda85b7be70b080159c2c79c5a70b17ff49c2dfa8dc70b1fb151c2c21c5870b083141c2c5885fb0b16df5ec2c2ed5bb0b1e5f4ec2c9dbddb0b0d5118d96b617450acd85fb42a36172b0af58585ccad616170ad585cb82b02132b0ba5856042796173e0a0d1ed2c2c21558b0b73f542c2d0015f30bce855cc2c2f25b30b7ee34cc2c594dd30b1e5354c2c254d930b0d5344c2c224de30b0a9358c2c7a4da30b159348c2c7d4dc30b15d350c2c79cd830b0a4b40c2c5d4dfd0b0c335f42c312dbd0b16d34f42c252ddd0b15735742e2a151609ce858bffa3a1719820d1efb42c5ffd6d0ba6856b42c27252d0b0bc97342fb2142eada6858bccb1a17e50a86858bffbea17be0aba85a002b6a1670b29a85989aaca13d50b08115542c3045950b0b31371162a166aca6cf4f942c5ffdb909b285a002b4a16ea1e92859c2cb8a163d6a604ed142c5ffd850b74dd4142c59fdf90bc4855e42fd215b90b17574e42c28a5d90b442f5642c567d990b08554642fb8141a3df48585e4a9213690b09436a42c590d290b0a437242c5e8c9351a4858fccae213890b17ff4242dc13df10b0b9904fb6e2161002d8858bffa62162f32e885d842aa216b906c885d4e0a22161402f085e8428347b610b17ff6f82742164c1a908598fa9423bc10b17ff5042d10bc2eadc0858bffa0216e9ba) (ReplayFast.packedGroup 6 0x8e158625bd8562da6b61584a5b58562ae690a4cb0acd2941979e615862aa98562bcec615dd0aa18562d4efa158fdab4853742b0c4d6d0ac2f25342b0ab9750ac2ec5542be215650ac334d142b1ed3790ac274d642b0c25382e7485614529215a217ac703c42b0bc9510ac2ae5842b0c61410ad6a442f61fc158fffaf05670ca161eee0ac5ffd382b1dbf760ac5c4c4065ac1585cbb30563f6a086ec60ac2005e82b1e715a0ad6b4da82ba0154a0ac3205c82b0961520ac5585882b0c27420ac2c9df02b1f075c0ad40d5b02b16754c0ac29d5d02b1653540ac254d902b0ca7440ac2b1de02b0893580ac7a4da02b0a8b480ac23cdc02b31352c5b68057ffcac0158f4ba00563f6a0b36fff2d769d7fcbf9e56ff2ebf95d3c99fe58b2bbbf9614ea085ed7f2c79c59fcb1e4347f2c2095efcbcde55bf2c25d5afcb1d754bf2c2dd5cfcb1e3f53f2c7d0d8fcb165743f2c59d5f7cb173f5df2faf95b7cb0be94df2c2e6533c9ebe58bffaaf9707cacbe5ac5ba2f963ee6f3e58549acf9617e6d3e58f05a4f962f16e3e58ef2a8f9615aac3e5853e82d7307cb17ff7ef2cc4d57bcb171d6ef2c2a2d3bcb089376f2c77cd5bcb0b8b393873796a0ce8de5f2f2bd7963eaeb5e58bccb5796ea1e95e5a00292eebcbcb167552f2c5e658bcb750f42f2dd4bc16c9f9e586abae7963f6a0cdeecf2c2fa533cb09e133cb7a796d746a9e5853ab27963f6a1f9ec4f2c2005e3cb1e7158f2c2a2da3cb1e8b48f2c262dc3cb089350f2c7a4d83cb0b9340f2d87a5fdcb0cd35f72c20cdbdcb0bd34f72c764dddcb3e531b496bb96552617f0e772c7ffd1dcbbce57b72c27256dcb0bc96b72c56152dcb0b857372d00154dcbfae56372c5afd0dcb53770b0f7eb97b5cabae5e9a28265bb5cb92e54d72f2b95d5cb1f675572e2d94175dcae5d8b2a2b973f4af2e5a217acb96ede6d2e58fab94ddb25cb0c017172c25c545cb1e416172c2c2505cb1f277e72d4ddcef65bce58600b739612e29ce5c332bb3963c3aace5dd32b3397deca8ce58b20bd3963c82b4e58bb0b539611c294e58584b93963e4ea4e58663b1397b1ca84e58bccbe3961172b8e5a002a3193b1cb08874c72c28a5d1cb17995472dd43d91cb40054472e4395e1cb77b35872d4ddda1cb0d39743264397f48ae0e58553a83969e76c0e5855da0396650aff658ee5afd9613f2df65846ea7d963fd61718f7b2c30055ecb876567b2c25051ecb0ba77bb2c2add6ecb08776bb2e9d952ecb099773b2c28a5a689a7658bccb1d961172b1a4c3b2fcd95f6cb1f675db2c27bdb6cb0baf4db2c56bdd6cb8b6555b2c22e596cb17992c0762d97658a1796f9b2ef59566cb0d3f69b2c8fd526cb0b3b71b2c772d46cb0abb61b2d3ced06cb1f3f7eb2f70a4143dbd65e2b2b75961a729d6584c2bb5961172ad65e332b3596c8ae8d659652bd5969e76b565865cb5596ae4e95658f3fb959619aea565851495cdb8acb179942b2dd43df2cb40055cb2f9995b2cbb1654cb2cbc95d2cb2ca554b2e069592cb217544b2c28a5e2cb91650fab6c596112ed165a9bb8339b22cb080170b2c313542cb1e4360b2cb29502cb4f3b7f32f36957ccb1ebd6f32c26f53ccb1e7f7732c2c7d5ccb1eb56732c75951ccb0b837b32c2d956ccb24996b32c792d2ccb0a25155c799963b3ea6658b73a01938ccb16e74fd261997fb4afa65ed32ae9962f3292c4ed32fc99534cb0a9f7532c8fd554cb08bb6532c30ad14cb0b7b27b47c9962f32b265ba87b4996800a9265c132b8996168ea2658fb3b0996b6520baec132c3005f8cb09715e32e2195b8cb16414e32c5d85d8cb08e15632c331d98cbf4654632d4ddc3e8df465869cad1961172d4658443a51961452e465bb79a91961452c465f432a1197f48af8658553ae1967556d865908ba619648c23f04f432cc4d550cb1f396432d62dcc4ad8865f032bc19619ceb065a9bbb41961a729065845c9915bc0cbf1a55032ede9580cbcfa54032e7e95ff4b15b166d26fe963d26dfa58b69ae8933f4b085777d2c28a55f4bb1c174a273e961a728fa5e962bde961972179edbd2c250daf4b2f254bd2cb295cf4b0cbd53d2cdb158f4b252543d2c2f75f74b6d635dd2c2a8db74b30f94dd2c201dd74b162b55d2c25ad974b202345d2d2d0de74b1f8d59d2c5835a74b537749d2c34e5c74b79af51d2dd67d874b0ab941d2da03c14adfda58fffaf6963e4edda5844ba76961a7eeda58b5fab696b6521d9ee6d2ec6951b4bb5a57ad2d4ddc2d9db5a5f8d2b5696a6ee95a5ad94b9697b34aa5a5e3fcb16963e3e85a58fbbbe696b382b9a5db928227bb34b35654cd2c9d15d34b1f7754d2c227d934b2b8b44d2c808d6e49f1a5ad94834db634b1e1d68d2e4a95234b81a570d2cfed5434b274560d2d23843c6d81a58526bfa961286bea59fdab7a964e8a9ea5a470bba96ae4eaea58541b3a962fde8ea59792bda96afeeb6a58bbbb5a96103e96a58f22b9a964046a6a58feeb1a962c1a86a58535bea9612d6baa5845eb6a962f969aa58b15baa963ebaaaa5846eb2a96120e8aa58403bca96cef2b2a58551b4a962bda0be2c952cb5ac2d9de2a5b9faa8a96fdc6c2a58b29a0a963ca6fca584a9af2961aa6dca58449a72961526eca58f49ab2962b26cca58f89a32963ea6f4a58ae9ad2961a66d4a58f39a52962e96e4a58ba9a92961866c4a585f9a12961896f8a58b69ae2961296d8a58ab9a6297914ae8a58657aa296b71616cee452ef495114bdb257852d6e2d614b1e376852e0295214b35657052c7ba5414b09e96052e7705a24980a5e3fcbfc966456bf25d792b7c962bbe9f25bcd7bbc963b72160ed792edc959e4b759f4792de6bdee4b1db90f3b6dc96e2c6d725d112a5c9612f6e72585bda9c963b96c7258615a1c961176fb25cb2287e33764b1db9060776c9610ee9b25f992bac963cfeab25ace0b2c96f35e8b258edc8223be64b1edf5992ee895a64b095f4992cc8adc64b5cd15192d5ac5864b1dcb4192c22edfa4b0abb2bcf6f4963c3add25c292a749610ee)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x74dcd21ac5ffd886bc835421ac31fdf06b0b175c1ac5d5db06b159f4c1ac28a5d06be085541af9614e9b9c83584b8a20d62e26f035c01aac0d63c12d035848ba40d6192ee035beaba80d619cec035842cb3453006b97d57feae7f557fab0a296feaf4d15efa99fd585abbbf563b2eafd5842bb3f5614aa8fd5842cbf453efab0a295beaf0c55afabbd457e0a65f5611aee7d585cfa9f5614aac314e3eac28550fab9bd57deac5af577aba9c16deaf80142e3d9bd58fffbaf5707aaabd58462b2f56e9ba8bd5c9eabcf562e26b3d58b5fb4f57aa2a161ec9eac5ffdc7ab0cb951eaf711587ab0a61068f60f562ffefdd5ef6aaf7574542ddd5f6eaa775618fe8c84f6eae37555bab92c566eac298470398dd584a1bd7578baab5d58451b5756194695d5848bb975616aea5d58514ac3538babd9d542eac32bdf3ab1d975ceac28a569a9d9d5f4eaa67561452fed4f4eafc75553ab8d1564eaf2c5513abc3157f6a7c757fdaab1d5f0eab4756112e91d5869fac813c3ab81d550eaec81583abdac1050f60757b5820ce6ff6ac7d5d7dabdac10fcb77b5613929ed58ac2bbb567066aed585e9b3b563d268ed58b49bdb563d16b6d5cd6ab5b57454296d584a1b9b563ffea6d5c56ab1b56114686d58651beb56122ebad5865fb6b5761aa0b56cd6ac5ffdd5ab1757556acd11595ab2ba56e2262b563ffef2d5c16aacb56112ed2d58657a4b561a7ee2d58b5fa8b563eaec2d5d902a345305ab1fff7e6aed35579abecd56e6ac75bd39ab08597c6a7b35610b2acd5fc6ab335612de8cd58fb3bd35761aa1796da6ac25c5a9ab1fff4a6ac5c25c9ab1567526ac28bd89ab1d97426af6b05d489f8d58fffae357a1aad8d5860ba635617bee8d595d2aa35711aac8d5c542b1fe311ab7013786ac7874b7c5b0d5d902b2453a1ab2ba5486af5315c1abd515506ac287d81ab0ce7406afa9154a29ff558600afd5612e2df558bffa7d563ffeef558b20abd563c82cf558684a3d561612f7558413add563c4ed7558693a5d563e4ee7558453a9d56110ec7558b89a1d561452fb55c5aaaed567066db5585e9a6d563d26eb558b49aad56574acb55e1aab531316aba35579aac331d66ab0a5569aac216526ab77b371aac298579c9a355ed6087d1b86abd5150fa360d562ffefd558fffaf5562b62dd5585e4a755764aaed558541ab5561572cd55d2aaa3556104ef5558f13ad5561a4ed5558f93a5556114ee5558b89b05534aabd69562aaf65550aab08c57caac5c4d72ab08616e227655752aa99558b5eba557c2aa171ed4aafc55592ab17bf44aaf8554123df1558bffac557bcaad155863fa4556162ea154f0aac7ad56629a1558430bda1382ab085940aac2185fcaba9c15f2add43d1ca9de55842ca795610c2ee55a002ab956ea1ece55cb2aa3957344af655c38aad956fdc6d655b9faa24532cab0c4d732ac790d4cab1ebd632ac26f50cab0b1f7d2ac200574ab1eb56d2ac327534aba5e5752ac2e0d54abb6650eb27295610028a5585d0bc95613421580d92ac3135a4ab1e43492ac5ffdc4ab1fff512add37584ab9e95412ac5af5f8ab1f275e2ac225db8ab08774e2ac32bdd8ab09ef562ac34fd98ab17bf462ac7935e8ab0b4d5a2ac2d0da8ab0cc34a2ac31fdc8ab16bf522ac79fd88ab0859422ac25c5f0ab08615c2aea705b0ab08b94c2add43dd0ab59c1542ac2c7d90abde95442ac2955e0ab1d9f582adfb8da0ab1653482ac794dc0ab0893502ac2a4d80ab1edf402ac7c4dff2b15d35fcac30cdbf2b0bf34fcac7c2ddf2b178b57cae2c959f2bab9547cad3cedef2b0d3d5bcac2aedaf2b1ebb4bcac772dcf2b082b53cac766d8f2b0c0743cac59adf72b17fb5dcad9f0db72b088d4dcac2435d72beed10f846ae562ffecb95d1caa2e5616baf3958afbace56ee46d39584afa4e56156ae39584128f7bb472b080161cac79c5072b09437ecac7ffd7b2b09e16ecaf46553b2b17f176cac21255b2b0c1166cafbc551b2bb1957acac257d6b2b15f56acac2fd52b2b6a8372cac20ad4b2b17fb62cac581d0b2b67c37ccac2035732b1e0d6ccacb3a5332b0aa374cac2a95532b097d64cac57e5132b158178cad2bc42cc5b195855a8b64ba32b088948cac2de5c32b3e5350cafbc55832b095f40cac2435fd2b6a835f4ac20accf85de95f152af3933d2b17ff774ac7ffd5d2bb695674ac2afd1d2ba2c57b4ac318470b1b695cb4ab5a5610c292c4cb4ae9a55cd2bed150b8f69a57762ac6958430a1a56800afa95e3fcaea5610b2da95f512a6a56123eea95c38aaaa56142aca958f1ba2a56e7eaf295bf71aca561172d2958b29a4a561126e2958ae9a8a561466c29585d9a0a5610e6fc958525af25619cedc958bbba7256143eec958b67ab2563e3ecc958fa3a3256d5e6f495d24aad2563c3ad4958b4ea5256d826e495b0098e473492bbb25624ac79c5092b081f7c4ac2965712b0c0f6c4ac33e5312bdf15744ae4255512b17f1644ac2225112bef15784ac2435612b0905684aec0c4158990958608b82561862a0958bfcb0256c886809585a4bfc5617b2bf15860685ff3be2b1d8f4f8acd1647539ef1584b8abc563e12cf15f498a3c5618d6f71584b5adc563b96d7158b15a5c561676e7158b7da9c56100ec715da4282e330e2bfc157d8ac5b3d79c9bb15ac67b6c5618c29b15ce8abac56fdc6ab15845c96e2b962b0859458ac339de62bdac1668a6cc561792d315ac67a8c53262b17ff718af0c542eada3158630af453862b0a29648a60c563f6a1edefe8adcc759dc9bd15ba87b74561572d704ce8ac22e4a6eded15ac67ab45618c2d624e68ac29859dc98d15844bbd457922a1f56da8ad6b4daa2b0c554a8ac3275ca2b0a61548a694563eaec5158b2ba14562b2ef9158b53ae4563f2ed915a58ea645618aae915864eaa4577db27ecee48ad10bdbe4189158b29bc4563ca6b11584a9b44561aa691158449b84561526a1158f49b04562b2681158fa9bf8562ba6be158699b78563ce69e158ba5bb8562ea6ae158619b385617e6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x97f567fac231d1feb9b757bfac7c1d6feb0a296bfac2ee55a4197f59652b9fd65e4aa7f5a79d8ecd38febdbf543fac22d5f7eb1eb55dfaf67d4eaaddbf58530a6fd6a06aebf58b29aafd61126cbf58545a2fd6626af3f5865cacfd6189ad3f5a81aa4fd62ca6e3f584a9a8fd6b1a2c3f58449a0fd63d26fdf58eb9af7d62e96ddf58479a77d61296edf59aeaab7d63acacdf5b63885e0b1beb1f957afad355d6beb0a556afac5d1d2beb9b7572fac7c1d4beb0a2962faee7d50beb08b57cfad7f551829b9f5bcaaa87d3b3eb1fff4cfac32d5d3ebb1f554fad40d593eb0a6544fac7995e3ebd225352a6c7d62ca6d1f58f29a47d61126e1f585499795343eb097160fac329d03eb0bb97f7ac29857deb50356f7af1fe53deb9f75777ac594d5deb1e53677ac254d1deb09877b7ac224d6deb0a936b7ac7a4d2deb17f3737ac222d4deb0a8b637ac2fcd0deb178b7d7ac22cd75eb0b0b6d7ac983535ebc8f5757ac2ce555eb90f5657ac5e1d15eb1d87797ac2a7565eb4f3b697ac34f525eb0cf9717ac2aed45eb16bb617ac7aed05eb09bb7e7ac56ed79eb1dcb6e7ac5f2d39eb082b767ac30ad59eb162b667ac78ad19eb0bab7a7ac766d69eb0b3b6a7ac301d29eb15ab727ac796d49eb1fdb627ac24ed09eb166b7c7ac5fed71eb09db6c7ac28ad31eb0ac5747ae73c551eb16050f84723d613d288f58fffbc3d6a472b0f58adab43d63f4a250ac87ac2ce5c1eb1787507ac761d81eb3a9d407ac33e5feeb1e055fbac5815beebf77167a867dd6a06aef75e3fcabdd62ca6cf758f29a3dd612a6f7758449addd61526d7758f49a5dd61516e7758499a9dd61166c7758479a1dd64c1afb7585b2aedd63acadb7586128e10b36eb0bc975bac3184e745ab758400b2dd63ce28b758bffbcdd7d8eab3758ec8b4dd6172293758bc8b8dd62e0ea3758ad3b0dd63cce837585b3bf5d62fcebd758b0bb75d61a2e9d758f8bbb5d784eaad75cd3ab35d63f2a8d75852abd5d611ceb575c33ab55d62b62957585e4b95d618c2a575dd3ab15d6117285758ed8be5d6152eb975df20b65d619a699758f69ba5d6b382a9758449b25d62b2689758545bc5d61966b1758679b45d64c1a9175b05db85d7aceaa175855ab05d63dce81758af3bf9d6ee46be75a79db79d61a7a9e75855dbb9d63d76ae758ee5b39d610568e758603bd9d62ff6b675ed6299f0baceb0c4d4b3ac7595cceb0b65533ad4b8d8ceb48430f66619d62d4efa758514ac81374eb0c616d3ac7ad574299a75d13aba9d62b62aa7585e4b29d611ce8a758630bc9d7c4eab275854bb49d6b3829275b05dab483c4eb1eb5730a689d7862a16a6e13ac22d504eb08e77e3ac315578eb5da76e3ac318538ebba152f517b1d7ce6aac758ad8b31d617928c75e23abd1d7c8eab4758b8fb51d618aa9475f0aa8f42bc8eb8355523ac31542e3dc475f8daa11d706aaf8758fcaae1d610aad875862aa61d7b82ae875d03aaa1d63c6ec8758bffa21d61a3ef075850fac1d62d9ed0758ad7a41d6ef66e075a3e987c7b40eb17ff603ac2a0d00eb0d1f7fdac78dd7f6b1f476fdac56bd3f6b0ce777dac287d5f6b094367dac33951f6b76f37bdac5b3d6f6b68a36bdac30a52f6b2cff73dacb2954f6b2f2563dac31ad0f6b0a6b7ddac79ad776b096b6ddac772d376b17cb75dac30ad576b162b65dac2ced176b1f5b79dac2d6d676b080769dac2395276bb5b571dac207d476b160d61dac7635076bbdb57edac90947695bdb58526b76d7ab6a9db5c6dabb6d63b4aadb584cab36d66c6a6778c6dac7635eb6b617105ca6d6d6644a0942eadac33952b6b0c6b72dac29ad4b6b1e6b62dac772d0b6b17cb7cdac30ad736b0b3b6cdac7d6d336b0b5b74dac7635536b08e564dacbb95136b0bdd0aca7c6d6116ab1b5c8da8ec2ba36b0c551379646d61572e1b5d75aa86d7c2aac1b5b0f4a06d610c2feb5d4e0afad66acadeb5ecf2a7ad7216aeeb59aeabb2d35d6b0c55675ae6ad51d6bca557b5ac7c4d6d6b16936b5ac764d2d6b0893735ac7a4d4d6b0b93635ac792d0d6b1f4b7d5ac262d756b61e96d5acd5952e699ab5ecf2baad6c3d2aab5c85ab2ad66baa8ab5f65abcad66acab2b58545b4ad63d1692b584c5b8ad61126a2b58f49b0ad6172682b58669bf2d617a6bcb58ec9b72d610029cb5c25a879c3d96b0801565ac79c5996bd8b5465ac224de96b1f135a5ac574da96b0a8b4a5ae5cd5c96b0b4b525ac2e4d896b09d3425ac7ec5f16b08715c5ac35455dc9d8b58f21a62d614e6e8b58f25aa2d6a82ec8b5cb9aa22d63f06f0b58f70ac2d713cad0b58f51823e3216b0801705ac79c5416b174b605ac7d2d016b08cb7f9ac224d7e6b1e936f9ac2e4d3e6b0cd3779ad505d5e6b1693679ac7f4d1e6b1fb17b9ac5b856e6b1ee16b9ad149c2b0197359aea9f04bce6b17ff539afccd58e6b0d27439ac2c5df66b17575d9ac28a5b66b8b854d9ac5ffdd66be085559ae4c55966b159f459ac7e558fa9f335d29aaccd7866ad335863ba4cd7ca6ae3358fcaa8cd614aaa2a0e19afd4d5066b8a357e9ac7e557a6b08556e9ac31553a6b4653769af34d55a6b0b477572734d63f2e8d3585149dbcbea6b08a75a9ac325daa6b97d54a9ac21558fa9e5358f43b14d34a6bb5154122714d6174e8535e18a8265bf26b17ff5c9ac7ffdb26b08bf4c9ac32fdd26b0abf549ac5afd926b1ebf449ac7f1de26b0827589ac205da26b0c17489ac5addc26b1eb7509ac30bd826b0a2f409ac55bdfc6b1d6f5f1ac777dbc6b0bdf4f1af3755dc6b0c4d571ad214d9c6b1685471ac5615ec6b38335b1ae2355ac6b15d34b1ac2f4dcc6b09e1531af1fe58c6b0893431ac7a4df46b17335d1ac56cdb46b1e8b4d1acd155d46b5853551acd595946b3f390f66628d62ffef2358fffac8d7feaad235e3eaa48d7486ae235865fa88d6157ec2358b5fa08d63d7efc358517af0d75382dc35ca1aa70d7e86aec35fe0aab0d64c1acc358530a30d68af64852fa1ac7ffd686b08596a1adbc159dc994358fffb90d7a7aa) (ReplayFast.packedGroup 6 0xc555ee6ebf95bb9b1da14ee6c7e85db9b2c0156e6c224d9b9b1df346e6c582deb9b0b8b5ae6c2f95ab9b1de54ae6f4734f321e5cdf726a97362f72c5cd8423a1736148ef9cd84b3ae7363faed9cd8fe7a6736115ee9cd8acbaa7361452c9cdb584b6c33139b15b178e6c2f25639b086170e6747362c4a91cd853e82b53c39b17ff50e6c7ffd839b86cd40e6c249dfd9b0d175f66c2eddbd9b0b2f4f66c33bddd9b0a3f5766c2afd9d9bd6cd4766c2315ed9b74dd5b66c2ae5b889d6cdf726a5b362e8ae6cdee22a9b361572c6cd9a85a8b130d9b08017d66c79c5759b1fff6d66e4b35359b0a817566c57c5559b1df16566c7f1d159b0c277966c2c9d659b17136966c2165561992cd8f21b8b363ffea2cdee66b0b36178682cd8be1bf336117ebccd8b89a1333b99b1fff4e66ed335d99b16bf5666c205d999b16b74666c30bde99b156f34136d3362e26d4cdfc66a53363ce2e4cde266a93363de284cce266ddc75099b085977267e3363ce2b8cd8f21b63363cea98cd84baba3362aeaa8cd8ebab233616ea88cd85e3bc33617ceb0cd8ff3b43363e6e90cd865bb8336105ea0cd8537b03363cde80cd8fefbfd363c7ebf4d849fb7d363ee29f4d8578bbd363e86af4d842cb3d3611728f4ddda6bdd36116ab74d860fb5d3618aa974dab51b9d37b3caa74dfda6b1d3610be874d85da85d7bf69b082575f26ed378a9adb4d860fa6d3618aaeb4dd2a6aad36a32ecb4d864fa2d36594af34d9792acd37469ad34d8b9fa4d369e6ee34da79da2833469bcd4d61a6c594d069b09537ea6c224d7a9b1e936ea6c7c4d3a9b0a8b76a6c23cd5a9b31352f8e735362b228d4d84c8bd5362dc2b54d84f0b553611ee954dc506b95363c3a5308d2a6de844e111c54d8626a1536183ef94d862aae5363d6ad94d855aa65362e7ee94d842faa537a38ac94d864fa2536b716f14dbd08ac5368422d14d84c8a45361126e14d8408a85362e66c14d8ef9a0536ace2fe4da945af9364c1ade4d8b26a793666b209e8f726c31355c9b1e436726c5ffd1c9bb18d7b26c7d356c9b08cd6b26c56752c9b1d9d7326c2e754c9b179d6326c309d0c9b16277d26c285d749b1e176d26c56dd349b092f7526c7dbd549b083f6526c56fd149b0bbf7926c5d0d649b0ac36926f2635249b15b17126c2f25449bf44d6126c22d5049b08617e26c787d789b0c556e26c7ad5389bdbd97626c2ad5589b1fbf6626c7a7d189bd1c5052f7d137a09ab44d8fdfb513610c2944de426b9137889aa44d9d85ae133889b0a554226c7a7df09bdbd90f0f6e1363c3ed84dedeca61363d3ee84d9652aa1369e765da2e426c7e55109b08557826c3155609bd1b53863741361572904dd026b813618aa1e1ed026c79c5809b0cdf4026c2185ff1b750f5fc6eb635bf1b0a5f4fc6c2ed5df1be38d57c6c224d9f1b1f1347c6c574def1b1e1f5bc6f6f65af1b1e9f4bc6c2955cf1b2ca553c6cbc958f1beb8d43c6c5b85f71b1ee15dc6cebcdb71b17f14dc6dc28c1321eb8d8ac8aae363ca6cb8d84a9a2e361526f38d8f49ace3617e6d38daf8ea4e363c3a3b34f1c6c2005471b1e7161c6c594d071b0cd37ec6dd68d7b1b09916ec6c7ec53b1b1fc176c6c312473e5ad8d8400b36363ce28d8dd4c6bd6362b22b58d84c8b56362dc2958d8f70b963613c2a58d9d79b16361126858d8669be63614e6b98d8fd8b663611f2998d8fe0ba6361892220ad4c6efe9412a5c98d86aba26367fb2f18ddcf2b6c33631b0c4d68c6c5ffd231ba28d70c6c3335431b0acd60c6c5af5031b0b277f46c7c9d7d1b17176f46c225d3d1b08777746c32bd5d1b0d3f6746c31fd1d1b968d7b46c22d56d1b928d6b46eec343ead968dc346b9a363eaea68d8514b1a37062adb0cc346c56c5f51b928d5d46cec2db51b08614d46c7b7dd51b0bb55546c2c7d951b095f4546c3155e51b08255946dd43da51b0c9d05b264a3706aae28d862a82c7b451b08016146c3135051b17ff7e46eac35791b16c56e46c7b15391b09c57646c5b35591b1e476646c351d191b1d677a46c5d9d691b0a376a46c233d291b166f7246c5dbd491b0cef6246c7bbd091b08817c46f7c35711bd08d6c46ec235311b0bc97446c2ae5511b888d6446c3154135d888d84d7bc23618c2fec4d846eb055f619d08d8ef7a4237811ae08d85cba82362ceafb0ce046c56c5011b0bc97f86d4c757e1b52115b8677c36116a9f0dfd86bbc362b62af0d85e4b3c370e1a8f0d8ef7bdc36a63ab70dce12b5c36b382970d8fcab9c3610aaa70d862ab1c3696861daec386c7ad4135dfb0d85cbaec361452db0de18aa6c36885eeb0d8fcaac813561b08016586c3135161b17ff7986f7035661b16296986c24a5261b0d297186c2ca5461b0c876186c5a1d061b09a77e86c769d7a1b17d76e86c30dd3a1b08b77686c26dd5a1b0bb76686c7edd1a1bc90d7a86c7e556a1b0a556a86c24dd2a1b16377286e14354a1b0a836286c32e5f809850d8530be437041ab90db9fab64363d2e990dfd62ba4367702a90d8514a1fe3921b910d4486e1835e21b08b95886c32e5a21bfac5630664436116ae10de306a8437781ac10d8f99a04361526fe0d8ed9af837841ade0d849ba7836594aee0d9792ab8372c1ace0dc506a38368342f60d856bad8362cbad60d84f0820632c1b4f3b7306c29dd4c1b1eb50b1b71837862a1e96c306f6835f41b1e975d06e00558629da0d85e4a68362c6eea0d862aaa83618c2ca0df906af033141b9615055e7c8363ce2b20d8659b48366472920d94eeb88362b26a20d86248f313841b08554106c2185f81b73f55e06c21846109dc0d8400a70363ce2ec0d8bffab03756eacc0d8f30a303612c2f40d8ab0ad03616c2d40d8583a5036150ee40d8623a9036128ec40d8ee3a1036144ef80d8493ae0362e4ed80d8b00a60361602e80d85b8aa03611e2c80dc6faa20362e8ef00d862aac0378fead00d8653a4037ffeae00d845aa80362ceac00dcfbaa003618c21f06fffac29857feb50356ffac794d3feb0a9377fac2fcd5feb))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x17ff61ea670b7b05aec2de616ab0b62f3289cce616c7ffd185b0d577a16c595d685b1e976a16c565d285b16a77216c7c1d485b1f576216c255d085b0b977c16c5c4d705b1799739a760b63ffe982d8ad8ba0b62f32a82dffe6b20b6e9ba882d8b89bc0b6117eb02d8b5fb40b63f8e902d840bb80b62d6ea02d8617b00b62ade802d8eefb4f53ff9bf9355fe6c79c5bf9b1e434fe6c5ffddf9b085957e6f97359f9b1e7547e6c25d5ef9b1d755be6c2dd5af9b15c74be6c2f1dcf9b0be753e6c7f9d8f9b1f3743e6c32ddf79b082f5de6c29bdb79b17df4de6c24fdd79b1f7155e6c2bc5979b1f4345e6c595de79b0a2959e6f6c35a79b08b549e6e7f95c79b167551e6c307d879b082541e6c5cfdfb9b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xae2d851fb38b6157e8e2dcd16bd8b7b85ab62df316b58b61972962dba6eb1b33cc5b17ff5316c7ffd8c5b0c2f4316c2cbdf45b9c2d5d16e08b5b45b1d9944e6668b62ffeea2d8fffaa8b7845aca2d863fa28b62b7ef22d855fac8b7b85ad22dee22a48b62e8ae22d8462a88b62f32ec74e116c21653859822dce16bf0b62e26bc2d8eccaff33b85b) (ReplayFast.packedGroup 0 0xa12de116b04b62ffe812d8fffbf8b7cc5abe2d8493b78b61a2e9e2d85dbbb8b619de)))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 20 ||| pos 23 ||| pos 26 ||| neg 32 ||| neg 38 ||| pos 43 ||| pos 84 ||| neg 87 ||| neg 96 ||| pos 100 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 20 ||| pos 23 ||| pos 26 ||| neg 32 ||| neg 38 ||| pos 43 ||| pos 84 ||| neg 87 ||| neg 96 ||| pos 100) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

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
      change ((2 ^ 17 : Nat) ||| 2 ^ 41 ||| 2 ^ 46 ||| 2 ^ 52 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 86 ||| 2 ^ 168 ||| 2 ^ 175 ||| 2 ^ 193 ||| 2 ^ 200).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h46 : (2 ^ 46 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h52 : (2 ^ 52 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h175 : (2 ^ 175 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h200 : (2 ^ 200 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h41, h46, h52, h65, h77, h86, h168, h175, h193, h200]
      rfl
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
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
  have b23 : CertH5.Sinz.extAssign p w 23 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (23 : Nat) = CertH5.slot 22 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, true, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mp hl⟩
    cases hf
  have b26 : CertH5.Sinz.extAssign p w 26 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (26 : Nat) = CertH5.slot 25 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, true, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5FormatShared.layer1_if_beq (s i) (s 0)).mp hl⟩
    cases hf
  have b87 : CertH5.Sinz.extAssign p w 87 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, (C5FormatShared.layer1_if_beq (s i) (s 0)).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5FormatShared.layer1_if_beq (s i) (s 0)).mpr hs⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5FormatShared.layer1_if_beq (s i) (s 0)).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b20 b23 b26 b32 b38 b43 b84 b87 b96 b100
