import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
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


def restore27 (z : Fin 52 → Bool × Fin 64) : Path :=
  fun i => ((z i).1,fun j => (z i).2.val.testBit j.val)
theorem back27 (z : Fin 52 → Bool × Fin 64) (i : Fin 52) :
    col (restore27 z) i = (z i).2.val := by
  exact (show ∀ y : Fin 64, pack (fun j : Fin 6 => y.val.testBit j.val) = y.val by decide) (z i).2

def nearSet (s : List Nat) (x : Nat) := s.any fun y => adjacent y x

theorem Sheet.union {p : Path} {k : Nat} {w d : List Nat}
    (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) :
    w.countP (nearSet s) ≤ 2*s.length := by
  induction s with
  | nil => simp [nearSet]
  | cons y s ih =>
    have add (l : List Nat) : l.countP (nearSet (y::s)) ≤ l.countP (adjacent y) + l.countP (nearSet s) := by
      induction l with
      | nil => simp
      | cons x l il =>
        simp only [List.countP_cons,show nearSet (y::s) x = (adjacent y x || nearSet s x) by simp [nearSet]]
        cases adjacent y x <;> cases nearSet s x <;> simp <;> omega
    have := add w
    have u := ih (fun x hx => sub (by simp [hx]))
    have v := h.degree y (sub (by simp))
    rw [List.length_cons]
    omega

theorem oddBudget {p k w d} (h : Sheet p k w d) (hk : k%2=1) :
    odd6 (col p 0) = odd6 (col p 51) ∧
    (emptyCols w).countP odd6 + bit (col p 0) = cap k := by
  have a := h.split odd6
  rw [show cube.countP odd6 = 32 by decide] at a
  have b := h.balance
  have c := h.area
  unfold cap
  unfold bit at *
  cases x : odd6 (col p 0) <;> cases y : odd6 (col p 51) <;>
    simp only [x,y,Bool.false_eq_true,↓reduceIte] at b ⊢ <;> first | omega | exact ⟨True.intro,by omega⟩

theorem tight {p k w d} (h : Sheet p k w d) (hk : k%2=1)
    (s : List Nat) (sub : s ⊆ d) (mono : ∀ x ∈ s, odd6 x = false) :
    cube.countP (nearSet s) + bit (col p 0) ≤ 2*s.length + cap k := by
  have m : (emptyCols w).countP (nearSet s) ≤ (emptyCols w).countP odd6 := by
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
    exact List.mem_filter.mpr ⟨hx,by simpa using f⟩
  have := h.union s sub
  have a := h.split (nearSet s)
  have b := (oddBudget h hk).2
  omega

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
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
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
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (1 <<< (v%2048)) ||| readBits n (v/2048)
end Replay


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
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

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


def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast


private theorem peel_one {f : Nat → Bool} {m : Nat} (k : Nat)
    (h : Replay.Sat f m) (hk : f (k / 2) ≠ (k % 2 == 0)) :
    Replay.Sat f (m ^^^ (1 <<< k)) := by
  obtain ⟨i, hi, ei⟩ := h
  by_cases hik : i = k
  · subst hik; exact False.elim (hk ei)
  · refine ⟨i, ?_, ei⟩
    rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp [hi, Ne.symm hik]

private theorem peel_all {f : Nat → Bool} :
    ∀ (ks : List Nat) (m : Nat), Replay.Sat f m →
    (∀ k ∈ ks, f (k / 2) ≠ (k % 2 == 0)) →
    (ks.foldl (fun acc k => acc ^^^ (1 <<< k)) m) = 0 → False
  | [], m, h, _, hm => by
    subst hm
    obtain ⟨i, hi, _⟩ := h
    simp at hi
  | k :: ks, m, h, hks, hm =>
    peel_all ks (m ^^^ (1 <<< k))
      (peel_one k h (hks k (List.mem_cons_self ..)))
      (fun x hx => hks x (List.mem_cons_of_mem k hx))
      hm

namespace Q7.OrbitH7
open Wedge
private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 3 z).toNat + (adjacent 63 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 3) +
      (l.filter w.contains).countP (adjacent 63) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 3 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 63 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [0,3,63] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [0,3,63], 2 ≤ w.countP (adjacent x) := by
  have nine : missing w (columns true) ≤ 10 := by
    have a := (h.capacity.2 true).2
    rw [List.countP_eq_length_filter] at a
    unfold missing columns
    rw [List.filter_filter]
    simp only [emptyCols,cube,shade,List.filter_filter] at a
    simpa only [Bool.and_comm,show cap 7 = 10 by decide] using a
  have paid := charge w (columns true)
  have zero : allowance = 0 := rfl
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 16 := by decide +kernel
  have bound (x : Nat) (hx : x ∈ [0,3,63]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 0 (by decide)
  have h1 := bound 3 (by decide)
  have h2 := bound 63 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 0) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 3) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 63) (by decide)
  constructor
  · unfold PoolCut; omega
  intro x hx
  simp at hx
  rcases hx with rfl|rfl|rfl|rfl <;> omega
end Q7.OrbitH7
namespace CertH7
abbrev Valid := Replay.Sat
def pos (i : Nat) := 1 <<< (2*i)
def neg (i : Nat) := 1 <<< (2*i+1)
open Q7.OrbitH7 Wedge

abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x s : Nat) := 129+x+64*s
def digit (x s i : Nat) := 257+12*s + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,63]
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

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos, Nat.one_shiftLeft],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg, Nat.one_shiftLeft],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

end CertH7

namespace Q7.OrbitH7
open Wedge CertH7
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (d t : List Nat) (p : Path) : Prop where
  ord : Good p
  sh : Wedge.Sheet p 7 t d
  ends : (p 0).1 ≠ (p 51).1
  dbl : ∀ x ∈ ports, Double p x

variable {p : Path} {d : List Nat} {t : List Nat}

theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2
theorem Physical.both (h : Physical d t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

theorem Physical.endLayer (h : Physical d t p) : layer p 51 = 1 := by
  exact if_neg (Ne.symm h.ends)

def endCol (p : Path) (s : Nat) := if s=0 then col p 0 else col p 51

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 256 then endCol p ((n-129)/64) = (n-129)%64
                else ∃ s i, s < 2 ∧ i < 6 ∧ digit (endCol p s) s i = n)

theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]


theorem atEnd {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (endpoint x s) = true ↔ endCol p s = x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),
    show (129+x+64*s-129)/64=s by omega,show (129+x+64*s-129)%64=x by omega]

theorem bits {x s i : Nat} (hx : x < 64) (hs : s < 2) (hi : i < 6)
    (a : assign p (endpoint x s) = true) : assign p (digit x s i) = true := by
  have lo : 256 < digit x s i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨s,i,hs,hi,by rw [(atEnd hx hs).mp a]⟩

theorem Physical.conflict (h : Physical d t p) (k : Nat) (_ : k < 12)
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

theorem Physical.present_iff (h : Physical d t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ t := by
  rw [present, cell hx (by decide),cell hx (by decide), h.sh.seen]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical d t p) (xs : List Nat) (ok : cycleOK xs)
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
          unfold near at edge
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

end Q7.OrbitH7
namespace Q7.OrbitH7
open Wedge CertH7
variable {p : Path} {d t : List Nat}
def idAt (p : Path) (i : Fin 52) := slot (col p i) (layer p i)
def inside (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 128
instance (x) : Decidable (inside x) := by unfold inside; infer_instance
theorem inv (h : inside x) : slot (project x) (sheet x) = x := by
  unfold inside at h; unfold slot project sheet; omega
theorem proj (p : Path) (i) : project (idAt p i) = col p i := by
  have := col_lt p i
  unfold project idAt slot; omega
theorem side (p : Path) (i) : sheet (idAt p i) = layer p i := by
  have := col_lt p i
  unfold sheet idAt slot; omega
theorem bounds (p : Path) (i) : inside (idAt p i) := by
  have := col_lt p i
  have := layer_lt p i
  unfold inside idAt slot; omega
theorem hit {x} (b : inside x) : assign p x = true ↔ ∃ i, idAt p i = x := by
  have eq := inv b
  have h := cell (p:=p) (x:=project x) (s:=sheet x) (by unfold project; omega)
    (by unfold inside at b; unfold sheet; omega)
  rw [eq] at h
  rw [h]
  constructor
  · rintro ⟨i,ci,li⟩
    exact ⟨i,by rw [idAt,ci,li,eq]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,(proj p i).symm,(side p i).symm⟩
theorem edge (h : Physical d t p) (i j) :
    near (idAt p i) (idAt p j) = true ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  rw [←h.ord.2,near,proj,proj,side,side]
  by_cases e : (p i).1 = (p j).1
  · rw [if_pos ((layer_eq p i j).mpr e)]
    simp [e,col,adj_pack]
  rw [if_neg (mt (layer_eq p i j).mp e)]
  simp [e,col,pack_injective.eq_iff]
theorem inj (h : Physical d t p) : Function.Injective (idAt p) := by
  intro i j e
  have a := congrArg project e
  have b := congrArg sheet e
  rw [proj,proj] at a
  rw [side,side] at b
  exact h.ord.1 (Prod.ext ((layer_eq _ _ _).mp b) (pack_injective a))

def triple (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=3 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
instance (x ns) : Decidable (triple x ns) := by unfold triple; infer_instance
theorem upper (h : Physical d t p) (x ns) (ok : triple x ns)
    (a : assign p x) (all : ∀ y ∈ ns, assign p y = true) : False := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have sub : ns ⊆ [idAt p l,idAt p r] := by
    intro y hy
    obtain ⟨b,e⟩ := ok.2.2.2 y hy
    obtain ⟨j,rfl⟩ := (hit b).mp (all y hy)
    rcases (edge h i j).mp e with f|f
    · have : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
      simp [this]
    · have : j=l := Fin.ext (by simp [l];omega)
      simp [this]
  have a := ok.2.1.length_le_of_subset sub
  rw [ok.2.2.1] at a
  contradiction

def six (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=6 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
instance (x ns) : Decidable (six x ns) := by unfold six; infer_instance
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem cap7 (x : Nat) (bx : inside x) (ys : List Nat) (nd : ys.Nodup)
    (ad : ∀ y ∈ ys, inside y ∧ near x y = true) : ys.length ≤ 7 := by
  let l := slot (project x) (1-sheet x) ::
    [1,2,4,8,16,32].map (fun z => slot (project x ^^^ z) (sheet x))
  apply List.Nodup.length_le_of_subset nd (l₂:=l)
  intro y hy
  obtain ⟨b,e⟩ := ad y hy
  unfold near at e
  split at e
  · rename_i a
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨_,List.contains_iff_mem.mp e,by
      rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,a,inv b]⟩))
  · rename_i a
    have eq : 1-sheet x = sheet y := by
      unfold inside at b bx
      unfold sheet at *
      omega
    exact List.mem_cons.mpr (.inl (by rw [beq_iff_eq.mp e,eq,inv b]))
end Q7.OrbitH7

namespace Q7.OrbitH7
open Wedge CertH7

def rank (d : List Nat) (n : Nat) := d.countP (fun a => decide (a<n))
def D (x : Nat) := 281+x
def T (x j : Nat) := 344+7*x+j
noncomputable def ext (p : Path) (d : List Nat) (n : Nat) : Bool :=
  if n ≤ 280 then assign p n else if n ≤ 344 then decide (n-281 ∈ d)
  else decide ((n-345)%7+1 ≤ rank d ((n-345)/7))

theorem countStep (d : List Nat) (nd : d.Nodup) (x : Nat) :
    rank d (x+1) = rank d x + if x ∈ d then 1 else 0 := by
  induction d with
  | nil => simp [rank]
  | cons y t ih =>
    obtain ⟨ne,n⟩ := List.nodup_cons.mp nd
    have h := ih n
    simp only [rank,List.countP_cons,decide_eq_true_eq,List.mem_cons] at h ⊢
    by_cases e : x=y
    · subst y; simp [ne] at h ⊢; omega
    simp only [e,false_or]
    simp only [show y<x+1 ↔ y<x by omega]; omega

theorem delta (p : Path) (d : List Nat) (x) (b : x<64) :
    ext p d (D x) = true ↔ x ∈ d := by
  simp [ext,D,show ¬281+x≤280 by omega,show 281+x≤344 by omega]

theorem value (p : Path) (d : List Nat) (x j) (l : 1≤j) (u : j≤7) :
    ext p d (T x j) = true ↔ j ≤ rank d x := by
  unfold ext T
  rw [if_neg (by omega),if_neg (by omega),decide_eq_true_eq,
    show (344+7*x+j-345)%7+1=j by omega, show (344+7*x+j-345)/7=x by omega]

variable {d t : List Nat} {p : Path} (h : Physical d t p)
include h

theorem finish : Valid (ext p d) (pos (T 64 7)) := by
  apply posOk
  rw [value _ _ _ _ (by decide) (by decide)]
  have sub : d ⊆ d.filter (fun a => decide (a<64)) := by
    intro x hx
    obtain ⟨i,_,_,ci,_,_⟩ := (h.sh.ports x).mp hx; exact List.mem_filter.mpr ⟨hx,decide_eq_true (ci ▸ pack_lt _)⟩
  have := h.sh.distinct.length_le_of_subset sub
  rw [h.sh.size] at this
  rwa [rank,List.countP_eq_length_filter]

theorem start (j : Nat) (ok : 1 ≤ j ∧ j ≤ 7) : Valid (ext p d) (neg (T 0 j)) := by
  apply negOk
  rw [ne_eq,value _ _ _ _ ok.1 ok.2]
  have : rank d 0 = 0 := by simp [rank]
  omega

theorem inc (x j) (ok : x < 64 ∧ 1 ≤ j ∧ j ≤ 7) :
    Valid (ext p d) (neg (T (x+1) j) ||| pos (T x j) ||| pos (D x)) := by
  by_cases a : ext p d (T (x+1) j)
  · by_cases b : ext p d (T x j)
    · exact left (right (posOk b))
    apply right; apply posOk
    rw [delta p d x ok.1]
    rw [value _ _ _ _ ok.2.1 ok.2.2,countStep d h.sh.distinct] at a
    rw [value _ _ _ _ ok.2.1 ok.2.2] at b
    split at a <;> first | assumption | omega
  exact left (left (negOk a))

theorem prev (x j) (ok : x < 64 ∧ 2 ≤ j ∧ j ≤ 7) :
    Valid (ext p d) (neg (T (x+1) j) ||| pos (T x j) ||| pos (T x (j-1))) := by
  by_cases a : ext p d (T (x+1) j)
  · apply right; apply posOk
    rw [value _ _ _ _ (by omega) (by omega)]
    rw [value _ _ _ _ (by omega) ok.2.2,countStep d h.sh.distinct] at a
    split at a <;> omega
  exact left (left (negOk a))

theorem pinD (x s : Nat) (ok : x < 64 ∧ s < 2) :
    Valid (ext p d) (neg (D x) ||| pos (slot x s)) := by
  by_cases a : ext p d (D x)
  · apply right; apply posOk
    rw [delta p d x ok.1] at a
    obtain ⟨i,j,_,ci,cj,ne⟩ := (h.sh.ports x).mp a
    rw [ext,if_pos (by unfold slot;omega),cell ok.1 ok.2]
    have dif := mt (layer_eq p i j).mp ne
    have := layer_lt p i
    have := layer_lt p j
    by_cases eq : layer p i=s
    · exact ⟨i,ci,eq⟩
    exact ⟨j,cj,by omega⟩
  exact left (negOk a)
end Q7.OrbitH7

namespace Q7.OrbitH7
open Wedge CertH7
variable {p : Path} {d t : List Nat}
theorem Physical.sub (h : Physical d t p) : ports ⊆ d :=
  fun x hx => (h.sh.ports x).mpr (h.dbl x hx)
theorem Physical.even (h : Physical d t p) (s : Nat) : odd6 (endCol p s) = false := by
  have a := Wedge.tight h.sh (by decide) ports h.sub (by decide)
  rw [show Wedge.cube.countP (Wedge.nearSet ports) = 16 by decide +kernel,
      show ports.length=3 by rfl, show Wedge.cap 7=10 by rfl] at a
  have b := (Wedge.oddBudget h.sh (by decide)).1
  unfold Wedge.bit at a
  unfold endCol
  split <;> first | rw [←b]; split at a <;> simp_all | split at a <;> simp_all

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem lower (h : Physical d t p) (x ns) (ok : six x ns) (a : assign p x) :
    (odd6 (project x) = false ∧ assign p (endpoint (project x) (sheet x))) ∨
    ∃ y ∈ ns, assign p y = true := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  rw [proj,side]
  by_cases l : i=0
  · subst i
    left
    rw [show layer p 0 = 0 by simp [layer]]
    exact ⟨h.even 0,(atEnd (col_lt _ _) (by decide)).mpr rfl⟩
  by_cases r : i=51
  · subst i
    left
    rw [h.endLayer]
    exact ⟨h.even 1,(atEnd (col_lt _ _) (by decide)).mpr rfl⟩
  right
  let u : Fin 52 := ⟨i.val-1,by omega⟩
  let v : Fin 52 := ⟨i.val+1,by omega⟩
  have ui : u.val+1=i.val := by simp [u];omega
  have iv : i.val+1=v.val := rfl
  apply Classical.byContradiction
  intro no
  have miss (j) : idAt p j ∉ ns := fun m => no ⟨_,m,(hit (bounds p j)).mpr ⟨j,rfl⟩⟩
  have ne : idAt p u ≠ idAt p v := fun e => by have := inj h e; omega
  have nd : (idAt p u :: idAt p v :: ns).Nodup := List.nodup_cons.mpr
    ⟨by simp [ne,miss],List.nodup_cons.mpr ⟨miss v,ok.2.1⟩⟩
  have z := cap7 _ ok.1 _ nd (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|m
    · exact ⟨bounds _ _,(edge h _ _).mpr (.inr ui)⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨bounds _ _,(edge h _ _).mpr (.inl iv)⟩
    exact ok.2.2.2 _ m)
  simp [ok.2.2.1] at z

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem Physical.horiz (h : Physical d t p) (x s : Nat) (ns : List Nat)
    (hx : x ∈ ports) (hs : s < 2) (all : ∀ y : Fin 64, adjacent x y.val → y.val ∈ ns) :
    ∃ y ∈ ns, assign p (slot y s) = true := by
  have b := (geometry h.sh h.sub true).2 x hx
  rw [List.countP_eq_length_filter] at b
  apply Classical.byContradiction
  intro no
  obtain ⟨i,ci,li⟩ := h.both x (1-s) hx (by omega)
  obtain ⟨j,cj,lj⟩ := h.both x s hx hs
  have ij := (h.ord.2 i j).mp (.inr ⟨fun e => by have := (layer_eq _ _ _).mpr e; omega,
    pack_injective (ci.trans cj.symm)⟩)
  let a : Fin 52 := ⟨i.val-1,by omega⟩
  let z : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have sub : t.filter (adjacent x) ⊆ [col p (if i.val+1=j.val then a else z)] := by
    intro y hy
    obtain ⟨m,ad⟩ := List.mem_filter.mp hy
    obtain ⟨u,rfl⟩ := (h.sh.seen y).mp m
    have nsu := all ⟨_,col_lt p u⟩ ad
    have ne : layer p u ≠ s := fun e => no ⟨_,nsu,(cell (col_lt p u) hs).mpr ⟨u,rfl,e⟩⟩
    have su := (layer_eq p i u).mp (by have := layer_lt p u; omega)
    rw [←ci] at ad
    have e := (h.ord.2 i u).mp (.inl ⟨su,(adj_pack _ _).mp ad⟩)
    have ju : j ≠ u := by intro q; subst u;omega
    apply List.mem_singleton.mpr
    apply congrArg (col p)
    apply Fin.ext
    split <;> simp [a,z] <;> first | omega | rw [Nat.mod_eq_of_lt (by omega)]; omega
  have c := (h.sh.nd.sublist List.filter_sublist).length_le_of_subset sub
  simp at c
  omega
end Q7.OrbitH7

namespace Q7.OrbitH7
open Wedge CertH7
variable {p : Path} {d t : List Nat} (h : Physical d t p)

theorem before {x} (b : x ≤ 280) : ext p d x = assign p x := if_pos b
include h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem up (x ns) (ok : triple x ns) :
    Valid (ext p d) (neg x ||| lits neg ns) := by
  by_cases a : ext p d x
  · apply right
    apply Classical.byContradiction
    intro no
    rw [before (by have := ok.1; unfold inside at *;omega)] at a
    apply upper h x ns ok a
    intro y hy
    have b := (ok.2.2.2 y hy).1
    rw [←before (d:=d) (by unfold inside at b; omega)]
    exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hy (negOk ne)))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem low (x ns) (ok : six x ns) :
    Valid (ext p d) (neg x ||| lits pos ns |||
      (if odd6 (project x) then 0 else pos (endpoint (project x) (sheet x)))) := by
  have b := ok.1
  unfold inside at b
  by_cases a : ext p d x
  · rw [before (by omega)] at a
    rcases lower h x ns ok a with ⟨e,z⟩|⟨y,hy,r⟩
    · apply right
      rw [e,if_neg (by decide)]
      apply posOk
      rw [before (by unfold endpoint project sheet; omega)]
      exact z
    · apply left; apply right
      apply anyOk (g:=pos) hy
      apply posOk
      have byy := (ok.2.2.2 y hy).1
      rw [before (by unfold inside at byy;omega)]
      exact r
  exact left (left (negOk a))

theorem cycle (xs) (ok : cycleOK xs) : Valid (ext p d) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply h.forest xs ok
  intro x hx
  have b := ok.2.2 x hx
  rw [←before (d:=d) (by omega)]
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

theorem pinC (x s : Nat) (ok : x ∈ ports ∧ s < 2) :
    Valid (ext p d) (pos (slot x s)) := by
  have b : x<64 := by have := ok.1; simp [ports] at this;omega
  apply posOk
  rw [before (by unfold slot;omega)]
  exact (cell b ok.2).mpr (h.both x s ok.1 ok.2)

theorem bitC (x s i : Nat) (ok : x < 64 ∧ s < 2 ∧ i < 6) :
    Valid (ext p d) (neg (endpoint x s) ||| pos (digit x s i)) := by
  by_cases a : ext p d (endpoint x s)
  · apply right; apply posOk
    rw [before (by unfold endpoint;omega)] at a
    rw [before (by unfold digit;cases x.testBit i <;> simp <;> omega)]
    exact bits ok.1 ok.2.1 ok.2.2 a
  exact left (negOk a)

theorem conC (k : Nat) (ok : k < 12) :
    Valid (ext p d) (neg (257+2*k) ||| neg (258+2*k)) := by
  by_cases a : ext p d (257+2*k)
  · apply right; apply negOk
    rw [before (by omega)] at a
    rw [before (by omega)]
    exact h.conflict k ok a
  exact left (negOk a)

theorem row (x s ns) (ok : x ∈ ports ∧ s < 2 ∧ (∀ y : Fin 64, adjacent x y.val → y.val ∈ ns)
    ∧ (∀ z ∈ ns, z < 64)) : Valid (ext p d) (lits (fun z => pos (slot z s)) ns) := by
  obtain ⟨y,hy,e⟩ := h.horiz x s ns ok.1 ok.2.1 ok.2.2.1
  apply anyOk (g:=fun z => pos (slot z s)) hy
  apply posOk
  have := ok.2.2.2 y hy
  rw [before (by unfold slot;omega)]
  exact e

theorem regular (x : Nat) (hx : x ∈ columns true) : bad t x = false := by
  have cut := (geometry h.sh h.sub true).1
  unfold PoolCut allowance at cut
  apply Bool.eq_false_iff.mpr
  intro e
  have := List.countP_pos_iff.mpr ⟨x,hx,e⟩
  omega

theorem forced (x s : Nat) (ok : x ∈ columns true ∧ 2 ≤ mult x ∧ s < 2) :
    Valid (ext p d) (neg (slot x s)) := by
  have a := regular h x ok.1
  have b := List.mem_range.mp (List.mem_filter.mp ok.1).1
  apply negOk
  rw [ne_eq,before (by unfold slot;omega),cell b ok.2.2]
  intro seen
  obtain ⟨i,e,_⟩ := seen
  have m := List.contains_iff_mem.mpr ((h.sh.seen x).mpr ⟨i,e⟩)
  rw [bad,if_pos m] at a
  simp [ok.2.1] at a

theorem filled (x : Nat) (ok : x ∈ columns true ∧ mult x = 0) :
    Valid (ext p d) (pos (slot x 0) ||| pos (slot x 1)) := by
  have a := regular h x ok.1
  have b := List.mem_range.mp (List.mem_filter.mp ok.1).1
  have hit : x ∈ t := by
    by_cases e : x ∈ t
    · exact e
    simp [bad,e,ok.2] at a
  rcases (h.present_iff b).mpr hit with e|e
  · apply left; apply posOk; rw [before (by unfold slot;omega)]; exact e
  · apply right; apply posOk; rw [before (by unfold slot;omega)]; exact e
end Q7.OrbitH7


namespace TripleBLeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xe65c5388)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xa212423809) (leaf 0x150e9a28c)) (leaf 0x1e23b4758ad))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x11762744c)) (leaf 0x1a233c48851)) (.fork (leaf 0x1de1bc2782f) (leaf 0x1be35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1308b0)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x173ee02a0)) (leaf 0x73066))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x134e624c2)) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19a2b44680d) (leaf 0x121812))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xf45e1258)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x161ebc296)) (leaf 0x1ee39c5b877))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x126e46274)) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021e43b839) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x10ce12422)) (leaf 0x1d6334658c3)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x2b7)) (leaf 0x1622b41882d))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x14267d284)) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b627c4d88b) (leaf 0xdb5af24a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 15 4 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 45 7 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 29 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 55 7 (by decide))⟩,(filled h 50 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 37 7 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 19 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 50 6 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 33 7 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(prev h 26 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(start h 3 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 41 6 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xecdd2254)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x15a6ad292)) (leaf 0x1ea3cc728d5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x11f637270)) (leaf 0x1ea35469855)) (.fork (leaf 0xea1cc2a835) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x106e06262)) (leaf 0x1ae33c63847)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x1816fb2a8)) (leaf 0xba1340e80d))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x13ae6e280)) (leaf 0x1d639c718a3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x123896))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xfbdf025c)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1696cb29a)) (leaf 0x2023c460881))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x13d8ca)) (leaf 0x1b235464859)) (.fork (leaf 0x18622c41803) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x111e1c268)) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1b43584d) (leaf 0x2023c440871))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x148e8a512)) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1822844f891) (leaf 0xe0dba24c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 17 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 48 5 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 31 6 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 24 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 39 5 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 21 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 52 7 (by decide))⟩,(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 27 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 43 5 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1298a2)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1488e0)) (leaf 0x1da3945686d))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x11b62f26e)) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1da3ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x103e00260)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x17a6ed2a4)) (leaf 0x11620c05803))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x137e6827e)) (leaf 0x2023846e8a1)) (.fork (leaf 0x14224447889) (leaf 0x122894))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0xf85e925a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1656c3298)) (leaf 0x1f63cc6d8bb))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x13c848)) (leaf 0x1b235c6a899)) (.fork (leaf 0x1f61ec3983b) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1348b8)) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d21a433829) (leaf 0xde19c27847))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x145e84286)) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0xdd5b3364))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 30 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(inc h 23 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 38 6 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 20 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 51 6 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 42 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xf05d9256)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x15e6b5294)) (leaf 0x1f23dc738d7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x12363f272)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1dc39837) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x10a60d264)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x188f0a2ac)) (leaf 0x7e0ec0f81b))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x13de74282)) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ae27c4b817) (leaf 0x124898))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xfedf625e)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x14f8ee)) (leaf 0x5702e))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x132e5e27c)) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1922a444809) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x114e2226a)) (leaf 0x1a233c66891)) (.fork (leaf 0x1da1b42682d) (leaf 0x1ee35c5b897))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x14ce9228a)) (leaf 0x1d239464869)) (.fork (leaf 0x1ca2b4528a3) (leaf 0xe3dc024e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 18 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 49 6 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 32 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 25 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 40 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 22 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 54 1 (by decide))⟩,(filled h 22 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 37 3 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 28 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 44 6 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xe75c738c)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xb214424809) (leaf 0x15369f28e)) (leaf 0x1da3ac668ad))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x13783e)) (leaf 0x1c234466891)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1ba36c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x102dfe260)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0xce19431823) (leaf 0x1776e72a2)) (leaf 0x2402803004003004))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x136e6627e)) (leaf 0x1be35c6789f)) (.fork (leaf 0x19e27c4780f) (leaf 0xce595242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x12d82a)) (leaf 0x17a2e45a835)) (.fork (.fork (leaf 0xe214427811) (leaf 0x14c868)) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x128e4a276)) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1ec3986b) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x10de14426)) (leaf 0x1b633c658c3)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x2bf)) (leaf 0xf61cc1d833))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x143856)) (leaf 0x1ce38c63867)) (.fork (leaf 0x1b62ec4d88b) (leaf 0xdc5b1360))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 15 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 46 5 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 23 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 56 7 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 38 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 34 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 26 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(start h 7 (by decide))⟩,(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0xee5d53a8)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x14a8e4)) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x12163b272)) (leaf 0x1ba35462855)) (.fork (leaf 0x1ea1d432835) (leaf 0xb6565234)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x10960b264)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1857032aa)) (leaf 0x7a0d40e815))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x13be70280)) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xd5da4246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0xfcdf23e2)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x16bed029c)) (leaf 0x87))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x130e5a27a)) (leaf 0x1f636c6989b)) (.fork (leaf 0x13224444809) (leaf 0xc6d8623e)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x113e2026a)) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1b43284d) (leaf 0x1da3345688d))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x149e8c516)) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1c22844f821) (leaf 0xe2dbe24e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(prev h 17 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(inc h 32 3 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 25 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 39 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(prev h 21 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 53 5 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 36 6 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 28 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 43 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xeadce252)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xd613c25843) (leaf 0x157ea8290)) (leaf 0x1de3ac738cf))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1388c0)) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1d439835) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x105603262)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x17def42a6)) (leaf 0x12222408809))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x140850)) (leaf 0x1d6394718c3)) (.fork (leaf 0x16224446889) (leaf 0xd1d9c336))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x12e8ac)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xe615429843) (leaf 0x14d86a)) (leaf 0x110a1f))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x12ce52278)) (leaf 0x1b235c64859)) (.fork (leaf 0x2022043c841) (leaf 0xc357f23c)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x110e1a268)) (leaf 0x1ba3346288d)) (.fork (leaf 0x1d61bc3582b) (leaf 0x20238440861))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x144858)) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0xdf5b736c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 16 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 47 7 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 24 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 52 0 (by decide))⟩,(conC h 7 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 35 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(inc h 27 5 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0xf25dd256)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x14b866)) (leaf 0x1fe3dc738d7))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x125643274)) (leaf 0x1b235c63897)) (.fork (leaf 0x1ee1dc33837) (leaf 0xba56d236)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x133836)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x18c7112ae)) (leaf 0xea1941a825))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x142854)) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1b22844c889) (leaf 0xd95ab248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xffdf825e)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x150870)) (leaf 0x6704e))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x133e604be)) (leaf 0x1ba36c6685d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x13683c)) (leaf 0x1a233c64851)) (.fork (leaf 0xde1ac2782f) (leaf 0x1ee39c5b8a7))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x1468dc)) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x128820))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 18 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 33 4 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 22 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 55 0 (by decide))⟩,(filled h 38 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(prev h 37 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xe6dc638a)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xa212422809) (leaf 0x1478de)) (leaf 0x1da3ac728ad))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x11862926c)) (leaf 0x1e2344668c9)) (.fork (leaf 0xea1cc31833) (leaf 0x1f63ac6d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1025fd260)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x176ee62a2)) (leaf 0x2102202402803004))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x13f8ce)) (leaf 0x1be36c6b85f)) (.fork (leaf 0x19e27c4888f) (leaf 0xcd593242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0xf55e3258)) (leaf 0x1ea2f45a8b3)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1626bd296)) (leaf 0x2023e47b8f5))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x13b8c6)) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021e42c839) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x10d613424)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x2bb)) (leaf 0xea1cc1a833))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x142e7e284)) (leaf 0x1d239c53867)) (.fork (leaf 0x1b627c4d81b) (leaf 0xdbdb035e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 15 5 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 29 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 23 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 56 6 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 19 6 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 50 7 (by decide))⟩,(up h 124 [123, 122, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(prev h 26 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(start h 5 (by decide))⟩,(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 41 7 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0xeddd4254)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x15b6af292)) (leaf 0x1ea3cc72875))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x139842)) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xea1942a835) (leaf 0xb5563234)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1328b4)) (leaf 0x38c398670c818e30843046)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x15587a)) (leaf 0xbe13c0f80f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x13b66f280)) (leaf 0x1e63ac71863)) (.fork (leaf 0x16e27c4c897) (leaf 0xd4da2246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0xfc5f13e0)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x14e86c)) (leaf 0x85))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x12fe5827a)) (leaf 0x1f63746d8d3)) (.fork (leaf 0x18624c41803) (leaf 0x11f88e)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1358ba)) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21b43284d) (leaf 0x2023f44087d))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x14968b514)) (leaf 0x1d239c64869)) (.fork (leaf 0x14227c48821) (leaf 0x12789e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 17 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 48 7 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 39 6 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(prev h 21 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 53 0 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(inc h 36 4 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 43 6 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xe9dcc252)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xd613425843) (leaf 0x156ea6290)) (leaf 0x1e23bc758cf))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x11c63126e)) (leaf 0x1b635469893)) (.fork (leaf 0xf21d439835) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x131832)) (leaf 0x1ca35462845)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x153876)) (leaf 0x14620c11803))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x13866927e)) (leaf 0x1d639c728e3)) (.fork (leaf 0x1a224447889) (leaf 0xd159b244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0xf95eb25a)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x165ec4298)) (leaf 0x1f63ac6d87b))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x12be50278)) (leaf 0x1c23646b859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x110619268)) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d21a432829) (leaf 0x1a233c2884f))) (.fork (.fork (.fork (leaf 0x1021041c831) (leaf 0x146685286)) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xdedb624c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 16 4 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 47 5 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 30 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 38 7 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 20 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 51 7 (by decide))⟩,(up h 125 [117, 109, 61] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 35 3 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 27 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 42 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xf15db256)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x15eeb6294)) (leaf 0x1ee3cc738d7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x13a8c4)) (leaf 0x1b235c698c7)) (.fork (leaf 0x1ee1dc39867) (leaf 0xb956b236)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x10ae0e264)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1578fe)) (leaf 0x14227c1081f))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x13ee76282)) (leaf 0x1d239c718c7)) (.fork (leaf 0x1b22644b889) (leaf 0xd85a9248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xff5f725e)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x16fed829e)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x13365f4bc)) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x13623445883) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x11562326a)) (leaf 0x1c2344678c9)) (.fork (leaf 0xde1ac3384f) (leaf 0x1da394568a5))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x14d693524)) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0xe45c124e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 18 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 49 7 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 25 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 40 6 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 54 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 37 4 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 28 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 44 7 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xe7dc838e)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1546a128e)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x11a62d26e)) (leaf 0x1a233448851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1f63cc6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1035ff260)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0xe619431843) (leaf 0x152874)) (leaf 0x3f07c0f01c030040))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x13766727e)) (leaf 0x1be35c4f85f)) (.fork (leaf 0x11018f) (leaf 0xcf597242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xf75e725a)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x164ec2298)) (leaf 0x1fe3ec758db))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x129e4c276)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1ec3983b) (leaf 0xc05792f0)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x10e615428)) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d21a433865) (leaf 0x20230440841))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x145683286)) (leaf 0x1de39c63867)) (.fork (leaf 0x13e26c4b88f) (leaf 0xdcdb2362))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 15 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 46 7 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 30 3 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 23 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 57 0 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 38 5 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 8 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 20 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 51 5 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 34 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 26 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 42 5 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x12b826)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x15deb4294)) (leaf 0x1fa3d46a8b5))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x12263d272)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21dc39837) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x109e0c264)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1568fc)) (leaf 0x13e25c0f817))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x141852)) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ae27c4b893) (leaf 0xd65a5348))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x12f8ae)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x10c159) (leaf 0x16ced229c)) (leaf 0x4f01e))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x13e84c)) (leaf 0x1c23746d8d5)) (.fork (leaf 0x15226444809) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x11462126a)) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1da1b43284d) (leaf 0x17e2dc4f897))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x14be9028a)) (leaf 0x1f23a4728a9)) (.fork (leaf 0x15a2a4528a3) (leaf 0xe35bf24e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 49 5 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 32 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 25 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(bitC h 43 0 5 (by decide)),(inc h 53 7 (by decide))⟩,(filled h 14 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 28 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 44 4 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x12a824)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1498e2)) (leaf 0x2023c4748d1))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x11e635270)) (leaf 0x1b635c69853)) (.fork (leaf 0xea1cc32835) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x105e04406)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x154878)) (leaf 0x15222414809))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x13a66d280)) (leaf 0x1e63ac738e3)) (.fork (leaf 0x16228448889) (leaf 0xd2d9e33a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xfb5ef25c)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x168eca29a)) (leaf 0x2023f460881))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x12de54278)) (leaf 0x1f23646b859)) (.fork (leaf 0x12622c41803) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x11161b268)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21b43584d) (leaf 0xee1cc33863))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x148689288)) (leaf 0x1d239c728a9)) (.fork (leaf 0x1c22844f899) (leaf 0xe05b924c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 31 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 24 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 39 4 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 21 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 52 6 (by decide))⟩,(up h 128 [126, 96, 64] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 35 7 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 27 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 43 4 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x12c8a8)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x160eba296)) (leaf 0x1ee39c6b8b7))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x125e44274)) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x104177) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x10c611266)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x2b3)) (leaf 0x620bc1682b))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x14167b284)) (leaf 0x1de3a473867)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12581a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1005f93f0)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x172ede2a0)) (leaf 0x6d05a))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1346614c0)) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x19a2b44688b) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x116e2626c)) (leaf 0x1c234467851)) (.fork (leaf 0xde19c2782f) (leaf 0x1da394668c5))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x14fe9828c)) (leaf 0x1f63ac5586b)) (.fork (leaf 0x16e2a4538a3) (leaf 0xe5dc4250))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 50 4 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 33 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 26 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(start h 1 (by decide))⟩,(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 41 4 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 22 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 55 5 (by decide))⟩,(filled h 44 (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 37 6 (by decide))⟩,(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 29 3 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 45 5 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xe6dc6250)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xd212423809) (leaf 0x14785e)) (leaf 0x1da3ac728cd))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x117e2826c)) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1ee39c6b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x101dfc260)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1518f2)) (leaf 0x79072))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x13f84e)) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13e2444788b) (leaf 0x121892))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xf4de2258)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x161ebc576)) (leaf 0x1ee35c5b877))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x13b846)) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1021e434839) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x10d613266)) (leaf 0x1d636c668cb)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x2b9)) (leaf 0x7a0ec1a833))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x14267d4f8)) (leaf 0x1d239c63867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0xdbdb024a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 15 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 29 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 23 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 56 1 (by decide))⟩,(filled h 56 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 19 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 50 6 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(inc h 26 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(start h 4 (by decide))⟩,(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 41 6 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xed5d3254)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x15aeae292)) (leaf 0x1ea3cc728b5))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x11fe38270)) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1ea1d439835) (leaf 0xb4d62234)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x107607262)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x181efc2a8)) (leaf 0xda1341680d))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x13ae6e4da)) (leaf 0x1d639c71863)) (.fork (leaf 0x1aa2d44c895) (leaf 0xd45a1246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0xfbdf03de)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1696cb594)) (leaf 0x5))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x12f65727a)) (leaf 0x1b23544c859)) (.fork (leaf 0x14624c41803) (leaf 0x11f80e)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x111e1c436)) (leaf 0x1a233c6388f)) (.fork (leaf 0xda1ac2682d) (leaf 0x2023e440879))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0x14968b288)) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1c22844f891) (leaf 0x12781e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 17 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 48 6 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 31 7 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 24 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 39 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(prev h 21 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 52 7 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 36 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 27 7 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 43 6 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xe95cb252)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1566a5290)) (leaf 0x1e23bc758e7))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x11be3026e)) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21d439865) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x103e003fe)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x17aeee2a4)) (leaf 0x12620c09803))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x137e684ce)) (leaf 0x2023846c8a1)) (.fork (leaf 0x16224447889) (leaf 0xd0d9a244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xf8dea25a)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xe214426811) (leaf 0x1656c3584)) (leaf 0x1f63ac6d8bb))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x13c8c8)) (leaf 0x1b235c6a859)) (.fork (leaf 0x104a07) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x10fe18268)) (leaf 0x1d636c658c3)) (.fork (leaf 0x1d21a432849) (leaf 0xa213c2684b))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x145e84506)) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12689c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 16 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 47 4 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 30 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 23 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 38 6 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 20 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 51 6 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 27 3 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(prev h 42 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xf0dda256)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x15e6b5568)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x13a844)) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xee1cc33837) (leaf 0xb8d6a236)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x10a60d418)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x15787e)) (leaf 0x13e26c0f81b))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x13e675282)) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xd7da8248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xfedf63ea)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x16f6d729e)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x13365f27c)) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x11e23445883) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x114e22442)) (leaf 0x1a233c66851)) (.fork (leaf 0xe21bc3382f) (leaf 0x1f636c5d89b))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x14d69328a)) (leaf 0x1d239454869)) (.fork (leaf 0x16a2b4548a5) (leaf 0xe3dc037e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 18 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 49 6 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(prev h 25 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 40 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(prev h 22 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 54 5 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 37 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(prev h 28 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 44 7 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xe7dc8250)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xd214424809) (leaf 0x153ea028e)) (leaf 0x1da3ac6686d))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1378be)) (leaf 0x1e234466891)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1be36c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x102dfe3fa)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1776e75cc)) (leaf 0x640a813024043084))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x136e664ca)) (leaf 0x1be35c6785f)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0xced96242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x12d8aa)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x14c8e8)) (leaf 0x1fa3ec758db))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x12964b276)) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1ec3983b) (leaf 0xbfd782ee)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x10e615266)) (leaf 0x1d633c658c3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x63e)) (leaf 0x1722dc1c837))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x144e82286)) (leaf 0x1de39c638a7)) (.fork (leaf 0x14227c4d897) (leaf 0xdcdb224a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 15 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 46 6 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(prev h 23 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 56 7 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 38 4 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 34 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 26 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(finish h)⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 42 4 (by decide))⟩,(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xeedd63aa)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x15d6b3294)) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x121e3c272)) (leaf 0x1ea3746a855)) (.fork (leaf 0xf21dc39867) (leaf 0xb6d66234)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x10960b414)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x15687c)) (leaf 0xba1540e815))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x13be704de)) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x16e27c4b893) (leaf 0xd5da4346))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x12f82e)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0x16c6d129c)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x13165b27a)) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19224444809) (leaf 0xc758723e)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x113e2043e)) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xda1942682d) (leaf 0x1be33c4f88f))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x14585a)) (leaf 0x1e23a472869)) (.fork (leaf 0x388590aa14c29051822) (leaf 0xe2dbe37a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 17 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 49 4 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 32 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(prev h 25 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 39 7 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(inc h 53 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 36 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 28 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xeb5cf252)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x149862)) (leaf 0x1de3ac7386f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x11de34270)) (leaf 0x1b635c69893)) (.fork (leaf 0xea1cc32855) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x105e04262)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x17e6f52a6)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1408d0)) (leaf 0x1d6394718a3)) (.fork (leaf 0x1a224446889) (leaf 0xd259d338))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xfadee25c)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xe615429813) (leaf 0x1686c929a)) (leaf 0x2023f47d8bd))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x12d653278)) (leaf 0x1f23646b899)) (.fork (leaf 0x20220430841) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0x103125) (leaf 0x110e1a432)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xea1cc32863))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0x1448d8)) (leaf 0x1d239c728c9)) (.fork (leaf 0x1822844f899) (leaf 0xdfdb824c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 16 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 31 3 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 24 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 21 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 52 5 (by decide))⟩,(up h 126 [125, 128, 94] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 35 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 1 (by decide)),(prev h 27 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x12c828)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x14b8e6)) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x125643484)) (leaf 0x1ee3646b897)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1338b6)) (leaf 0x1b633c668cb)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x18ff1862e)) (leaf 0x7e0dc17827))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1428d4)) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b22e44c889) (leaf 0xd9dac248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xffdf83ee)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1508f0)) (leaf 0x6a054))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x13466127c)) (leaf 0x1ba3546685d)) (.fork (leaf 0x15a2444688b) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1368bc)) (leaf 0x1c234467891)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1722dc5a8b3))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x14f69728c)) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1ca2b452825) (leaf 0x1288a0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 33 4 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 22 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 55 1 (by decide))⟩,(filled h 41 (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 37 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 45 4 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xe75c7250)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xb212422809) (leaf 0x152e9e28e)) (leaf 0x1fa3b4758ad))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x118e2a26c)) (leaf 0x1a233464851)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1b235c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1025fd3f8)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0xce19431843) (leaf 0x176ee65ca)) (leaf 0x610a212422843084))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x13666527e)) (leaf 0x1be36c6789f)) (.fork (leaf 0x19e27c4788b) (leaf 0xcdd94242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xf5de4258)) (leaf 0x17a2d459835)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1626bd578)) (leaf 0x2023e47a8d9))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x128649276)) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x10de14266)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x2bd)) (leaf 0xee1cc1b833))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x142e7e4fa)) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b62ec4d893) (leaf 0xdc5b124a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 15 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 46 4 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 29 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 23 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 56 6 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 38 3 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 19 7 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 50 7 (by decide))⟩,(up h 124 [122, 128, 108] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 34 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 26 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(start h 6 (by decide))⟩,(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 41 7 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0xee5d5254)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x14a864)) (leaf 0x1ea3cc6a875))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1398c2)) (leaf 0x1ba3646a855)) (.fork (leaf 0x1ea1d432855) (leaf 0xb5d64234)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x108e0a264)) (leaf 0x1101c7)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x184f022aa)) (leaf 0xde13c1780f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x13b66f4dc)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ae27c4c897) (leaf 0xd55a3246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0xfcdf225c)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x14e8ec)) (leaf 0x7))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x13065927a)) (leaf 0x1f63746d89b)) (.fork (leaf 0x18628c41803) (leaf 0xc658523e)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x11361f26a)) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21b42682d) (leaf 0x2023fc4087f))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x149e8c288)) (leaf 0x1d239c54869)) (.fork (leaf 0x1822844f821) (leaf 0xe25bd24e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 17 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 25 3 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 39 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(inc h 21 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 53 1 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 36 5 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(inc h 28 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 43 7 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xea5cd252)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1576a7290)) (leaf 0x1fe3bc758e7))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x138840)) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1d439865) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1318b2)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1538f6)) (leaf 0x18620c21803))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1386694d0)) (leaf 0x1ce394718c3)) (.fork (leaf 0x14224446889) (leaf 0xd1d9c244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x12e82c)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x165ec4586)) (leaf 0x1f636c5d87b))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x12c651278)) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021fc3b85f) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x110619430)) (leaf 0x1d636c6584b)) (.fork (leaf 0x1d61ec3786b) (leaf 0xea1cc2a853))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x146685508)) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0xdf5b724c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 16 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 47 6 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 38 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 51 7 (by decide))⟩,(up h 125 [109, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 35 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(prev h 27 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 42 7 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xf1ddc256)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x15eeb656a)) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x124e42274)) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1ee1dc39837) (leaf 0xb9d6c236)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x10ae0e41a)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x18bf102ae)) (leaf 0x15a29416825))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x13f677282)) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1722644a889) (leaf 0xd8daa248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xff5f73ec)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1706d929e)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x133e6027c)) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15623c45883) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x115623444)) (leaf 0x1e2344678c9)) (.fork (leaf 0xde1ac3382f) (leaf 0x1ea3945a8a5))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x14685c)) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0xe45c1380))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 18 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 49 7 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 33 3 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(prev h 25 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 40 7 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(prev h 22 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 54 7 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 37 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 28 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x129822)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x9e13425843) (leaf 0x148860)) (leaf 0x1da3946686d))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x11ae2e26e)) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1d239c728e3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1035ff3fc)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0xe619431823) (leaf 0x1528f4)) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1376674cc)) (leaf 0x2023846e8d9)) (.fork (leaf 0x12223c46889) (leaf 0x122814))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0xf7de825a)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x164ec2582)) (leaf 0x1f63cc758db))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x12a64d276)) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61cc3583b) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x134838)) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d21a433849) (leaf 0xda19426845))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x145683504)) (leaf 0x1ce31c53867)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0xdd5b324a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 30 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(prev h 23 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 57 1 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 38 5 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 20 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 51 5 (by decide))⟩,(up h 125 [121, 117, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 34 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 42 5 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x12b8a6)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x15deb4566)) (leaf 0x1ea3946a8b5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x122e3e272)) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1dc39867) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x109e0c416)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1887092ac)) (leaf 0x7a0ec0e81b))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x1418d2)) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x124818))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xfe5f525e)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x14f86e)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x13e8cc)) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19226444809) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x114621440)) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1b42682d) (leaf 0x1be35c4f897))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x14c69128a)) (leaf 0x1f23a472869)) (.fork (leaf 0x16a2b4528a3) (leaf 0xe35bf37c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 49 5 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 32 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 25 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 22 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 54 0 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 28 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 44 5 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x12a8a4)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x159eac292)) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x11ee36270)) (leaf 0x1aa34c62855)) (.fork (leaf 0x1ea1d439865) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x106605262)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1548f8)) (leaf 0x19222424809))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x13a66d4d8)) (leaf 0x1d639c718c3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x123816))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xfb5ef3dc)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x168eca592)) (leaf 0x2023e478881))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x13d84a)) (leaf 0x1b235c4c859)) (.fork (leaf 0x14622c41803) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x11161b434)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xda1ac3284d) (leaf 0xf61cc35863))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0x148e8a288)) (leaf 0x1d239c72869)) (.fork (leaf 0x14227c4c821) (leaf 0xe05b9370))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 48 4 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 31 5 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 24 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 39 4 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 21 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 52 6 (by decide))⟩,(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 27 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 43 5 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xf3de0258)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1616bb296)) (leaf 0x1ee39c6b877))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x126645274)) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1021e43b859) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x10ce12266)) (leaf 0x1b6334658c3)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x2b5)) (leaf 0x7e0ec1782b))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x141e7c284)) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1b627c4d893) (leaf 0x12589a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x130830)) (leaf 0x2023045e8a1)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1736df2a0)) (leaf 0x72064))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x134e6227c)) (leaf 0x10f1dd)) (.fork (leaf 0x19a2b44888d) (leaf 0xcbd9031e)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x11762726c)) (leaf 0x1e234467851)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1ea3946a8c5))) (.fork (.fork (.fork (leaf 0x18e19c27847) (leaf 0x15069928c)) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ce2dc548a7) (leaf 0xe65c5250))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 19 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 50 5 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 33 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 26 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(start h 2 (by decide))⟩,(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 41 5 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 55 6 (by decide))⟩,(filled h 49 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 37 7 (by decide))⟩,(bitC h 45 1 1 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 29 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 45 6 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc3a63dc1a10ce931e611a867898ef2f441a34c7581ae0fec33f4c7380ca0ecc3394c718cea072c0d54c6f86161a0a604c67307663022636c213041e2eca635c67f05560acc58a82c9176d312610b8c48972314f45c8854298d3038c15b4c678cd606d402c809898cb10ac2188c4a98c719d40da8155034d31865df83ef082a0faa62fc14b0355317624e853c98b706ac36481a498b31514381854298af04c43384c5588e211cc3474c5389e213bc5dc4c5186660c1a627c3370c8619ca625c54d189531362b9856d0d1d312e2a88bb8989308545d94c4786660cd42284c45815e02c45db4c4384b609645d94c41847609045db4c3f95762b2a5fdcbfb126130f65fd892e98772fec4964c3997f624aa61bcbfb12512fd65fa8846986b2fd44224c3397ea210a618cbf5108130be5fa883e97cf2f9c41c4c2d97ce20da615cbe7106930a65f38832984f2f9c4184bd997b2206a612cbd91031308e5ec881698432f6440a4c1f97b2204a60ecbe50f71306e5f287b698332f943da4c1797ca1eca60acbf10f2d2fae5f5878698272fac3c24bed97da1de25f0cbed0eed2fde3b48bf717c21d6a608cbf70ead303e33484a4981b19a41c54c0b8cc60362604c66700cd301e2ba867c980b07d424a867e9807127c2e84c0187c20f8c3474bff815619b25fec943094625125fdc9251782249a5eec45708b2116c22e8bb90a12142c3474bd7825a19c2577c67704462bbc1154bd9901e2efc4084be7905a20bc5f1c67101ca039c33984030d012f7e40e86b7103d2f6e424884b17d304343384bf590762f1c41e4bef8fc6028c3f24bf997f21fd43f187e517de2fe45f98be50fea2fd43d487b90f962fe43fb87d30fb92fbe3de86b30f7d2fd63f287e30f3e1ab43d04bf997f22fd45f287bb17e61eb45f7879d17d61e345f48bdb17be2f8c5f38bd917ae2b24563871c97af2f5c3954bd997b21ce25f3cbe70e852f8e5f1875097bf2f7c3b04bdb97b61dc25f4cbe90efd2fd65f28bf317e22fac5f687cf0fa21ef43df87b90f521eac3cf87a10f321e1c3bc8bf517c22f743ac875b0eaa1d245b0874697eb1da43b18765014e2fd25fcc7d30fc12fde5fb874517761d1a5fbcbdd0e912fd61e6866c97cb1ebc5e287b097e72fc45f7879a97e32fc45f98be517c22f743b5876d0eca1d643ad87550e922d7c3a34bf397da1dea5f8cbeb0f112fbe5f78bed17d21df25f7cbeb0f152fb63b98bc30ee92fae3c08bbd0f052fa65ed8be50edd2f6e5ef8bdb0ebd2f7e5f18bdf0e9d2f8e5f38be30e812f9e5f38be9158e2b1438d4be997ae1ca25f3cbd90e6d2f965ed8be10eb92f6e5ef8bdb0e992f7e5f18bdf0e7d2f8e5f18be5158a2b0c38c4be597ae1c9a5f1cbd90e692f865ed8bdd0e952f6e5ef8bdb0e792f7e5ef8be115862b0438b4be197ae1c925efcbd90e652f765ed873b17ba2f7c55f8abd0e252f7e5eb872097bb2f643974bdb97b62f745608abf0e292f765eb872297b71cc45ecc6670e592f5e331871e97ab0024373800a97a70024372800a97a30024371800a979f0024370800a979b002436c800a97970024366800a9793001434f8006978f001434e8006978b001434d80069787001434c80069783000434b8002977f000434a8002977b00043498002977700043488002977319a4332868a976f199c3318688976b199433486869767198c33386849763002c3308008975f002c32f8008975b002c32e80089757196c0054ba98c8e002a5d3c64500152e9630e800a9747164c0054ba18b22002a5cfc58f00152e7625b8006973712d40034b998966001a5cbc4b1000d2e562578006972712b40034b918956001a5c7c4a9000d2e362408002971711fc0054b898822001a5c3c40f000d2e1620680069707102c0034b818812001a5bfc407000d2df6202800696f70eec0034b798772001a5bbc3b7000d2dd61da800696e70e740034b718736001a5b7c399000d2db61cb800696d70e540034b698726001a5b3c391000d2d961c7800696c70ddc0014b6186ea000a5afc37300052d76003837100092d6e003836f00092d66003836d00092d5e003836b00092d56003836900092d4e001836700012d46001836500012d3e001836300012d36001836100012d2e001835f00012d26001835d00012d1e004835b00152d16004835900152d0e1ab800896830d140044b3f8686002259ec34100112cee19f800896730a040044b3784fe002259ac20b00092cce10480049663081c0024b2f840a0012596c20300092cae10080049653078c0004b2783c20002592c1df00012c8e0ee80009643076c0004b1f83b2000258ec1d700012c6e0ea8008963303cc0024b1781e2001258ac0ef00092c4e0768004962303ac0024b0f81d20012586c0c500012c2e0618000961303040004b0780f20012582c07700092c0e03a8004960301cc0024aff80e2001257ec06f00092bee036800495f301ac0024af780aa000257ac05300012bce028800095e301340024aef80960012576c04900092bae023800495d300a40004ae7804e0002572c02500012b8e0028023000d2b860028021000d2b7e002801f000d2b76002801d000d2b6e002801b000d2b660028019000d2b5e000801700052b56000801500052b4e000801300052b46000801100052b3e000800f00052b36000800d0005) (ReplayFast.packedGroup 6 0xef26eac52f0cf5374e5e081e49ba3137c33b4dcf89d619e26e6c2ab0cfd372e5df80c69b93097c33d4dc784c219ea6e2c2630cf5370e5e384129b83024c3354dbf812a19aa6dec0970cd536ee04d866a9b73088c33b4db7977600aa6dac1330ce136ce11086769b6315ac33e4daf979208326d6c2b30cfd36ae156867e9b530ac433f4da785721a026d2c2c10d01368e15f86809b430af43404d9f979e0c0a6cec12f0ce1366e091866e9b33047c3374d979786013a6cac11b0cdd364e090866e9b232efc1f54d8f82fe19ca6c6c1810ce5362e11786789b1308ac33b4d87845219da6c2c2250ced360e2d6867e9b0316bc33f4d7f884a19ba6bec4270cdd35ee210866e9af316c433f4d7789b619da6bac2370cf135ce11686789ae3169c33f4d6f815219b26b6c3090d0535ae0d386749ad306a433a4c5b98b619d26b3c3d50cd935965de839e9ac70f3c3364d6187ae19b26afc3d10cd934961e9866c97d700e401b8677070219ba611cc2317d6200c40287fb0ff21f4c33580b70cda1f8c3f487d71a4a1ef43df8d53878a19f25f5cbeb0fc6354c33587d30fae34943de807f0f7d35764ec8ccd13b5356e08e866e9ab3086410d8bb29aaf10dc6254d239a461d9a5f5cbeb0fd9323e6478a929aab323c5484d5397d61fba5fecbfd0f25345e68b87a29aa319dc0198af10449353e26e86769a9b05c435c81749a9729bc30d8a709a93034458c81729a8f2664121899a9a8b233c22f88d09a8727642a989da9a83160c3364b2f8cee088c59782249a7f242c5fb89089a7b237446f88cf11a2230c36588ba9a772664279899a9a73112c3394d37844e19da69ac67704561a841134cf199e20e243364d33826a19c2698c54f0a961a3a628cc510d0534be33f81ef05920aba696c66b013a1a8404c4d2b85f203e416d4d29898e0df426d4d27882a106c5da4bf797ee349c0e886709a4f11e43364bf78cea07240e7867308fa19b25f7c675036e32e25f2c675036e068c5f9c16302c22eca650cca10d052fc60818cb897f3099c2a9867a983708cc33c4c1d85761a025eccbbb06f131d606a8c750cdd2f9e33b84bd0c06137a5fac67307fe11642274bdf933209344cd4d219a422f7c5fa8be7184a20ac5ec8c1d18362fe45f88bf317ca202c3fc880d0f7a1f4c5f787bd0ff21e3c043866a97df1e5c3d58bef0f7e1ef43fd87f90f3e1e8405083cb0cd92fbe3dc87a70f6e1f343ee8bef0fe1306e60d87c70fa61f6a60ec7d3183a1f743f98bf910192f7e5ed88549a4321a44338d2110ae2f7c42c4d21984a209c6168c3517db2f6c4294c25984a2fb45f587f31a4230743ef4bed90122fac3f687e30fca201c3fd86b50ff12fae69087d30fb5349660c87c29a43306460d87c8983330646908d2517d62fb46918bf69a4b2ff43ca4d219a2e1e92691cd231a4219b43b183890ec9348e33c86710eca01143b14d218ec633c43b24bcb922e2f2c48c4d1f92a22f244a94c158cfa257c26b896099ef19f45028585140534066808cf70cfe299c3078a649a0319dc6808cf70cfe29943088a669a0319bc53282f114cd33de5328cdb14cd323e6478a8f19ee2a32647c67f191e2a3c6808a8c991f323c3414d1d95562f4c5564bd595662f5455a4c1d98361f3460e8d1717e61ea260dcc1b1a3a2ff460a4d1d9a2e1e9a5fec78f0cd6018c3c84bdb90922f6c33a841d1095346e68d894512862ff40ff86809a3719e44a184a1128934660be86729a2f1e7c63987a09a2b2ee4689cbc5176d344622d845918a5343633c84e709d60e146868bb909ee1a3a5c9c67909d613a45c983851771343627a8d0c9a1f185430085fe9a1b13ec5dc4d0b8c0a17fa684c25509e619da683c67f0b5a1bfc2d74d058a5a19ea681c257049e2eda680c31f19ff33dc33f4cfd861a1a0a67dc5990b362ed267cc4230cdd2fa65f484190ce933de31283230d052bbe33b822b15de19fc15982ab166a2c545db4cf5893e151a679c4cb09a22ed2678c0430ce133be16482cb176d33b60408083176533ae14f829d176533a633c8233046e1a942c6866c967f141c2868bb896832f245a08b3f0419339e2d4867e99cb061c5db4ce39492177c5254ce18ac2158c5dc4cdf8cfa1bcc2b54cdd82de1aa40b94cdb85da182c33b4cd98cea072c66bc0f718b533564dc85271375334e21a84310d1d334621984390d1d333e25f8bb4991f2a345478c8f0c4e19ea666c55f0ab22ee2665c6bb026533262d0859f1769331e1188678998b221444d4cc3919e062c4684cc18dd60f6265fc5470dde150265ec5310cf532ee2a386f10a892e3624d8b8d0a8932e60d18674996f19b40e580ac996b29e45e78a7a991319d40e28c88996712ec2b54cb19492292c2f285e7177132be2c18c5898e731cc1d8866c995b26dc4e24bcd941e2f345084ca79532329a655c6d7061d32a622a8672991b32345514ca7991a2a82652c5d90bae1a3a651c2851925328618886c5060d327e33a81a50d8631ea64ec1f7092619fa645cc8b0cdd326e33c82f5046532661fa8bb8992f19e417c8232992b0c840a6830c99271a0c1998c7c992329241668a4a991f2a341938a8e991b2a745e88a9e99172df45bf841e991319d40af8c7a990f04dc3384c8589461a02641cb79177131f6341814d18f932065cb8bb898ff069433a4c7d863a)) (q (ReplayFast.packedGroup 6 0x37bc5c08d389d930bfc3384ec782a2054c5d94ec58d0228ec6488e49148229447534ec39266327449a4e6593ee39944fc4bab9266301449a4ea5858e3a926c8c3ed1b213afe22b8ebe9d1319cc22c8e8897172e2c5d5868e9d831fec3fc80b901762eda6cfc1451b3d3afe22e868e9d7b270475dc9d113c53ae64998e8d12693ade0858c7a96cb07f46e94b6d96da2d946af4eb58cf2125c2a38b9b1b9d3ace625854296df35ec5b78d7c9d631804303868e9d5f28c4756ca4114a13aae24f86191b9d2fe65fc8bb69d5329bc17f8a709d4f388467b8c8d1c4630d46538c3e99b3336433a4ea5858a1a3266cc1b719b13a8e24d84870b32379a750c45b17713a7e337860907f2121c6938d7e9d3b22b44614e9b8c12353a641c66d075e150c5c88c831acd2f9e22d8dee98a719dc6298bb909162f9a74cc3a30a652e166738b851af12dc62478d7716e2374274bc68302aa3a561908d6c9d270eb46b24cff865233fa748c4ff09fa1a3a747c67f1ce239e273ace750ce53a3660281f30cf53a2e33b82e3006a36e2744c3ff1be53a1e05f80bd0d193a160e281ac9d070e942308dec9d030df45ec4e7f8b4a1a0c14d85a30d0139f60658e7b81c2372a6c2cd850d9e361a73cc67f1af2360424583f717712e666c08b9919cd39de2b78577194939d61d2845b1ce732a437c8dee9ce3176c2ee8bb8999719c46658c569cdf1a0c190815b19f9325664a86829cdb0a6414b8bb29b2b19bc17580d31b2a1af46ad4e6b8cee07c4734c2eb1b71399e33781bb0196356a732c2790af619ea731c49b1bcd3986730857504ea19ea730c5790ced301660284910ced397e28382430ced39765158a3c97fb287c4fd8bfc9cb727744f64e59937a273a72bc9bd139539564ce89b09ca725cc4c44d1f92e6263a5e5cbcb1a3d385e46a88e89c3f23544774e159c2a22fa61cc8a9117d30de45488c4983f307c44d4bdb97b621da619c85d10ed38765ed88709a3721744384d3f982a34fc4cf4c15982a346c4c54c15982a38746198c371275305660a89749c3b387461c8e1f1201387670d8e1d11d5386e70c8e1b11ad386670a8e191181385670a8e171155385660f8e151139307e6138c1f110d309e5ed8c2710e52f6e6178bdb10bd39465de808100b6057402b4d1584ae13e4280824f1a29323e32c84a69a3b19641c64d0183a601a268bc353067930b661687e91a2e34044004c2f985a30bc68e87ea996b32d46474e25996a3892710ce211c49393e5238a569c9b291452b4e4b948e2952724ca4514a9391e5128a369c8b289451a4e4393e62f82720c9d713d138fe4ea89e89c7b275c4f34e3b93aa279a71cc9b7138d38de4ca89a89c6b265c4d44e33932e26aa718cc2112fd2fee47a8bfa9c5f23dc5fd4e2d919a2382715c8cb11c1309646688e29847228c45a4d219a42224a60ccd21112130b66168c190f8930b63e087d8987f2a9461f4c35954a2aa2714ce2910f52fb671488789a4338a4690887c986330c44304e299c522fb461a8c2d184630944144e2998622192713cc3110c530fe5538c3e991b2a6c6464c8f9516323a712ca89191d35565438d549c472a146aa4cb594c632d2710ca611969348e52f8d2299ef29746914c1194b630425f0ca0117c1304e4ff8c12979b27f45e68cf714112f365e68a149a7f261c68dcc1512e130864a08c20985324fc6144c2b927a30aa68fc9391865305661b8c151a3e24dc68d89469a3f347c4aa4c15982a258a5fdc90717f530f64828c3c9877240c61d4bcb91fe30e261bce1f186e2f2c47e8d3f12192f2e5e5891a9c3f239c70ec8d31c3722f470cc8a71c2f226470ac883183f21bc613cbdb10b530be3ff8d1697b734045ed8c2f184e20843fe8c1e97b72f6c4264d018fce34763e087d4982f1d5460b4bd58ea6305a61fcc3f17aa34745584bd597aa2ae261fcc3f1a0234745574d0197aa2ada65accb514ee34045364cb5996a2a02691cd2314ea34045354d23996a29fa608cc1114e634045344c11996a29f25f0cbe119ee28325f0cbcd1431304e6098cf71415304e5e68a1697fb2ff467b8a0697fb2f345094c2198422ff468d894e97fb347c4ae4c21982a25aa614cc291842346c4a64c219a3e256a614cc1512d130ae6158c291a36252a614cd1f12b130ae60a8966986730cc6158d1b129130ae68f8956986730544b24bfb97f630cc69f891498672f2c4914c3d987a30cc69f891298672f2c4904c3b987630cc69f891098672f2c48f4c39987230cc69f890e98672f2c48e4c31986230cc6118825185530c65ed88509a2f345c6188c291842208a68bcbdb109d305e60b8d1717fa304c5f08c111a45384e4fc89f71c2627dc13a89f89c27301c33d4e118b1a19b413e858b0cf1383e199833719ea1a02706cbbd00b2015a705cbbf051203340634e098cde18141fd84269c0f2f040f5828703c938165df810501c2031a701c6010c2617fa62fc675036a317a700c67519721afc0d34dff8d060c44364830a9bfb2f1403d4dfb861e1a0a6fcc3070d0537de18886829beb0adc3404df388a619ca6f8c44f0ce537be22886729bdb11343394deb885219ba6f4c25d0cf5379e5e084829bcb2f3c30f4de38b5619fa6f0c5d50d01377e2e9868097a32f443244ddd979212e26edc4e70cf12f4e5e983549bb302643354dd7978a) (q (ReplayFast.packedGroup 6 0x316a784cf090ce53e7626a84d317693e6e17482e50d193e663418ceb1ad93e5e14886809f2b123c33b4f678cfa135c6248f671b61304e4f88c129f2739fc2ce8d6c9b6f00fc6db4f9185de2f4a6e9ce6d1ba53df65a68511093a3df26ffc63d1bfe1a027c7c155036a05c26ddcdbb0d5e37027c6c28d051e2eca7b9cf730cfd37fe32186371bfe0a143414b9d969e2d2c21d8b9c9aa7354c3354f8b9c263912684cce30d013dee7bd8d090d193e067c08d430cf533c6678867095f32be457e81709f1319ac02e8d2c979b277c79ccf3913de2f327c3c5eb1495334643f8cd111013e1643f814911012c0e5818b0702e12bfe57f8b0502e1355e43f88811dba355a7c1c5290a56339a5c3cb8717713e064ec826913b53dfe5708adf1d8219aa684c9991a12266a7beccfb0912379a7bdc99b1332091c1288f798cf234ec33b4f7793321b544cd4eb9848e092c3464d099a12092c33c4e5b9cb63ae2667c4c5199d3d6e338810b1eb5364e1a886750cae19f26cdc66f1b361a8c6c94c038c32300a7bac0fd02022eca7b9c3f90c0a339a599cb33176d3dc60b68b0102e53dbe33988b91a8a3db646188d8985f19ac3e98c2e9d5f33dc64e8eae9ed7294467b4f698b0e19b27b3c5710ced368e09d812499cb06146724b2d9bea2cb46d14f658ce62d9c5c08c829ec7145c28d8bb49ec309640f4820f1ba534f646f8d3d1172230a7afcd690d5e31ea642cbb319da36da772cee51d962ee2796c8cf1e5a234278fcf1f190931de2a98c769e870b341698681176e17947a14d5184e21a32597cb2f1aa22eda7aecc9d14613d6e17c8bd69eb31a0417b8df49eaf0b3c2ef86809eab0f241e38bb49cf7041c73d4f5398ea35c2602c5810a793a367468c050ced3d4633d8dc50d5637227a5cf4b0cfd3d3e031866a9e9b3bf45e18bb69e97378c37a8d789e9300d46ad4f47806236f27a2c0cf02d93d0e5e18bb89e8312746f34f3f808219b279ec0cb1adf06ec0b64cf58b0233d257dce610ae237a25ffcbff15f635ba6a9c07f1aa619b279dc9830cf226844d18d3b12de394a5fec677006a0b9c6dc4e93877e3a4a6b0c66d1a4a1bb46b04b1382da2c4c0b84c31816602d43464e6f8cde0fe43028d7a99e3011467886789d4f1a0c753829f1cde33aa753c683064237ec6fb8159188539be6218e6e9e3f12840ff8678985f30b46178ef90fc53bae1908de89a972f1c5dc4e4f9c9e352c7754e4f8cfe352c5218e4f1e3e3a9a754cea910da19c433788591db630c443a88889d8b352c7624e439a963a9a709ce131c853ae675c8e1317f930466a58c10979b384c5e64e279d52389a5e5cbab179530ae5d58c2a98532eac6144e31975638c25f6cea917d92f6e7548c3097ab2f547548bda9c533aa47144c159d522eac5ea8c149c2b3aa45ea8e149c333aa45ea8e189a7f2f547548bab1a7e26c270ecbd51d52387270dcbd51d52386c4744c279d522f546134c2f9d522f546174c2d9d522f546164c239832308a710cd4b1c4132d66a58cb49c4b352c7124d239a96348a67bcd4b19ed391e75c8e469c8b3ae47224c139c26304a5f0ce1313ea2f8279cceb91441327675c8a22980b301464e867a9e6f04140848bb29e6b19fc5db8cef03de36aa799c0e31b193cc6088811317653cbe66188dc9e5b11ac2348bb89b2b19bc01a81bb1b2934564cc8d1513353cae0168dbe9e53233c0cd88d09e4f19dc12080311b0d3c9633a81b51c013c8e33a810b1e4307146b44f1f94a2294c6718a3b147d3c765248efd14953c6e33a81c700fa35aa60fcbd51d5221b460f4f199cc236c278bc23d047e1a326dec66b1b7a1aa46dd4f1587060dec5ec4f1380ba061c0ba4ecd864a3b32788c9850cf226944d38f0f9a8e26344b689769e1b21fc76d84330cdd3c2e18e815519b93c266f686fb1a713c1e22d83a51be1348625e85fe9e0b177c16886809ccb12246734c199d523064732886b1d863c146904e6597da3482761cedb10ad3ae650d8e7f14393aa640e8c75103d352e6a586811d5219c25eacbd50cd52eae5d5867b1d723b0c33b4e138cd6384c73286769e0b30c47144d4f877e0eac6b24b958cee0df46948b951a9d3c0e0818f0185ea0b6a77fc2f51be93bf62f985f117713bee13782770d19336633a807d19b13be63fd80b70ff137463368b8f877e0f045da4b9b97362e3c29f4b9d976a33242008c609abf19bc5da8d2707de2dba5b9cb6916e6357a5afce611b612d865b08b5f1ac52d9e6b38b671ac539e633f8677177239e42458b9d1ba12f9e33983a517cd3bde17b82da993f19d408581cb193d3bd63078ef399b619fa778c671007e19c417e80e302122f5a6e9c1fb1ba53bbe1ee83db0d1d2dd61228bb69d6f19d40e28eb69d6b14f475a854716ea2ee2776c3af0a793bae5218e4f1d4e3ba65288a53192228e451f4ecd80c23b32773c87f028e2202772c8cf08c62342771c86d1a35305e4df89cd13bd30b63e98c2c97ab2f545f58c169dc3268476fc97713193b7643f842f11012bb652485f3149537666ec8aed1b7d3b6e43f813d11013aae75586789db3312c65f8c5909320e9c5dc4c1d8d0230743688da29daf19bc1f9842f1af93b562a883a70a853b4e5168a3e9da311945dc4ecf914a22b2766c0d302d936466938d909d97233c23288d099c3276467089da9703) (ReplayFast.packedGroup 6 0xa14677901895e32bc4599505f9112407282ec3a11a9d416e4d09020a0b301746205057978e3eba7dbcfb70d0541566008e70a0a705640ad8bb29a9f10f46a74daf847636ba6e1c4591b85401e66288ae994f331461c4d559aaa329a6a5ce531a96401a828c9791319413e4c689cd209b268481089bea0972664122899aa09340045e48ee4a02722e47b788c32025411e4e68bcc9d9323b47645045976e31046d74ee19dc240826e6c67f063a034c1758f8d1b99390e73f85951a7f19fc1758d3e9d5b39247ae8ead1c853c165248f05149540ce81982f70ce1410e3188ed8a06740cc329867c96eb06f413d8b74a08340e472b503f8c5a18ac347503d9a8e25b269fcd3f0cfd40ee18a8dfaa073394c8035025890a3d02819c675206619ac16c82d7204a05547af50258cea1a0433881cb204940de21d843d176940d65aa8c4b074e32ba812d0250cd940ce341864f0cf9405e047808d1b7133ce6799016a007233c80188d0a04b0be40e29024a06319b42c483af1acd40be0678dca9d232664748899aa05b126465f502b838206bc6b4502997ee3d7a813c67d099a161c6d84ee1930a19e433b896f1a8e3b82731c4891cc5409633c8fcb0ce53fd633f848d1fe94006467900111a1408e0658dca9cab2f145dc4c1f8cea06c40e08d689fd313e45dc4fcb893e16241d7863d1bf9388e7118ca69d8b1a0c189832d1bf5393e2c18db0a01340245d58e4f1d8a3f2a7fecffd1fd2307a721d0091c85401e8038e549c73401c71c4cada00e32b25eacfe917a938567f48ffd1c2938667f48ffd1c3138767f48e1c9c373fa47fe8e1a984f3fa46134c2d9fd230b2662cffd1989308e7fe8c2298333ff460c88a3116d32368048c8c994f40246535021a00e26ca80fcffd114140767fe889ea037401c4da501981a60c7415a4cc19982359a80bc6790b120e1c6ed50158d0218f42ca849f1bc137de3418df70d8e35b2750c4591d4134fe069831d1b9930567fe90071fd2305472a900b1a7d3bf666188b89e0b3c145e28efc9ea700d46e04de398ea378c3888f52a027236c4528c389e93180c33b8ef50c0a3d243374e1f9c3e3b226d9c6d31b65356e1758d5a9fa3033c7e850118c0a36b2807c677041e361265ec48f1979403633b82eb1b65402e4c18f77130940268048681152a18fc54b5009952a374454b5007935a19f428e89aea00b232469e500388be063c33950018336065c5db4fff81f619c27fec8951ff6225a797c6731176231c7974ffb82ae19d4221814f0ce5397e4cc8e5f13353f863418fe11bf130ee51f89df18753fe67ae8a409fef13242678bb49feb19fc2ed8d789fe7385c5e54ff1919e06344684fef8ff61fe41f483e70d1d3fb67f4866d0fca3be46134fe7899a3f9a7f5c5410e1614fa6f3cbb51ec6379a617cc2f1fd31ef46a987be9fcf161c2764fe59f4626427f1c4c1098e2ed27f0c6db19f9375662081931e2d341633d8d050e12375265ec67b0ae232f27efcf4f00c237526d6c7050bfd2fc633a81b30cea05545f84d2f8cfe07bc69786b91b593f764cc8d031335336e76488d911d9352e4cc8d4b13352c5e58b8bb698773ce45164ec99d9230ea5e5cec9179530f67648c3c9c5f3b247174bfb9d922fea60acec9182934fe7648d3e9deb3bd466d86769fb709cc33d4fd985be0b6a7ebc675069e3ada57bcaf315ee34627eac0e305853f4e33f80d1059636a2767c8dd1a7a35147674fd1864a05b2782cf571e0a2eda75bc6751e461abc75b4fcf90fe10dc4404fcd933214044cd4fcb944e28b27a6cf051e992e1e5b78b871af92dd618c8bd299bf19f42b884bb19bd3d0e5248a4b0bce3d0a5efc99913362f7c5ba4fc99bd61ba46be4cb38cfa15c46594f8997922ee27a6cf571e992bfe57f8f8898b3312c72383a918b13bfe77f86809f8f06cc7b84cb38cfa16046594fc58312060c3464fc38c9e19f27e0cfa10c3231a27dfc675021a32227dec64f0cf93eee33c8d750d4a306a59fc999167e266a6b9c67905fa01046b94fb98cd602bc7c44d5184f635427dbc64f0cf93ed67da86809b0f023c0468d869f6b0bf46344fb3830e01747c74cdb99b60bc433f86050cdd3b2647d8c7f11f138a6714886d10e93d0e5248f4314953e867d08ec90cf218643404fb19ae21c3c6734faf87be0f945dc4fad875e2d9a634c681066631a274ac68318863a527d5c67f1bc61bf46c04dfd8a7a1c1c29f4af995fe2c0c57c8dfc9d0b052c7424def97ee07146f74fa99a86277a7d3c675036a33b465c4c2180c205b2723cc4b177212642a34c2b919e065c4684c258cea32e43588d689c5b38b461288cf11a2231c45d86cb117132760da8155035938160678e049d0716fc3398ca51ce217047414e139c2632725f0cbe1193939165f08e44987730ec6154bed97da2232714ce29111d327664e8e46975732745194c2998522eac61089809f4b30a44be4fa3985225ea7d0c3010ce1374632183390ce531fe0df866a9eab3d5433a808518fe072c6e84dd395aa374a7bec675036a3b1c6b54e938a1e0e847494b5196a23df2601cc030d013c1e78386729d4713047514e7d81ea39f2694cd290ced2e765a98b9c9ec30a5c7b04d4b89f2340c2808d4a9e870b547a14f5f9ebe19d273dc2951cf536166c286769e1b3c344404c339c4e30ca7cfcbf708ee)))) (q (q (ReplayFast.packedGroup 6 0x3c0e1718f02a1c319b462783330ce60ebc86750df9e3e37d2615cc2b17913ace5c08eb29d7f3afc2828bdca1bb0ccc6374da599de07e46d250db81a20b2c6d54af9a15a2be26b7c0d31add337e2878cdea1b307e416150d797223a8282cc0d120b143562c190ce9bab19fc30285951ba9434e6568e3a96eb0d245ba50c58476090486250d1a0a63a52867cb671905433676e8fcf1771375633f83f50bba341a862d0c51ba935060208d40a197194c33e50c98ff60f9c3fc4b7196e219da669c54f19a540b6625902d177132661d786729feb19fc7388d811fea326257ccce515f22eda863c13f176d391e76e8fcf1c8d334e2a58c4b06fe334a862c199032a2eda861c42d1a614306148903a9cfb056473e4cf99d86417a669ccd319f13e1e7c38a4896e70ebc62584990c7a152285fd0bf0cfd2db65b68b731afd34a66948cfaa17f0fd45c48d7095f3017457c50bd9e2a2ed25c4cb83171237b285dc3ad0a7941562eb85d920a942e667880411ac53af67d18ebca16f3c7c24f8c1aa16b19cc19980e31a313f561998fd49e6719cc1998f329edb22b47b68ec8a1670b8c6954b7585c22dd2771cc331dc64072858c3f119cd42ae1a7807d215542be083815901c240ba60ec68101be0b2c60e50ad830a034466e50ab8216072c64e50a991b230f284fcfa3213d3af64c88ebc9ce739cc3394fed8cd61f4c7f650a7934a406a852cff31a8a3bf26bbcefd1c2a35da670cd3b12dd35de6a28ff29b3704e46cd4f959f2a35da5aacb5519c1428e18e81551ad942861d78542a01319e44c28d4720c5404e7638fa69ed319f403e8f68a09f25dc8274d3d8a861c042a0507380fa41ca842cfa513213af64d28ebc9d33154474c4db18de232a2811c0ff20453da66a98f691b6140ce8199084987f33fc3108d6c991b323461f5085a10a194c33e4f6f9ede3b227d7c7fb1f5e1fe26ebc3a30752375a7ffc6dd1ad942168428d930cd619bc33a8fa102aa3ffc3368cd90ce13ffe33e8603210e354c1e083bf17de33ec7ff4e638b32398a839c1b701ee41ca662cc2d1a35427e4c8909d934a407a84cc9c91cad42168428d930cfa194c33a866b2132055433e86530cea0a6414b8ced0cde06dc7008670a13319f4329867502aa364c842866b2132427433e8679130630bc4f58a59213e19b46a186710ca619d433781b701ee35a40e28c1f05f63b6c42c8c3311ca193c541896f0cee2f6c7148c1910da40ec84d8d1b203a22cc7168c351e4a39f466280831d2a22bc7bd89b9119234f480989c91f9638dc8309008a13f19bc3298675036e19cc3388f218cea03dc79050099d923e8c4bb9008a13b19bc33e865319b219c284dc31904f63e4284cd08505fa19c2804c991134a406c71d9008a12f0c840308170a12b1fec74387f8a0770cac81d4fcda0b640847e68e531e5a3fca849c0f7210540264c6901f20b627448044cdf8cfa160466f50918076365a847c9d313c53bf64528e191fe63bf470d4e398aa215126eacdd503223c5a61dcc3b149930a602e81769e9b29247a68a4a9c0b0a240a88e049c5f38bc6144bfb97f630a2718ce2f1c6130d65fd8e30991b323461a501ba03638e25e5d01b1385407e80d89c097db2fb480f4e299c52407a61ec8f318794076445901c9cc714447314f3f8b0219e470885831e7e331a6e9cad11ba5417628a905c9bc7378c33f4c0b98ea302a606ccf11819303e78f8c0e9c2f385c5e54df79f1a37da846cd3108ce178c5e8508b82b601640b64bc98ff61fe45e48ec09a730c746b64c5b93c627244e850818ca619f2842d0850ca619f27dbc6530cf9386e70d8bca9b1b346457e8d8c9fd33fa46ee4e1f91b2387a844c9c9139937766258e711bba2ee25ffcbff188142163378671210a19ac8448fb70cea07140db80f719b2420462d4fb78d06193c33e5089a1123eda840c66d1aa6421a844c6810cde19d433581b7210a19c407b8cd90cda422433983af0c7a19f41e08d53077e33247cf8d93210238042008ffb1a714226337866b0ce233643369085210f19f42b8858320ed37de18d8c431bed3a0e3398401087637c26ccc31d1f1a35b2721c5811d5533ce33c849f19e5421633e90850cde19ac33a86711c86071407b815f1b263d7a842c64f0d05390e33e864f0cee19bc34086831c864214339866f0d0619c43358cd90cda0ebc33e85830cee00d433a81b70d0218f407b864d0c9605546ca9083197219fc5fb812b1aa62d9c6cd8d9920ee31d477a856d1a0e17747418c4b0a9142166c98682a10719d40d981551ad13e4e2ca867f0636310c7c950819fc640945da507f9f1a37da83eccc5186d40d65ac90349c2f38546618e16a0f719f42c18b8f20ed41e602c8f8c96a3134c5a850778cfa1c146d84ddd893212346ee4ebda0363af46094ea99d524072810c9a320413ffe7ff8daca0eb0a5c14c8f751e75415e3fd87f920ae3b02839c1cb03593a2673a8e89177141c630185951b5941a68348bca9a2729245258cb105aa0b4c6894bc997923eba837c6751ebe316c0418bf2a0db00cc806506b97562902834cca71c2d419e4b786770cf226146a39038a0cb26644cd8fcd1fd13cee33a8ced17dd3dde8108f771e75418e4c6905a9ab719bc01a8d5aa013278c4df8c13139a2f845e69008a0c323c461e4b338cea364c0aa8c24a033) (ReplayFast.packedGroup 6 0x38648524cdd8ff60fa43fc4fc99f9219ba75acb6b1d69386e6c18bb29e7b018419081591e7942968528e1a9adf2b5456690531add2c6658c8cdc9cb339647d44d4d95c22b640da8ce500ba052c6a64e538d06310c74b4bad975a32927e0cfc10ce1372e06480dd053e372a6bdcbeb006a35ea6edc3af0b0614f284cc9bb1cb2426264fc67500fa327a5b5cb6b1bb53d5e5248a4b0be23d5c72a866f1d373b6c3384f77a0123ddc82d4fe38cee3f8c74d5021a0b640848058e52a26344c433d51419fe643ce87d8fcf20913f6e7a783a11fb643ca89fc68103f63ed289ec67f15aa07ac6e64d0b8b2a342a89dc6231ffd3cae335806104e606d47954b0f8422042c587513998fe11bc6b5513788c6062c3395135930a19e47198e37207a3e8a899c1ef176d44c61398d82a25f366433f4e0d9d8e38326cdcecf20c1305e79c8ee1182d31be287851d0cf60c8467e86df18dd2c463378b111b35379e24e8de6a1f343e45fc50eba1d62762602c49f180939f614c8e7c9c6b0c741428dfa9c6738cc71a900b1321346e6178d1aa25b19fc24585db1af144ae0aa8674a25321d482f4d799af219fa893c15f1e413ec67d8867ea24b052c0da8d6a95cf160424d853c9e0308447804c11918e23726aac5e90bda1a3a6b9c6031ae534ee33c89831a76418a720c68302be4482659c67d1aa6143c6594b1799d642ca72acfcf1ca93a2e33b808119da31240f48e8a975b2eb41ed905495fb19b41d38d6716f214fa6e7c50f1b9e19ea6d9c6530cf935ce6b98ef51b6619da575c67301c62bac79990b515fa2c5a788c9851f4a26447198f11195a407c4e88e411f1639244f18c131eba29045288cf7196a32346aa8c11149a28fc5168f3913be2b9c4e64dcf8a32147474b4b6b96d6373a86ac3af21a9448e1d785831721446e2c18eec9bbf0ffc34085dd0b2a377a6d9cdb3223542ee28d90baa2431a0c1998caaa23f04f4217866ea23b215c08c8858a2373bd46b98db89b0719ec030832121e52f5e6788fa117ad35e66bc86f71b052b9e4bb8ae69d1f1a3c3148e8e95cf40244df4af39cda2bcc85a50eba1d6276a593cb2715ce2eca6adc66f01a6356a780c2df1e0134ce16f8ef69cd719dc13980351cd52c3e16f82f905b52c465888b0f1a6544666e886371bf540b631e902ca18731948614da38066368a88bc7f91792021c589511587fe433a7f8c6530cf92f6626a8bd89e5b18346b84fcd931a416c7e6899aa007400c7964e679cce19ba5e1cdd10c6a3f82796cd451e5a19cc5e18ff1176d40a633f85951ee535866b090291e11444e33e857120f5370e1f98dc29baf3a846258dd7177140962cf9024a223022c0438de8a21f1a0c6e8863d1bf6057c3394c879c5230bc7134db7810600b46db510b9886442a699c6711a661a9c6434c5d875e18f462e510d9a4e33246d6510b9f9619ea884c68306621a0c1a6815f1bf5395676e8e551dcd441e329867497a706e45e95105976a126c6f351039aba2f0c5fc4b17962e037c5db51019896125c2878cbaa1ff374431b8caaa1db018487650db85c6312486d4d63947216f451d4f958cee15c47ca4d8f98e60ebc6c74c998cda2fdc0e28c991ac53f3682d8fcd09f226627adcbe31eb5426684c89e09cc7132c7314fff8d063ffc67e50fd811a02446f44ecd83763b3286dc0f91ded3c4e0a581b51e253f4e33f8fd30d9e436a69ccd390d0537466e8863f0d013be65ad8b591df23ebc3364df399863b2c3394bed97da21fc7148bdb10b2215c36088809bf319ec2a9826a99e719ec335867704e615f2740c6810ce6190419d4cd399a619ba667cccf1d0136465a78d909b6f2b446db4d298e2234a26cccd990d052d265a48cf29eb33d643404f418b2e3d0286dd0db0cfd43068608682a15f0a6485750b3842242ca84dc1bd213540ee81d8682a04b14448124cbd997a19ea655c683195637e2703c20f1c0d36c63398db11be52fe65fc89d8a1f72b7456c8ee695bf2b8c56f8ee69ccf00d473350f3a1e619ea776c63d1dd943e65e38d5c9aeb2d9c5dc4b179a662bac58b4c798cf231e43538d74a1ef18147fa50f59d1a37a25fcc9db1f022fe2879c1e91bd136461fe8d9099e719e430c8cf2a1e343c43404aeb9a662bac5eb4d738c0a180c33780350ced362e33c82fd0082362c6b94fe99fd219e2703c1fb1c0d43c60fc8fb499d319e47088ce90d4e31e2779c6111de530860da832102aa3082877c9db13b211c423990eaa1db05541908b129adb364c3278d6ca1d715542ae868ea0db19dc120906c989f313c31b8df89e83121c7a04da58d0236945db4c6b8cfe2edc0f78c6a9977160465d4bdd93c23ce262ec58318b93eee5db8c4103f23eea6b0c67308ee3c2286ed0dd0d05362e3698d8a98633a1c6188d60a16319fc26a8f9d19f642c275fcebf0a062f72673ce7f1f1a339a874c05f16060992580cc070ae23d4c33b4cd78cea06dc66b4db79e6e36da767c8ad1e5e23247674f538cd606dc7a94b07960e2c046e4501197d24042740cbb5171e3a02863c683063a0a146b64cdf99be19f2692c66d1ce241541c28d249c3722ec70d4d6f80b235ba7acc2911eb142862c190a09dcf21fc44086711dce431a5cacb951771439e33a81531e494396341834f1d2d3c6e33a81b502963c6a871c7d30cd619b43f28ef91df9)) (q (ReplayFast.packedGroup 6 0x304c5e68e1320d6423672490c2a28f28ec3408a5114a629245258aed147e0b448a34db5945236d281fd03f211a1a3a78acf9d1896148c78a8cc91bcd45d6329867c9ddb127c77651739d8644a28b8ce831ec53ba67108ee8a2df388c646501f8cf609cc80f4fc998da3c9a5eacc2d1d862f526daca2d1b69430e7108a511dd33ba46464cd38cde334c1f990c31f913abe7108c131d5e323265acf6b1c453ba667b8e229d5f3abc7114db5945219fc6da8ee919ee388c6468cb51cf339347ae8c9114713a3e5168db49c97260c33c8e3719c23e8a8afc86d198943ae3378d5d21d6457a72ece5d149d2eae5d58e4aa2d32eac5214f5d9eba392a6dacf5d148538b64e989e49c7f274471f4c37986e38b260ccc191c5938865418e209c4b2a0c7124e239506388a6b2cf4f1ac92e5620d8b94970b2e1433b50f59a0e43d26f3cde71769332e6658db4a1a343443414eeb9dd619ea637c51918dd3c061418f009b5336a433f4eff9dfe1a026e5c1591b953ff66198ffca2032d5c8804db7959a36da8b2d165210930ce6178c3298af18646904c1d8d020bf460e5055843e36f282fc155218d407680e89be97ab2f5482f4ef98ff61fe477c808720aa43d271eccad1c7944fe3408297227d43ae6ae842b21d534ee33b896d1a7536d66da8c5717c62fdc7844e7b8d0239b489f8bb2a1eb43d46c04e1b8cf609cc6218e1a9c170584705504b8986133433b8b0f0cf130067c390651802412a829d0531cf62eca8aad1551fe5458e57191631edd34ee4bb8d3aa2d729245258aed05a22f2267cce2710ea33e470e916b22d12e5633b86091e2a2e527c4cedd1f9e3e2266ed0c90cfe1fec3fc8ef919ba0f947474adb8fa619ac7bb905b15b6385a7a4c1b71e9142164c18679210a2dc27bbc979131a3dda74cc31d1fa52b6e5ad8ae320ad2cfe4689137119d2b8e5718ae117bd2d6e5ad8b5d167d2b6656c8adb17bd2dc684e8ce122a53ace33985130c6e3aca67cccf9185d3e267c48ee6a09729245258f871e3a17bc7774ead95063ab286dc29121b5397e7b0914e9c87390c33c500d95be2f22735c677006a09cc0f88e6b0da6403280ac6810c324052810d05b2042397c8258e551aed2e16317848f170a15c42878b711d3239e28b6ceef1acd455e33788571dba455a601d021137d341643a8d04a2b722ec8ad86729bc31a0424f86191bc22e0c601516b98663b0c80350f78cfe165487b516991863ce26d2c9bb21392f2e82d8bcaa1eb35e467f90f4a0ff1a0c18d907e983b30746d250eba1d635728b3c67b04e6016c80f5165a10a3c3a8a9c97722a5458e72a9006a2b7401c8ad5161a00e41f2875c42d21d5366e4568d9aa083410472d515398be454a8afc3f31f91427e6a3909ea2bb312416d4dc58cf607c418d8dc4a03f19ec0f8831b1bd141a633988bb198641a28a3d14714593c3e84e8f0f203d3db66618f6ca2b7230c79cccc319b5396672c8f38a2b30cbc195868c9ef3090c6c24eeb80c23baa7eec51d0cf9365e09d803d1b2d36464bb8d909e5b3cb433f509982163bda776c5891dd9347e4bc8d1e9d6b3ad433c4e599cb242626d3c6811b4e1b746d0513b99fe44ea832ca490bde292a59fcb3f20ca19dc6a3867897bf2f7c7ee8f78a2a3429c8a8901aa2af331465351559caa329a8a9d09d203e4546805898ca29f36dc5d94c878cee08ec6434c7f98fe11bc65c501d99b63b82617cc2f203a21b468d4b7b875e2dea75ac5811d6945360188d84a29741f466d8ec92293330c6d551479e72440c4ef4d05a0be3b0c61650b9994e3b0c61c4eff852607ec77f4e39874e38e26a0cd4121713cbe8828f2e97a32f442ad855717712dee2c48dfc96ef2ddc5bd8d049b5722e46534da99b521b3c6d54d9b918642a2616cc2d203a21b46624e9b9866401c74d88569847308c6cd51458d060a146498bfb986e44147168d4517f538ce61b91051c5a3cbc5fd4bd5a2862f5280fc9a7203d2f2e4d38bcaa037269c80d4fa59f4a38ca62fcfa513253e8e7d18e329b233e8c4c94c3d91b630f2764c8db1d912fb65f688b098332fb460c4e299c5222c2882ce29116530de7148c189ffb3ff461b4c399ffa30e2619cffd115d30be6178c329c4f30bc7134c2d985a30ca575caeb0ce131be637868296232c443384d33850634ca7fbcff72209372e0838dca95cf145c5735125a24a19d2893d1270ce938d671a8682a2032d74880510f8c6a443a64cc1cb193136de1098db696a72d4c6c84e0b81ea382a6ddcdbb0cd53306660866ca27b2b4489e50bb8b0642ea812c4c120492d265a58b489e8312fc28b8f409dc7193c33e4d9b9c5a366a5fdd06117f5366e6cd8bfaa28730b47135107a20e450c33e5107a20e19f2715c6731176330c60851438ca6450a6a2c673117235146084c8783de34d28a1d14317b638a44728c35190e38ac771867d185a1f8c32a8f1aa287450c329867c990f30644598e2ca287450c7138e2910ae06dc4728c351c5619c40a58f210caa19f28a1d143185a1f8c64386530cf9321e64388e5186a01f471581c718bd450e61687e300fa215c07b886b17da450c329867ca287239461a8e2b038e449432a867c9f532fb44528c19116238b2715c8b90ce630647158e2d1a8a229445850a595c22b8c56e8dd10c7a36927e2c3311f89382e0708e0a9c33) (q (ReplayFast.packedGroup 6 0x3a0c66c80f7036e3d7c5f7912717ee460c6a980830102461c5b38e6d0cfe43fc57390371eca2e045f3856518a53a0e65a867b0cfa193c6c986811d0614741908ffe9d07462433b866f0c1232d48bb83af0cf619f46c986810cf216248ba86751d06462433b866f0c1232d48bb83af0cf619f46c986790b1245d433a8ea307f2417c7af8bf7038a072c8c1903719f61a0414b82991f4d33ee87f8cfa9d0719fc1428e8321fe2b9c82f8f5f17ee072c8c19187206e31fc86b8f65077e357a7bec673038a057c7418f5f1bce0a5c0848ced1ef933ee86b8f6516da10545c7505fa2ea19f465a867b0c9e364c3408675020a042462183211ffd32d68ba81550ce945be712916e9dd328ec72686811dd238845138cb5191946268bb867922ea19d48c4905f1f9619cc0e2815f19f646248ba917720be318c3f188e5228619e47e5867501ee215c6168e331e5e418472586730cfa07140af8fd70cde4614514867f10da33143278109020a143c81a84cd14b222ec30c8d43130627246c9864b0c9a3ad462189eb13722b6c33c849f0b123c3476e8e470c62343256dccad22b638ec8b28f8b1d76304c6da8bcd139a26fc56d898d12ee3c94659896e9d6b19e42668fcb0ce6186424f8b4917863f8475a90bb0666332267dcd931ebd33266648de0a0bf45d433a905f0ce607140af8cfb22ea19d4084905f0ce619f40af8681038a3ccc1998d930c9e3c940b38af31bf533ee6c98f5ea0af415c6194d318a1e1a3c69886332141417e8bb83af2312318c33c858922ea19d46c9905f0cde03dc0db91270cfa143c880905d19f645d40aa867499f72fbc7af8d5317ee460c5b38ea119f61a0433a866f17de02040418e6d1ebe2fdc7319037176a3d946548c47177e313c5f18f3b16422c748198df499f7365433f505f9b2645dc1d786812312318c33c858922ea19d482f867f050a19f4266850f0c9e33ec8be8f5f17ee07148c19145006a2fbc70582eb1aa6020c659808117663c645e081eb206e36e47b28b25189d45168ba867522ee19e433e8d9319f6417c327917d1ebe460c0e2918920ba440428784cd0d0219fc1428c9114520ebc51d8d4318c61f8c8a185891392239442b8c2d220a45144f58c61196602047b4918712de26e44368cc522c629642fd8fd9177e2ed47fb8523171931866c9917519f63c928bec67923124404340867f050a32445148a3b1a86318c3f19143139245d44728675021603dc082810914b2215c8be8c2d137244148a289eb18c232cc4b7886d198a324c8b1c9831a8a41847258fe5195a38ec7c58e491c4232347118cf714a23fe46098ebb210a458c84e4c61a2ea3c9267dd17502aa19d282fcd9322ee0ebc8c48c630cf216248ba867507f21814731867d099a143c880905d0c9a192c693905f19f645d40aa867499f73d7c5fb9183206e2ed467d8c6116a62f8c6eb8b6d16ce354c5f74dd7875e162486b8bb91bae37443198e391dde3c7c7ac8d0ea0bf19e48c48e6322ee1a0433e905d1a4e192c327864d0a1e133430283f91b26318c3f1858922ea239433a810b01ee041435f810914b2417c0aa8674a0bf27ac3e9905f22ea06d433a505f9ad6354c65980811ed233b478c896f1cda15b44369107173626e481d905f16423f341998c691f8237ec17982fb0bfe05ac18c8cfb070e2f646188dba9f9b215c6629143185a44141d78d430cf216244c189c9117235148308e4b195a38ec7e683f91a86260c33c854f1aae45fc8038bb11ede3a448314fcd8a8618cc66890071ede25dc846898d1f9a416c70a90c91d21417e2b686790c9a143c266862f0b12417c6278ed5214245fc2918bb10c2a35c45d28d55172536ee5f58dbaa0c725dc831908c9737143c87f85272141423651d86811392459475d8c1317c226fc4e6908ca31345d433a91890ce607140af8b9b0cde03dc6c98f5e973745d433a91890ce6057c7eb81c50cf219f45cd864f230a19fc6c9867502be071433d8f5f1bce0424621916720fd461630c85952022364c7af4e839b26193c8904b9ba2ea462433a867302be0714340867d0cf6364c3278f5f2242042414b8af31ef9462633c867d099a45dc2c491750cea0ebc8c48b49093e18647558eed0c7a46047b18b6b173619bc75081b71d06364c89351899b2646228c3d177075e0a1487f8ae70b1245d433a8d530106461c5df8de717ee460c5b390371ec6435a8c3c2850636310c6b65189a31245d433a9187010619f432786810cf602048bb83af0cf2461473690ff15ce40dc8c18de71d29462633d91850d0245d433a91870106020473690ff0cfa193c7208d5322ee0ebc63186790b1246247ee8c431eca2fdc6f35189a2ea19ec340867d0c9e461c33a8083010239b474b5187a30a45d479250d7a1ae37ba8c2d17502aa19d28c1c58907820e1c64c51819dda2e747b14c639b26318a6a7c51b1a9d42f65c790bc98c745d433a807d0396318a7ecc2f718923f626f3c675020a05847af4cbd937232f484e8ee11bcd45fe3378d3108e231946be517d863645ee6218ffe9d5b17242da8a3914963ab275ac50f1d6945e679b8f5ea11b3ba45e68a2720d632448464cb5992232d2757cebb1d5d39067368e40a2ef45dc32a867ca2ef45d4336867500fa072c6314ee9939228ec4e68e2d18263fe472691471dd1379e4df8ebb139a) (ReplayFast.packedGroup 6 0x3d043398b9d0c7a0ebc6a987050b0635b47fd816117e606745fa81ed1ea23f6c783841b1a4e3d8c6b28b5f1bd13c1e33983af0c7a2fd47a08b9d0e0a2d9428d85651ec6333c85e8b9519e233347838feb1eb6172c8384b65875e160c83b90a115f633346b290bc9fb719ec0f68c6d1b8a3f6c6934b85a2ea19d46c9815517093f6e6a790bb1fb60c145b24b85a2ea19d40da8e0096930c6c1468d6c9b8b083c33d81e9178209cc1d78dc5203e0a347a78b651a9e2d247f54dfd9e0e3fac7ad85c70b9617fa6abc673075e160c6ab4b49a17a33326abcc5d171e4456339863d222a3c22694cd93231245d433a8d291aae19cc0e2913f1bce3d7c79b8ced21cd355e8ba86751a52355c7af81cb038a2fdc8bb83af0cfa2d2428785831bfa19fc3178b8517de354c83b8b83170a462434091770cfa2d242878d571a5245d45f78d53210e19dc33a8083010239b42c19077180e0ebc7af8bf70396359c32781cd189e446473e909b02d640ec79d8c6d16022c745fe8e869707358485090cf0a462e0c5be8de31e9235c25c2c67d1bfa19fc3278b490c5e289c8bb89eb22ea19d46948d571ebe072c3f19143039a07145fb905d075e143c6a1858314761a048c489c911ca19bc42b8b8507f218146168db7220a2fec6a290611cca349c7348d530d5e020484390771ace39b44b78c070ada15cc5cd8fa3137232b471d8f8b1c6a3744319863b22323344600915f1c923aec6098ff914a245bc67b8a5904223bdc17082dd02d640ec0b48e8720a6370477f8d7b17c6111c2248db09c6b0ebc28785832142382c8674e69a2ea3c92705c523217d3996732867e9bfb355c33e8b490a1e34a48bb85830d0246248ba86751bfa2fbc7058d53010233b484390770cee301c01a8c6d03d639a26fec6811a5237f46e886371c6937f68ba88e50cea34a46ab8f5f038a072c3f1914310ae30b48828d4520c22fec3408c91169245dc3e989eb17ee0ebc33e850f1a86160c8c482fd147627246b08dfd21422f8c78f8da705920b2c7608c331ede3e947f78d53210e326483b8b670cee25bc2728cd51d663c044bb8985201232b452c8e3b1e2242345144fefa2ea34a47924e658b3239926abcb490cfa45dc82e83af0a1e350c694858323121a0451d89c922ea239433a810b021a03dc082810914b219bc42b8bdb1aae45d433a8109020a46247f7913f1cf633b48734fef8d0234a47f78dd10c6e38d26abc67f144e2e1432789eb185e44146ab86330c763dcc6a9807d0102421c83b8e7b1cbe25bc2b685731a8a2fec4dc8cd120c2457c7d1886d1d7632b468d8c131c76401c7fc8f8b1ede39347748e21137e32347708e231f0e3daa7b9d1751e49355e337867f0c0a0fe4317905d0a1e160c8ba86751daa4284891854b1aae354c6769077178215cc2918f731ae242c42cd8b87217a11c43268d549aaf45d47924d559aaa312a7f7d1770d0219f46948b4922ea19d4082810902163fbc4dc8c9101ee215c5ed866f14b21afc08683af0a1e350c2c1918905fa28ec4e488e51bfa428478f8d57227227ac669867712de30bc88391051a8a41847d18cad1c763df46a9807d0d5e0204676907718da2c747e18c0722be3aec6098be11c9238846468e2319ee29447fc8a29178e0c7471a844708920cbc6f88be31b4e0a8c1528bd3202e34d48628176978f19dc142866f07f2181418e903b1c6a2dbc6bd832f1896403c6dc8bc7047e08f462082e9054e1a340c98c289efb45d479251398cfa45dc5a4850f21421a0469491750cea041407b86bf021a462466986771c0e453c67690e6a2bf1f8c5ed91051a8a41848a98f6f22be401a669c66f0a1e421c6698d532271334e33786090c9619346694fef850a310c18d8d6c969334a48c491750cea2d2433d8d290d0245d433a8fef04b6096479b8f7d1cfa3cea7bed1750cea34a433d8fef04b6096479b86811efa43fc14c8fa69efb34a48bb91750cea19ec7f7825b04b23cdc7af83af231219f47ee8ddb224642847be81cb17ee160c67991750cea3d7c0e283af1ac219fc33783f903962fdc2c1868105fa3d948ba81b50ce93d9665c8d531a8241dc7b290cf199610f45c48b7f1916111474f8f2c991719fc337860519163b5c26c85f91af133ce6799175036a19d2679ccb91aa6359c64c8b6720ee2e8c272864b19e615fc68e8c8f181a2d346074b498ce6071489f8de719da3c927bec67b1fde34a434091750cea096c12c8f371efa06d433a4f7d997238146764fef9a5219ec33e86810c9e0c847ff4c3b9a4645ba74fc4d91d3d34a68ba81550ce92e1633b86090ae2130c33f8b85091e34a287ccf0521f230ea5e7d095179e3fba757ce4922063aba759ceb30ce546268bb86790b1245d433a91890cee12f47be8b491d5619f48c0866f036e34446c991269a2319cc1d78eed0c7a34448b85181a2ee45d433a8609230219cc0e2815f1fae193c8c2867f1b26379c7df8083196602046fb867a9f7f19d40af8fd70c323efc6448d210b423d8a644c67502be3f5c0e2861919123efc6f381091a4216842cf8f93222619ea7c3cf8720ca3004347847519813ace21f8eb29efb19e48c48f7d0cee19f42b891750cea12f42878f691b263c948ba81550ce93df633e8d930d0245d433a867b1efa19ec33e8d930d0246248bb86790b1245d433a83af196a))))) (q (q (q (ReplayFast.packedGroup 6 0x409633e8b851a5240948ba8675222606dc07b86730c7a45dc1d7850f1f3e421a889c66f1a5219cc5ce8b85204a45dc33e850f22253e7e3398d53171e3e7c2008f0898bb145c62e4b85a2ee46248ba86750cf619f42c189bb1a5227244728d930c9e2e1476d8cd901ee06dc3f19127228619cc1d7863d10da44a48828bfb1a8a418466b867712de39ac6db8fa30cfe289c6568ce31ede34a45c291890cf6335c735867f0b2a45d433a86771b6e33648bb8d93036e449c339863d075e03dc33e87050b062e743028f411aa602046ab91752255355e6b48d6117ee0ffc6ab851b0a2e349c7f58b171a153dbe42c8cc5200e3dbc8a98e3f17de354c04089eb1f163a2c6b48d6117ee0ffc200911516ce3d8c6ae91831d763b8460989bf1eba27345e68a2d22d229448b78cf7162e2962745d1750cea27ac0408d29231239ac33f8ce3144e19dc13981b7224e19cc31e9177075e03dc4e48ffb02c206745fa8e8b14b2397a5f7cd290cfe165413991750cea46246db81b7224e19cc31e9177075e03dc66c867d0b062fbc7cf8be51ff63c245e081e908023d546b98b671ce93fae5b385cb0b763fac57e8c811af139d633f86730c7a0ebc73a8e891ce212646bc8b971fd53d066c9912b17dd335e5c28cd722ea364c5c28675036e449c66c91771a5219cc31e83af01ee19ec33e87050c9a192c32785830b2a180c7a08d53010602047ee8e73225a2ee48ba81550ce92ee66b48d6117ee32641ff8401222a2d9c7b18bb916c62bf42e5907119d6439266bc67f1ce619ec18d8d2922ea364c33a81b7224e19cc31e9177075e03dc66c867d0b062fbc66b8f9f1ff63c246f784011aae14742b48f6316ce2eec7508be5093207b47f585591ea1397e72f8b1114723aba739d1750cea19ec6c98b85036e449c7ee8081010619f43278f8d1d2d3d066948f4122ea364c33a81b7224e19cc31e9177075e03dc66c858317de3e7c7fd8f091ce6100475f8f551aae2d9c2b28f631d422d8424584e0970b45d433a8d93170a020c0408fdb038a379c80f91750cea2e1403e87e310ae19bc33d8fdb0cfa193c6c98081010607146f38df70cfe18140af8fd70e0a34a43578d69021a21b46629185130a0fe46718f931c06289c7208a3914b22f6c6169105186e27ac326864b137627248bb88e519ba1f4c74d900520c238bc89a8cad19f245d433a8b851b263f6c0e28de70cf634a4041815f0cde3f5c8c4867d0e0a1abc6b4810d22ee193c0408df70cfe18141fc91851a163e846768bc11886354c2c18b9d00c23a541908c951c362c9c5918b1f06620cb40bd8eeb15f609dc5af851b1ec6333c1be8cf11fc635fc60d8d9d02863ae267cc8bb19f2459471f8f8b1c9238846468e2319ee29447fc8c131d7643bc5b790eaa03f386c33b4fdba2ea19d45c28081010619bc6c9867b1a5246248bb8fdd1fb619dc80f867f22ea19d48bb91891a5219bc5c28083010219ec6c98fdd1fb619dc80f82730ce62e7431e83af00fa19f46a9864d0c96160c2ca83f90c0a3be420d8f6318ba41dc88a90a11a4e40dc5cf84751aca329487a4ef9a31245d433a867b0cfa193469485950cde0fe4302864b1fb619dc1398b8522ee364c7ee80830102407c77c8ce300fa19cc5ce89eb0d5e354c3278d8322ea055433a4d839b06289c4dd917511ca215c5ed87e3185a2fec8828d4520c225bc7d18cad231219dc6a391771a5221b466286730c7a0ebc33a867d0b06272479b906f1ac22fdc1ff8b6d222a35747b18e3b23063e2c4c287d31fca3a6c84e8f6f1d763b8460989bf1eba27345e68a2d22d229448b78cf71a4629645268f99147e33fc51c85c51b01407e3398b9d0c7a0ebc33d867d0e0a0c6c7c6901f1ada3d3c7fd8bf31a9e2fd45e08d271b893f6e33d8d93170a3f74694866f0ce62e7431e9177075e45d433a80810d5e020c8c4867d1aa61c142c18fdb1e0e34a48ba86750cfa3d0433783f90c1219cc5c2807d1aa645dc6f8841b1a4e40dc73b4df1a2ee462469491750cea19f43378b851e0e37c42ca8609225a0fe43398b9d0c7a0ebc03e87e313d6020435780831aa61c14326864b0c9e364c2c18bad0cde0fe43e98a271a52338c42b917710da33148ba88e517b630b48828d4520c22fec45c8673231219d433e89bb1392042c0828a5918ae40447018985226a33746568e9b1ede459471f8f8b1c3625b44bb898d204226fc4e68e2d18263d747108c8d1c4633dc5288ff91472358c89d4bad9ad235845fb83ff16da44546b38bb91d123d8c1ee8bad06fa3eac2228e6e9fb719fc18d8f8d1ada3fec0b08bf3033a2fd45e081ed1fb6444487e8f5116ca106c6938f631aca2d7c6e04b658ce60ebc31e8bf50c122e743828b650a3615947b18ccf217a2e546788ccd1bf93f768bb8673075e45d433a80810d5e01f433e8d530b0634a47ee8259222a3cdc6f4513ba2763eaa6f8c5950c1244b47a083f90ce62e7431e83af22ea19d403e8d530e0a3fec0cf819d1cee349c6f84e778b2a19cc1d787050c9a160c28d8d6520ee2d7c88a90f508ea39da6f8c673199e42f46788ea11be22f8c7ad8bd720e13c1e8bb8673075e45d433a8b8501021abc041807d231219ec33e8d530cde364c2c18d291e0e04140cf8f3718862d22783cf071fba096488a8de997ee41ba783c08301023e3433d831b0cfa) (ReplayFast.packedGroup 6 0x42625eacbd50ce13c0e1088f02a0470a54070815120453e067c08bcca28f39247fc91469da33b6c3374c7b83963cdc63d51219cda4482844d0891c5944de89b8ed09e533ca46f95141914a215c45c8c390ce619bc8a08efc9ee319fc069831d1ee244cc69f502ba05619d26c6c67301c607141998d8c9b3f0b141728d9e983719e40fd820f18353eee7dd867899df33bc86c8bb6a297229442b8c2f115a19bc7fe8c2719b63ca4452914b19b637ce6f98f889b4703dc0d9867f01a60bac6d18dcca127424c33a4b0f869e2c3a6e6c1b30cfe034c18e81551f1a37347b89133a26619fc0688d491b512c3e1458b0e9947328c3415039914a40e45718ad917be40047bf4f0fa13a3c3c5718ad92002336a7bfcf7f1829451e5e69147145a30ec51f90f91cba2b648204ecb914a3d5c6538e1f1d963ca47a64d15930619e48308fe516e2427466d8b3f1a294526854914918793dde7bb89be9e63096412d8f30a2d328bc8b4514794a2338c8a34d4b9eba39346718a3a9a1332446844bdd979a2f747c08d4b1cad34ee327867ca2eb45d4341864f0cf93dde7bb8d3a9a4b3fe4861ca5921852f4e18b8bd29f5b160c7d64b738b06143c5b9516d8bb2175c8b68d2498e301f463850878a1e421a8b9d173185d45b61d2916c99ef296467b51759b2645d462c8675038a379c5c28bc119da44925c2d1750cea31640af81c51ebe03dc42b8fd7170a45dc6178bdb0cde04346f390250cee19f42878d29206a25bc88391891a8e36dc6a189c911ca391c6e886350c7a3cbc8308fa3171e31cc1d6853b216a346451c812710da21fc68d915b12ee317c8a88e3b20f6181433f8b29178541ee31a8dd113d6143c6a1907b169616841f7910d0b6e292c683918518862f0a83dc9eb0a1e350c83d90bd196246146218f930a563f847fa4b8fa2ea19d462c815f038a3d7c07b8d291c8e18d46e8866f1bce2e3c302867f16522f0a5c7cb8522ea409433b8c590cfa143c8bb8d29195e19d40af81c51ebe03dc7eb8e470c6a18e46e8866f021a379c8c48db7171e2d3c5de907b0a4a148c8148f8d18f92e3e3378b8f16960fbc88686130c9645fa8c2c97718be29644dc91531d76304c5f08e491c4232347118cf714a23fe4514862f230a32f2594c6751e4a31f45948cec9c8f45d433a8c5902be07147af80f710ae3f5c5c291770fa630bc4f58bdb0cde04346f390250cee19f42878d29206a160c52c896f220e46246a38db71a8627244728e471d2631cc1d683af216a22ec7978a3920c23e8c7288d5300fa020467690770fc631b4603856d0ae63e743028ef30cfe28a40f58d351b72090c04487f91866309c461915b20ba25dc2d08c5f22a2193c71d8df71f1626e484e8ebb182636d4770849f0c3237847f383851db13e7633b896f220e239442b8c2f17b63cbc8308fa30a1e40d42c1866f1c8e27ac52c8d471a8627247ce8b4b0b420fbc886864f0c32185c309898522fe21b47f28cbf1a36429c2dc915b1c76292c6838df713723c44514862f19793e7633b896f220e3e8c4f5866f0a1e160c52c8d471a8627245c790bd1f3a35f467a8cbf1db23ef423889851baa37dc3268fe5137240fc853909d0c26380c71d8ebb1a16304c5148be11d5939468ba867518b207148924db58cfe36d45e689cd1ca226fa82ec8e510ae30bc5ed8f2f20c2143c81a866f13d6296433a867712de441c6a189c9171e42f467a8cb11f7a41747888e519ca226e26bec66f0a1e160c83d90bd0ada15cc76c83f30c9a35f4215842d207d3a4e8ba867518b2057c0e28f5f01ee215c7eb8b8522ee1f4c61789eb17b619bc0868de7204a19dc33e850f0b0629644b791072312351c6a18d29139223946028caf1722261471b8e9316962d3c5ce83ef11763cbc8308fe5214e38ec5fa8d5300fa020483b87e318da15cc292852319aa40a484e8ebb18263f0c5f08c87221a185c309917e97eb45d433a8c59038a449282eccc319b53a4e812867712de441c8c48d47170a45d462c867d0a1e34a460289851c6e45dc657867502be07147af80f710ae3f5c61789eb17b619bc0868de71a862724472907b0a4a148c66a9029195a38ec5c78bbd1d264174636844111763cbc8308fe5213a3aec6098be1224a01f43f184471392350c52c866f10ae27ac3e9850f180a160c5c88c87195e2fd442b866f1a86272476c8faf1866230c60b900316dd321e7799003190e415c46150038c0a3bcc6da8c87179a400c80e89cc982f0fe46618db519b6305a5c7c50f20f6149433785232052301c5c7854b0a9e19dc33a8f1507e61934892808119da31b40f58c6508e2315475886130bc210b46bf8de517d63de2632c66f07e6152c2a78bf51de63ac46dc8c6517d637aa85ecf9d21792fd633783f31afa192c326842d22fd31666c98b851a5245dc339917518b2336433a81b701ee18f41d78bf50cfa160c2878c5d1db23e7c5b38bf7210531666c98c590cde34a4339863d22ee0ebc5c2867d0b06143c62e905d17ea3b645ce8f9d1a4e42f25fac67307fe2fd47fd8d6098b345d433a8b851a5245dc33e866f0ce62e74086863d075e160c2878c5d20ba42847ce854f0a9642f462c83ff07e63c2423a847b1d62192c8bf85e1085a370a812d1750cea40945c281c522ee19f42c1850f0ae2364c83b8d53224939466218e511bed)) (q (ReplayFast.packedGroup 6 0x215c03e8d531f2a3da42b685710cee25bc3e98671130623945ed8e290fc630b476790611fca392c34080831cda19b48a48a3b02aa06d45fb8f5f020a3cdc6218b21139226e46a190d310da331471b867311720ebc23a8f871d3a403469890f315b22ebc7168ce119a23fcc70c831d167e445a71bccc517b638a46168ecf20c2392c51d86810cd6328c634812910fe3ce471b4ea99dc630dc33581551d5219f43358679099a41d43028beb229228ec3408f950c9a193c3258ee3186e05540418e4f1cda301c2b6903b0ce219ac8ba88a500fa1f8c8a18e290cf232cc33b896f220e19b433e8d530106350c4e488e502aa06d44c18f211db603dc849917b1cfa19cc45c8c1f17ee07344dc8ced22023eb41d78b1d164a3b944368f871b72304489482ef05d6418474e8f7b144e336c5ee4ea99e4a19c283ac9c90d023e5433e864f1dc630dc3358155036a19e42669075010632cc7278e6d0cee301c81d86711e42424c6ca917b0ce622e40e68a2713723aa418c8f90a0eb19ac7718c3702aa3c9433851498d023e5433e864f1dc630dc3358155229241d433c867d186e3b8c32785810cd605547ff8cff218e3e540da84cd0c0a38c414b8c51194219cc6e886711c0241cc8498d531c9e19b45fb83af1c164282718cc371c6239f43385075a0ea27243408155218e289c7ff8315063242e44dc8c51194219cc45c832f1d5219c28a4c6810cfa193c771815522920a6414b8e30a29319ac8ba88a510ae2f6c714866f0cf219f42c08d4313921a0485c89b9218e28ec47281b513d6314465086731172374488086711c0201f4659866d0fc625bc4368ed5185a33143e990cd1d9e392c74e914921e638da754c66b22ea229442c8bdb1c52350c51d8681036a19e44c189eb1c0241cc76d80f7196619b43f18c1f12de21b47548cc51ef61f4c7678e9d22923af2705ce0b21c138de8428ce09c633b8c335815519da3c943384f958a1e19f25f5cbeb006a3e5261bc6530cf93af675e88a5228638a46828ecf186e38c471b90d31f163a747fc8d4b1c4232347118e3f19ee45ac7698e1d179a3b2c8274ad9a2a62b6484e4ed1914a3b4256ccad91c3d37766ee82431fd133868698a271d7639146928c1319c21a02571d04d15c640f2670cff91a9638846468e231c7e33dc7ab916b19c23b4a596c681075e19cc1998b2d19c9366e0c591370ce52c5633f8b1501a236a274cce990cfd38ae3398cc3117622948a18e291c56366a6adcecf1c952ece8ba866a9e8b19dc4b78d47220e38da763cec71e8a2eca768d0a91da245227bac1b50cde3dd46ad4d9b985a366a6eccf2b1bb23b1c57f8bb6993f3b8c3288c9e96871f8c33688a51e72336c70e8c2b967e30aa794c1511fa142a645290a91e52452258ccc2f1d3a45d44524d6f863a35ba58acb1516312cee59d8b43166d38967fc8e2499cb33946c74d23979a3fe47ae8e24a0174594805909c9c4b38947698d229b573894691cd231b5540067f98e2ca11f38f48478f8b182639247fc8e211c7e36ae7118c8d9dc6323281ed051180640f48264e7994523e948698e78a147428c3414b37966e1a325e9c27b05d20d2c5e95175a2ea19c2663c50f20692f764f5867d1c6e45946568ebb17b945564f5867d1c7a423c5ee50918162424273ccf8b1cf12f767c58bdc9cf328a433f91651cf14246018824121213cc66628f38a1cb1a0c1a781b521ca055479850b98d060c840aa8ffe99c338646704ee39b263b8c3414f319e6232e2727c67d00fa354c727866ca01b1f8c42b8cc522ae1f8c3368ca7201a42e25adcf77209a2b8e5718b5b15b24552879ccdb21e63ce260ccbed183145ee1908e7d22f52ffe5ff8cc69667193c59986829e73458479c8dab1d912b665718ad92001377e31e89db1bbe440a7e3c1551f8d38b64dc8f77139a38b45aa8e4d982641ac7264b5593722d52692ca271c7a3492747cf5d1d1e2d626efc5351bbd2f767248c1317b93bc6339815f038a0ccc0718ef115ee4482692cf8b1a492f767fc8b599c4238fc711865519192d2612c8b489a27347c5b84c039a3e300a692cebb1826349273ccedf1d76304c5758ff9179a39e44e68e21209a323456c8e231a2638fa5aacb5516b22f727bbc9831eed2bae33f8a2915d52d564dc867b179a2d545eec98317ba19e2861d04d130a3b7a575ce8f1cf238846468e231c7e33dc6488a391da5349633f8a2719c63492670cbcd1a3e300c4e650b58ce6057c0e290b49c9b2f847264b7198be2dc480d8f8b1c9238846468e231c7e3fe46099089209a33846014b4183f22d02878c6730ce207140af868105fa44fc8788f3715d532560a68333192a096c8904d23949a348a80dc9c9203534967248d249c9b39348615023a046436a7a6c9cd1c5a304c7fc8d4b1c4232347118e3f19ee3d347c08ed296af2d5c5ae8b72a2e7389c8b986709a0b19c48a18d0499ef294c67b4d2394a6348a712ca511c4938fe5288cf698bf25e462f4e2194b23882853d0a71c7d406e80d8e3e995b32b471f4e3ba14e38ea802d01b1c75401e8039004a2db45b43364f879f0e19b263dcc7b0ce9448689086829e070d3c7815087a10e19f27d6cfad0cd942e685c867097ab2f544368e1d1d3641f43384e4ba0c2308c725507da0fa3b0c7fe4f0385223c0a6cfc2f304a6367a624c2df1892) (q (ReplayFast.packedGroup 6 0x6d4771886d1fbe372c2878c4b0ce219b42c1868318ea339c6508b211a6219cc8218c6899431a0c63a8ce70cda05546cc8ca10cfe3ec46e88b09214243c26e5c16d063a372c33f863121ee17645bb8bd09dcf19ac73380810106193c341887f1dce19ac733807d0cda160c6a9864f0d06055438281b522ea2b7c43f8035022a308433d850f210e3c64597805d02ea2c147a94ee78cde19c479b8105024e04a4898850f0e0a19ac7338d5300fa19b42c18f190c9e1a0c8438ee71cce19ac3828e4f0ada21fc4408433087201f4336864b0c9a45d45958bc50cd6193c34181550e0a399c6a9807d0cda160c78c90871c9e193443f8881086610e42b686711dba3f3c3258d890c9e1a0c733866b0e0a393c326887f110210cc21c860515c239542b6867100fa19b432581eb1a623c4a6c4cd891bba1a046988d8c965719fc6a68d310ce53b9e56f8ee703ce36245958b350476340c7218da69b9719fc5f68d051d9e41848a98c231f4628ec4e48ce097e319ac04080830d0645d47718c211ca614ac2948c7519cd44c633d8c432261399e327868302aa194c3358ee31e4a19c2857c67d0ca642bc33e8e670cde3b8c5f8864f0d05399e33781030cd60b8c7338dcb19d9327e287851d0cf609cc6e350af8cfa42bc0aa864f0d0542be338887f02163b8c3358edd215e19cc33e8c9f0cda3c8c0da8f6715be38441d78d6718de220421984390c9a192c83b8ba10d1e18cc86750af8cd606d477190ae98df1c34341867d02aa19ac771850f18de373a64fc66b2156327c3414f758c9e1a0a89ecd6f0cde19fc89e8f749b8f19ec19080611dd6371c5988b031dcd3c4e5d981550cfe19cc6c68f131f661a0463a8cff0b2a2e626d0c12702523682638c41717d231c2637c10b0a3231bc34186dd069e0a2c14f829d1815384670885830b0219b433c81cb00fa010417c821117fd3a160408e4a98e306d46384c0b8cf62ecc0aa8edb15be06d46108ced212e302c7428c9d167a036c0e68d171d0142be0a58c249d932ecc45287e31a0a3a745a18ec91db64032571c8a515c5325e2728c969b972b4456a864f0d0633ac0818ee315ae394c33d81b302aa3d9c3298b330cda372c3418ad115aa33ac89e8e4b02062b5456b82e322ba0be43384dcba10e19da615cec919b630ac61c5013959a2b548094cb99aa60f0c65c4f679aa611b465c4e4b8cd630dc69d90ab0ce13c8e5fb84771ebd3ade6a983c31e4936ce6d98eb69a7734ec584d0230ce2055461b8b090cf619e4336834f1fe219ac75b8fcb0ce5408e7f88671176622943f191431c5219e461b8b090cf6408c42b8c2d1d9e19ac0da8155069e1a0451d810b137223948158f251e463d7c725867311722fdc0e68e9d1ece372c8578a270cfa354c0aa834f218219b44c1867913d627248808d43196640c47d690d31dca19dc4b78f8b19b62dd468a8edf0c9a3dec75d904d0c96300460989cd1a453d9e3388bb3114a1f8c33c8c370cfa19b42c38b090cf6408c42b8c2d02aa0d3c33581b51e4622e474e810b1ebe07345fb86731e4a354c8a18e291d9e23948308e4b20561a048608291147626e44c189eb139244046e78d43196640c47d690d31dca3d9c436867712de336c77b8d3316ea421476f864d05ba289c7bd8ebb209a192c60087d3212a3e2c60989cd2282451a811c6810cd605541a790230cee337c6598f24961319c4335867d0c9a30dc2fd86530bfa17d42fb8bb30642055408586790cda161c1a78c2100c23adc7928f5f036a31d40b886730106354c5fb8ceb1f32310c753851d1e7a2c248178dd12246376c8508c991f5a0ebc8188d9b09c62e8c6418ded17122dfc6c08e091bca2ea45c54c259b663c8a61bc9830cf227ac33e866b22ea22940da8155186e2394771864b0c9e1934612867b13760c840308f950d0228ec85c851d04b2160463d866d0fc6450c71486711c023cdc0418d531ad245ec7368c951d8e21b45fb866f10ae32ac33988b9144e34148188cc521c23a747678e4b180242a48798b3f22ae3fcc8288b7098f719f4612867b0c9e19ac7718f950d0242e412c8c3702aa01f463d86709f2b19c433c86190b2a309433d867d0c9a193c3258ee3186e19ac0aa81b51c0201f46a9866d0b0e3e543358155036a380403e867d0cf6020c33c866d0b0e354c8498f2122f62fdc339916d20293e5633790111ad22fdc0e2867322da3e5485c851d1dd93e5680a8678984b19c461b866b184a19e47ca866f211e3b8c0aa81b520e63c843368eed0ce5309633c867d211e18642ca8f951dc630dc3358155036a40443388c251ad219b40e28eed0ce5423e7718c370cd60554847886d175e27ac33e8679099a19ac8ba88a5186e3b8c325864f0c9a3aa442b807d1aa63e547b4857112de1f4c3388681010639b43f1866d229228ec4728155200a071464a8f5f13723cdc59089c91a8638da802c8570fc6331433e857112de23943359175114a2f6c7148c2d1d9e418472587d30cee05542b6866f13d619cc45c8e9d201a43cc8028e05144e15c44b7856d0cda19e46a183af1f0e2d6c4dc8cd521fe4282802c9831dbe3f9433686791886272488089b91a863eb41d7900515b23b947c39000a11f3c943384b5b93063b7c7f28ad916b6423a5d7c9eb0cfa19e4266866b22ea229461b8ee30c96193c3268ea90cde) (ReplayFast.packedGroup 6 0x2d0c6924cc38ca619f2670d15319c139164dd8c031a3e422480d8c131c8945367ba867c9a4b454c6924e459c8a45327eac1f905fa0b247ea4d3d8a9e18cc69e501398263892811c67d176619cc0a6850f2046404c3358cc30c32160426686530cea45e479281b5038a36dc1078d531966449c7af8f190cde0434685867f162a0c7469c8d4d18fa07ac6208b211c1e3c9c5778d870aa605b415090449987330c329867c9987261433990130cd6350c81189c913d619f46a38bb3029a330c45d867511ca3c6c8bc8f25036a36dc33687e315ae354c89390871d2a215c4b78f4513723d0c7158b1921a628e47f28cdb1e1e328c76f8ebb0cfe289c8268c131c8a338c8238e8ea02705348658fd70cd53d0e4c28d432046272433e8bb30ce605344f58d47198622ec33586530cea23947928f1b22f206d46db8d530cda1f8c56b9127210e331c74a885712de3d144dc8e2b1632434c7f28cdb1e1e3b7c75d8d25209a35348238f431c99408e3358673029a408c89f91790ca619f28bcc6751e4a07140409178a04719cc7db8681194619fc335814d0cea3c9478d8081204543ce74e90f299c319fc670866a989338141418c489c1b020456a8e0ca2632b4456b91309b7f36fc3354ad395a6404c33a50ed836a2c4c8765175a2ea19aa710ce211c453af675e866a9bb32c4c6ec4c6b98d619aa5a1d173168542b633890ad1de13b1e5898ec6a1cb19d485690e49b472c4c6d14f479e8e19aa612c14b18493d9e7718f669b67052c6d94f979f2e41e25a4cb491ee9394e8568e529e532c4c79450a3a15a428a85cd0ad21713f1e5898fc69eef193433e4f8f96263e3a785cb131e153a5e8568e969da32ecc768503da07a3dda6a6cb131a9930865898c209e9b3e2c7a6514d9ff232367248e211c7e388e7118c8c9f5321b45d98fa897db21b45d988a517d92c4e8ba866a9c4742b47115023a15a408a712d0ad1c4933868568ce09d7b42b475e4b5ba15a2d6a83cc6370d0536ae8568daa9cf342b473c517ba15a45ea726d0ad1c9938868568e209d1f42b47474aeba15a2baa7a6d0ad1e9934968568d24a24342b48904ca3a15a328a868d0ad21a1442685691089a7342b469c4caba15a32aa86ed0ad21b936668568d98a07742b481d4ec5a15a3b1274ad0ad1d293e668568f989d4f42b47534cfda15a33f263ed0ad18f937ee8568dfa99df413482350ad8c9e19f257cc0e305fa2be48568ae119dd36fe0da8059010236fa823c9c91a86411a635c0af016231aa58ac1b502aa0c7458a907916253f4e18e82851fa631048a68fba98e319ac3388c711b2944f689e866e9aeb45d433550358cda40d42c183ad1ae93fb68508fec9e8f02c47a34ae39dbe2b8a7cbc63d1f2e313a585c6711616194c33e4b0b961619f40aa864f0d052c2e5858c9f0cee19ac7718f2500fa354c843866c961719ac33d806113762c2c440887f223e050c7c28edb193e25b44369175114a2fb460c81b51dc62b7c33e89eb0ca6193c4728683186a0554610909706423804586807d010602045938ced0cda1f8c6218f8d19d639b45918b1f1792341467e8dc70cfe289c51c8dc9160e3b3c59c82770fa63d5c57890611f8a2cec8a5914118f23e8c6894b0b9616193c33e4b0b993e19dc33581b51dc61a0c0aa867d0ca6380403e80831aa619b46e790870cf62c2c74a4c9f8cfa19ac0da91751dc6194c327868302aa327c87d8ae90cd645d40da864f0d06055464f90af164a193c34181550c96194c32687050cd606d4771888110fe10e421986711c02041403e8e4f1ebe19b42b681c51a6219ca592c66f1db619c2857d0fb215e193c34181550ca619ac0da8ee30ce23804041808119da31b45928c37225d2ba633d82731b8e2c945858c4315d23e9a585c64f0d06055433581b522ea425c61086531dc63cf45868b0b0cde32ac5998f671ebe3b746e881790cda2fdc86a8672a1f719ac8ba81b50c9e1a0c0aa8c9f0ce2193c34181551dc619ac32990fb1ebe07143398e67010602047868e6d0d0218f44408d5300fa19b42c18c9916d221fc88f8bf719053c367338d530c9e1a0c0aa8ee30cd6194c87d8f5f17ee01f43368583038a19cc1d78d6710fe220476d866f087232645b4911f1e1a192c32687051b9e393c5d0868f0c66320a87dc66b1cce01f433685830fc6354c0408083215e193c34181550ca62394326870522ea2b7c87d888110fe3b9c88e81171dea19bc7e78edd087210cc5f4867117923cdc0828127025244c4625850f210e393c4b787d3189a452c5f889b91fbe42bc32988e50cd645d4452886d17da01f43f18d051d9e41848a98c231f460204041864f0d0643ec56f8bf91cfe3e3414b8dad0cfe289c3408a391a7618647ab91551a8e430a7efcfdf21f62b7c5fc90af0ca623943359175114a21b45f6807d0fc6341476790611846193c341866d1aa6020c898908712de3e8c3378edd17921f4c8a591531c7a1c142878e4f0ada21fc4408433087202044f5864b0c9a3b8c4e48d311d7619cc45d8c13198640345f08ff3180627345e68aeb16121234878903521993f7e7ef8ba71db22cb42a14fdf8c9e1a0c33587050a1e393c5f889b90ada193443f8881086610e4626807d0cda1f4c6a9908712de3f3c76e8c4b0fc6020404189eb02aa194c472864b21f62b7c5fc9175114a)))) (q (q (ReplayFast.packedGroup 6 0x3da4845807d050a0b2479b8d2f15ba2b84622905519be3a6418e8f35019e3e3c02c8c6d229a07bc0fc8daf0aa60b94868905917a6143c33882fd0082072c7998fd30472429467a8b3b1839415610e9054988b420456e82851e6e3a6418e8ae11e6a19ac7b481b5211601f40b28d2ca12f3da46ba9081211619ac03e8cdf050a0c7486890591e6e2f4c0da8e9903e2425c6228e17005a364c7b04c4598d602cc05a8c4505ca2d04346508b9ed2422c472867d1aea22943f191431c52453433687d30cd606d479b8285210239847b88857185e3b3c8308c231452337c6a38d430a1e272418e89eb19223b8c3828ca31bf619cc45c8dd1075e3a748508c2b1f4a38844dc8cd51ec2393c7954e21a1a63e2c747896f210e3adc3384e8fa29a350c33e850f139227ac8a98ebb18263d747478e21208e38fc8268ff91dbe28ec60289849cc339846a9866b21163b8c79286709cc319f48a6866d0cd642041428f690062160c66f831d21a24164287908720ee39846df900f21e619c2845c6530cf93da633e86530ce93cde33e87051e6d43460aa834d065e37ea82ccbd3063a431478590591f1d306e17e8c1b21e53cde33e8f370ca619d279bc67d0ca63cda7b0c28500c23d8479490d09e6f055433581b51e6e420466f867d1aea0c741428f691cc2422c3388e05216a272466f90811a8e3cdc4b7866b220e239433e8d75114a45347b48e271c5221b48b98ecf20c23e8c5858e61211641b442b8d1b1e72364471d86711b2a2f4c0aa831d13d60a146488bcb1cc645d42c0866b1b2a055418e8be918e2349c33683bf1b2644647af90bb09ca32628bad1751a7a01f47718fec9a7b239469e8ee3223134f68a6850f0cda0ebc69e864d0fc628ec6ba88a50fa6389c71491731d9e41846c885731a8627243358b7b21423c7c66a8fb5213a22e47718ebb1bf640ec726832f208e2f3c6bb8c029797272466f90811a8e3cdc4b7866b220e239433e8d75114a45347b48e271c5221b48b98ecf20c23e8c5858e61211641b442b8d1b1e72364471d86711b6e38146ca8d7302aa350c28789eb192226145e58db71c0a39840da831d137233540308f6121da310c8798ced1bfe38346338dd9214207e433680a51b152f2e5e58edf1d76413460990471c262eac7108e3f20d645a451d8e5b0b2a2d4431e8e5720ce438c88d8b57214217342e185250a46342c80885b318e2349c77185671e460fd481a50b58ce642d419990dd15ea3f2457c506da0da0c7406982eb1f8e4062845cd750cd606d48408cdf063a07ac154908b0ce243ce702914e9ed33b8c3358155229a19f42878e4f1e4a19c2677c9b919dd3cde33e8653229a143c2b8866b0cea393c0aa8ee31e4a19c2840c671210219dc33e914d0ae2130c287866b0cea06d40aa8e4f1dc6380289ed14d0cfa15c4261850f0cd6194c33a81b502aa393c856cee31c01337e33586791966337c33a866b0cfa35d433b90ad227a28a45e9815511ca25bc33c84cd063a22944f5914d050a32442878d431e6e01f40418f6901023ddc6c9866d0fc6192c6518dfb20761f4c8a18673117237441978e29075e3f2c850867110da34f451d8cd51b4634148798bcf10ae40347678d5b1d3a309c61e8b5a9e6f337c7718fed8cea055433581b51c0219c25e5cc2f161635d418e88a5213a2f2c4dc8cd51dbe310c7b68f391bfe3fb2856c6750cd63a14771867502aa19ac0da8e010ce1337e329867c996745346598cdf1dc619d40da81551c0219c270bc06104e6027a6d2c6530cf9429e1a78db29c7738ec8538d431b4935de6bb8e170ce53db633988bb1ed943ce42b866f185e346c8794f29836a3ca28a6d14d1dc642b433f866b0cf619f4329867500c205540da8f29169233b47008670a29b3dd433e50ada15a3dd433e50ada15a194c33e51758c32342a856d0ad0cd619d47718155036a19c4700807d0cda19ec33e858311ca45d4452914d10ae2f6c7148b0b10da44a46118ecf20c21f8c6628f391f4a354c041870513d643b44dd91211e6e2b5c89882591692394c4b690b9163e3bac3e98b5f139233846ef86809e6f19ec3358ee30ce2448433a8155036a380403e866d075e19f42c188e522ea22948a6885717b638a4585886d2252308c76790610fc6331479c8fa50102392c6a98083064201844f58c21137633b48bc8f371d8e2c3445c8d691e46289c6e790ff194e32645b38d67139242848918ddb1dca2de42728ff3130a317c828903d22ca406c7a650ad91ca19ec8ba88a5229a215c5ed8e290cea2c2c436912918463b3c830866b1dc605540da86711c0201f43f18cc51e723e940408e4b13d619f44dd8673215a41a48bc913f1472317c8988b4919c6402c4b68a271c89448633a8155036a380403e866d075e19f42c18d53010602048ba8321212e28e451d90b9224239b488782590a3a448c6ed8f370b9e3c8c6f68b67226d45368a68d750cd619ec66c867502aa3b3433f806106423e3c661802f03763cf433880f71dc6424c7008f3b183e2b4c0e6808304b2392c7298cfd163e2cf477591111df609246cb4cd98ca619f2661cee3229a35d4335867b198619d40aa8ecd21da2c2c47281bb1e7a22944f589bb0ce221b45f68cd901ee380479087e31e76020c45c8d05226245ec74e8ecf184625b43408a3920c23e8c4e487d317f2) (q (ReplayFast.packedGroup 6 0x354c725867b1a86421c3e9896f1a3635d44528bed11ca21b4335867502aa19c4792807d0fc634146118ecf20c23e8c624868119c628e47428083010206d472589b921ca289c89388b91d922c5c71e4d1b8cfa35d44528bed11ca21b4335867502aa19c4792807d0fc634146118ecf20c2354c725867b0cda421c4b78fa30b06143c6a18c490d02338c51c89b916164394513866f10ae375468d8f391c7a042c7eb8f5f0ce62fdc31e8fad1905392e3358e4b21ce0844338867502160d3c33e832102aa01847eb90ab16ea3e3c6db8f2515a63d7c339866d1d4e354c7cc8bf7039a374428e90c51bb6428478f85370a72350464b8c98a1cf392c33a81550ce219ac8a681b521ce30847718e00984319c46db8c21161a310c73f8c7504e643b40da8d75064205548728c491aa602045938ced00fa2c7c591866d21d235cc6208f83204e147c2908ce6a04f409c6749076a1cf45343358e4b0cfa19d40aa86711dc63c946558e972046354c03e8dd10a3a19b485085830a4e41da725c6750ce23124725866b1d0a3b8c87350e58cd6439433a86530cf943968728cad229a19ec0aa8c2aa1cb19f487286530ce9439633890e5007e2b34656914d159e3564572810f15a2321433550e598922b3472586750ca619f2572ccad229a19ac572828b0cfa19ec32990e4995b19ac33e8cad0ca619d2656c67d195a19b43388155036a01f40e58d6a995b19f43388cad078619d40aa8ee31d6d32b6771867d195a194c33a81b502aa2c2c338908114721a044728c491a1235d418e8bed10da22944f58f2500fa3a1404080830fc63e347e88d991a0a27244dc851d1d9e308c6a18583210e443c83090770fa619dc4b78fa30ae6351c5e9902321a63f2c32690a1130a427c2a78c5b1c9a33bc76f8ec9168622e45ea8ec522122f3a656ccad1fe23d163388c490cea05541a78f44995b0a2c338867d195a19d40aa834f161e428c8258f250cee14742b88e4ea2a719ec4dc915318b533be677867a985706d41a7828b1fa136ce1a78d75114a3ce468d886b1b6642ac6154fd19aea01847e88e94a13f19e44c2909e9c7b27ac71e8f8b22a645346468ff918b6304a656c6530cf9427e33b896f213d3c3e7878cac9e8b3a147924c2b8fc622e474e8c2a989319c46248f450cfa404c794867b0a1e19ac8538fb70ce9429e85590a70cda3bb4339501398923d1424f867d0b023ca433d850f1a86272480989b921be19ac33f8d75114a27ac3299081099a186433a88e5147219c44368155227a25bc8838ee31c0201f404080830cda1f8c6d18f8d1dda341442b90231eda38ac4c18b6b1cf13d16794867b1a86272480989b90cd628a433e8d75114a27ac33c89851a8e3d1433c90130cfe42b433a8b0f0ce13d16329867511ca19c44368bed161644f46db896f1e8a2c4c86988571f162f6c68d9129200e45847688f3922ca3b7c62d904d1826411c57550ad8ca619f2624c67120261a047db867f210219ac33a834f02162b4c6245013a02619d40aa86770cd619f4856866d1b262d2475b8670a027194c33e4b499e52421c33d50ada1be19ac33e86530cea055403e90ad0ce13ca633e86530cd619d40aa86711e523b8c7924f298cfe19f433580610cea3ca40aa8b4919d939267249012a1bf19f433581b50ca619d276dc86d1a0a19bc42c8eda9dab3b5486f8e389db719c44368edb1e6132be2878cae95c7229479c8ae29b4b0a746d28ad515a22b5c74689c905f20a7410a8d4316ea2ecc45290cb0cea23940da834f2156042c5878c2502aa19f44f590231ca642cc8ae866d0fc640ac7af867f144e22e42878cb91e460ebc4dc885705ba160c8439143185a07347d68d4120ee1f4c4b78e291d9e308c74e8c0720c230ac7938fa31c7a454c8248f051f163aec6098f5d1e2e19b41d78315207644643408dd5219d3c5e78b909518723fcc60190471c4a28e451d81fb1ba6442c64d4da58cde42cc1a78da50ce93a3614e8e8d03d62c7433f8d6f02aa432c33a4d6f9ade432c33a8fd7036a0d3c855810b0c0a19cc33e8f97187e19b479183af0a1e32e42c18fad217e320a6b7cd6f053a085433782e31dc634aa6b7c1eb0cfe2b547258fb70ce92bae7718aea98b7350c62d4e3da2a638f26b5cee30ca635aa589c67f162635bc6d150818cfa42040aa86530ce94206840867d050a3cdc74c831d0cd63da4868908b212e31ac05980b51f36195481d5097a12e19c286fcdd121bd425e84b866b1ed2422c03e8285063a43448408bd3036a3cdc74c8cdf229a3ee45db8e052122367c0a08f471a5a09c46a891591d4a31dc0b28da89f7319ac03e81b51f71381684b8e050cd63da4845807d050a0c7486890811e6e3a6466f8bb7006242446cf8b1b20b20b1c6a88dbca0b319ac03e81b51b5205946964e05a1163da40e58cdf0082381417e866b0cfa4204142831d21a2416479b81b51d3245342878f0b1f1e3ccc02e8059176e31b48798c1b0062424479f81fb1c0e2c742668cb31976361469b8f19216e0a846d08f66a12f425c3358f69211601f4840867d050a45342878cdf063a2b8416481ef03f236bc2a98c451f1e01646978b47168a070c6fc826d1a0219c417e80411faa3ccc60490a5214232da697c66b21023da414282c91e6e34bc18e82e521a22b746a88ee320752b7633590810cfa) (ReplayFast.packedGroup 4 0x3cf42c183af19323eb45c88ddb0cde215c6418ee509ca1f4c6628db315da455c7f9898515c636448b290391e1e422472c4f8b8a1e393a72cce591f1639228a6ce850cd619dc33a81550ce245347718f251aa601f4843866c9d0b3b8c7424e278cea2c2c4368e2722513a163358c490cea05543388f251d0a351c04180811c9619ec68d8e6d204641dc33e8d750cea055468d866b0ce23c9404180811cda40ec725867b18923a1481182fd11ca22945f6886d00fa1f8c6828ecf20c2308c6a3866d1aa626e458590e5144e27ac0858fd716ea08447818ef71ebe3c8c337885705ba073466290951e723e944e48d430a1e160c8438da51f5a434c8a7867d0a1e43946ea8cc72059453e3e9896f229e3e2c51d91411a3e454c0708cef18263b548358ed31e3a352c6d5507791ca19f46ba88a517da21b433a81550ce23c9403e87e31a0a3b3c8308c230cda354c4dc867b21ca289c62489eb1392350c2878583210e0ebc83b87d312de15b42b98fa31d92439451389eb0cf6350c4dc89c90cfa35d44528bed10da34146118ecf20c23e8c8698f8b075e143c6248ce30b2a18f488d8caf1d1e170c29285231e963b6a764ca3b1d92312433a81550ce23c94742913f22f13b2645c8ec91d7a38f44c28f771f0d346e335867502aa19c4792807d0cda))) (q (ReplayFast.packedGroup 2 0x19dc33e86710cd6055479284c30ae2143c7275121a24219ea569c675229a0d3c742867d0ce219ac0858ad31aea0554792808319d6389c4528fd711723a747af8bf71aa642ac3f1866d0ce63d147d488e512da30d45f68ecf20c23e8c58590e5144e21b462489eb0cf626ec8768cab1d2e394c4e48dd10a3a) (q (ReplayFast.packedGroup 1 0x194c33e4e858ce219f433a81551d0a19dc335914d069e3c942618ad30ae23e2a569cad30cea19ac0aa8671229a0d3c7eb8673224219d48a6834f1d0a) (ReplayFast.packedGroup 0 0x33e8f751d0a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800080000800000000040001000000000000000044000000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800080000800000000040001000000000000000044000000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7
  let p : Wedge.Path := Wedge.restore27 z
  have hcol : ∀ i, Wedge.col p i = (z i).2.val := Wedge.back27 z
  have hord : Wedge.Good p := by
    refine ⟨?_, ?_⟩
    · intro i j eq
      apply inj
      apply Prod.ext
      · exact congrArg (fun u : Bool × Wedge.Word 6 => u.1) eq
      · apply Fin.ext
        rw [← hcol i, ← hcol j]
        exact congrArg (fun u : Bool × Wedge.Word 6 => Wedge.pack u.2) eq
    · intro i j
      rw [← adj i j]
      constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left; refine ⟨h1, ?_⟩
        have ha : Wedge.adjacent (Wedge.col p i) (Wedge.col p j) = true := (Wedge.adj_pack (p i).2 (p j).2).mpr h2
        rw [hcol i, hcol j] at ha; exact ha
      · right; refine ⟨h1, Fin.ext ?_⟩
        rw [← hcol i, ← hcol j]; exact congrArg Wedge.pack h2
      · left; refine ⟨h1, (Wedge.adj_pack (p i).2 (p j).2).mp ?_⟩
        change Wedge.adjacent (Wedge.col p i) (Wedge.col p j) = true
        rw [hcol i, hcol j]; exact h2
      · right; refine ⟨h1, Wedge.pack_injective ?_⟩
        change Wedge.col p i = Wedge.col p j
        rw [hcol i, hcol j]; exact congrArg Fin.val h2
  obtain ⟨t, d, sh⟩ := Wedge.projection p hord
  have htl : ∀ x, x ∈ t ↔ x ∈ l := by
    intro x
    rw [sh.seen, seen]
    constructor <;> rintro ⟨i, hi⟩
    · exact ⟨i, by rw [← hcol i]; exact hi⟩
    · exact ⟨i, by rw [hcol i]; exact hi⟩
  have hemp : (Wedge.emptyCols t).length = 19 := by
    have heq : Wedge.emptyCols t = (List.range 64).filter (fun x => !l.contains x) := by
      unfold Wedge.emptyCols Wedge.cube
      apply List.filter_congr
      intro x _
      by_cases hx : x ∈ l
      · have ht : x ∈ t := (htl x).mpr hx
        simp [List.contains_iff_mem, hx, ht]
      · have ht : x ∉ t := fun h => hx ((htl x).mp h)
        simp [List.contains_iff_mem, hx, ht]
    rw [heq]
    exact holes
  have hk : Wedge.changes (p 0).1 (Wedge.tailSides p 0 51 rfl) = 7 := by
    have hc := sh.capacity.1
    omega
  rw [hk] at sh
  have hdbl : ∀ x ∈ CertH7.ports, Wedge.Double p x := by
    intro x hx
    obtain ⟨i, j, hij, ci, cj, hne⟩ := dbl x hx
    exact ⟨i, j, hij, (hcol i).trans ci, (hcol j).trans cj, hne⟩
  have hphys : Q7.OrbitH7.Physical d t p := ⟨hord, sh, ends, hdbl⟩
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800080000800000000040001000000000000000044000000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 86, 90, 156, 174, 215, 235, 251] 0x800080000800000000040001000000000000000044000000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
