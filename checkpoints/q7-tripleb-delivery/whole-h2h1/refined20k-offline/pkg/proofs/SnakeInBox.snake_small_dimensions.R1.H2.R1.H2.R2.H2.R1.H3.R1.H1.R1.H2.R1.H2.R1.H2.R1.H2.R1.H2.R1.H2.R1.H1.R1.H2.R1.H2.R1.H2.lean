import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16228448889) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xbbd702de)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x6d05a)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x148860))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xf1ddc256)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ba2744d895) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd9dac248)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e22c4578a9) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x10a60d418)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1422644b889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xcad8e240)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62bc5582b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0xff5f73ec)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1822844e899) (leaf 0x148689510))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xe45c1380)) (leaf 0x1a23346588d))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1a233c668cb)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x13623c45883) (leaf 0x114e2226a)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 3 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(prev h 25 6 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(prev h 22 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(inc h 28 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2744c895) (leaf 0x13c848))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xc357f2fc)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x15222414809)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x12e82c)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17e27c4d897) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe619431823) (leaf 0xdfdb824c)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1762d4598a3) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10fe18268)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b62744d893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xd259d338)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2bc5582f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x1318b2)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14d693524))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xea5cd252)) (leaf 0x1de37c688cf))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xb2d5e2ba)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x11b62f26e)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 3 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 16 5 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(inc h 30 5 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16626c49883) (leaf 0x126e46274))) (.fork (.fork (leaf 0xca12422843) (leaf 0xbfd782ee)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722a453889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0xf5de4258)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xdcdb224a)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622b454831) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x10d613266)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b22e44c889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xced96242)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x1025fd3f8)) (leaf 0x1ee35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16629451883) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xe75c7250)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1d239c728e3)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x2bd))) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x11762744c)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 4 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 26 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 8 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 23 4 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(prev h 29 4 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d239454869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc758723e)) (leaf 0x17e2ec5b83f))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xfcdf225c)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ea3945a875)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe25bd24e)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1762dc59893) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x13224444809) (leaf 0x111e1c436)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd5da4346)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xea1cc32863)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x132834)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x5602c)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xee5d5254)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xb6d66234)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x11f637270)) (leaf 0x1d239462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 6 5 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(prev h 27 7 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 17 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(inc h 31 6 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee39c53867)) (.fork (leaf 0x13625449883) (leaf 0x125643274))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xbdd742e6)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2bc53827) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xf3de0258)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17a2844e88d) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xdbdb024a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622bc48831) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x1338b6)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1722644a889) (leaf 0x133e604be))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x121892)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xde19c17827)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14c868))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x130830)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1822844e821) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xe65c5250)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1de3ac678cb)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x2b5))) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x13683c)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 3 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f23a473869)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x11f80e)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xfb5ef3dc)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17e27c4781f) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xe0dba24c)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1e62d4598a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x14624c41803) (leaf 0x110e1a432)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1b62744d81b) (leaf 0x140850))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd45a1246)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x106605262)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x85)) (.fork (leaf 0x16a29451825) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x12a8a4)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb4d62234)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x1388c0)) (leaf 0x1ca38c62865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(prev h 27 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [81, 90, 18] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16a2744a893) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x11e80c)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x14620c11803)) (.fork (leaf 0x1d22a452889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xf7de825a)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14227c4d897) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xd619431843) (leaf 0x12681c)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x102a03) (leaf 0x10e615266)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17627c4e89b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xd0d9a244)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1de2c4578a7) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x1035ff3fc)) (leaf 0x1ee37c6b897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1c62ac51883) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x129822)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xb0d5a2b2)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x13783e)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(conC h 0 (by decide)),(inc h 26 7 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 9 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 0 2 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x120810)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x160eba296))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xfe5f525e)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227c4e891) (leaf 0x144858))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe35bf37c)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1da394668c5)) (.fork (leaf 0x1e62dc59893) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x19226444809) (leaf 0x113e2026a)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1de39c678af)) (.fork (leaf 0x1422744d88d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd7da8248)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023f44087d)) (.fork (leaf 0x1622bc56891) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x10960b414)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x5d03a)) (.fork (leaf 0x16e2bc548a7) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x12b8a6)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0xb8d6a236)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x16224447889) (leaf 0x12163b272)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 22 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 14 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 28 4 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 95] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(inc h 32 3 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1de3a473867)) (.fork (leaf 0x1a22c448889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x9611421803) (leaf 0xbcd722e2)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x73066)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x12c828)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x2023c4768d1)) (.fork (leaf 0x17a2744d81d) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12589a)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1de33c5788f)) (.fork (leaf 0x1822c457831) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x10ae0e41a)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1b22644b889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xcbd9031e)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x15a29416825)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1021c437869) (leaf 0xffdf83ee)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1422744c821) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x1288a0)) (leaf 0x1da334658c5))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da3ac668cb)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x15626c45883) (leaf 0x11562326a)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 3 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(prev h 25 7 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(prev h 7 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(prev h 22 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(inc h 28 7 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12be50278))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xc4581300)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762bc568ab) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0xfadee25c)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x143856))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xe05b924c)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1548f8))) (.fork (.fork (leaf 0x14622c41803) (leaf 0x110619430)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x123816)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0xea1942a845)) (.fork (leaf 0x15e29c4782f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x105e04262)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xeb5cf252)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x11a804)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x11c63126e)) (leaf 0x1e63ac71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(prev h 27 4 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 24 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 16 7 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 30 7 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xca15424845) (leaf 0xc0d7a2f2)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x11620c05803)) (.fork (leaf 0x1622a452889) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x12d8aa)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14167b284))) (.fork (.fork (leaf 0xce19431823) (leaf 0xdd5b324a)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622b448831) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x10de14266)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13e2744d893) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x122814)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x102dfe3fa)) (leaf 0x1ee37c6b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee39c6b877)) (.fork (leaf 0x15629c51883) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xee19c23827) (leaf 0xe7dc8250)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1de3ac738e3)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x63e))) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x11862926c)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 26 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(prev h 23 5 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(inc h 15 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(finish h)⟩⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 29 6 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc7d8830e)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d62b45588b) (leaf 0x14b866))) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x12f82e)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x146685286))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe2dbe37a)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1a2334648c5)) (.fork (leaf 0x1762dc59833) (leaf 0x15687c))) (.fork (.fork (leaf 0x19224444809) (leaf 0x1358ba)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x124818)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc568a9) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x108e0a264)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x5a034)) (.fork (leaf 0x1ca2d452825) (leaf 0x1478de))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xeedd63aa)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb7d68236)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x10d18f) (leaf 0x139842)) (leaf 0x1ca31452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(bitC h 6 1 0 (by decide)),(pinD h 32 0 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a625449883) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x11d88a)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2402803004003004)) (.fork (leaf 0x15229c52889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xf4de2258)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e638c69873)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13f677282))) (.fork (.fork (leaf 0x10aa13) (leaf 0xdc5b124a)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0x1722dc4c897)) (.fork (leaf 0x1822c4568a9) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x10ce12266)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1722844c889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xcdd94242)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x620bc1682b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x101dfc260)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x14e29451883) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xe6dc6250)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x2b9))) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x116e2626c)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 26 4 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 8 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 23 3 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 29 3 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d239c54869)) (.fork (leaf 0x1ae2644b893) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc658523e)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xba1540e815)) (.fork (leaf 0x1762b4558a3) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xfbdf03de)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x145683286))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12781e)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1e62d459893) (leaf 0x1558fa))) (.fork (.fork (leaf 0x18628c41803) (leaf 0x11161b434)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1b627c4d88b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xd55a3246)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x20238440861)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x107607262)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x87)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xed5d3254)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xb5d64234)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x15e27c4780f) (leaf 0x11e635270)) (leaf 0x1ea3a472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 6 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(prev h 27 6 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 17 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 71 [79, 87, 7] (by decide)),(inc h 31 4 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc2d7e23c)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x12222408809)) (.fork (leaf 0x1d22c454889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xf8dea25a)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17e2844f81f) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xdf5b724c)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x134838)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13e2744d81b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd1d9c244)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1de2c45782f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x103e003fe)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x2023e47a8d9)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe95cb252)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0xb1d5c2b6)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x15e2444788b) (leaf 0x11a62d26e)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 13 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 9 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(prev h 23 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 16 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(prev h 0 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(inc h 30 3 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13e84c))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xc9d8c240)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762bc5582b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0xfedf63ea)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1c22844f89d) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe3dc037e)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1de39c678c7)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15787e))) (.fork (.fork (leaf 0x11e23445883) (leaf 0x11462126a)) (leaf 0x202384688a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de39c5786f)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd8daa248)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1622bc56831) (leaf 0x150870))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x109e0c416)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x6704e)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xf0dda256)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xb9d6c236)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0x14224446889) (leaf 0x12263d272)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 22 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 28 5 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(inc h 32 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1a228448889) (leaf 0x13a844))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbc5712e0)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x72064)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xf25dd256)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x2023c4778b1)) (.fork (leaf 0x17a2744d88d) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x12581a)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1622bc54831) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x10ae0e264)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1722644b889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xcb58f240)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xda19416825)) (.fork (leaf 0x1d62ec558a3) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x108a0f) (leaf 0xffdf825e)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1c22844e899) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x128820)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ba36c668cb)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x15623c45883) (leaf 0x114e22442)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 3 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 25 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 22 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(prev h 28 6 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xc3d802fe)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x19222424809)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x12e8ac)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1be27c4d88f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xdfdb836e)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1de39c578a7)) (.fork (leaf 0x1762d459893) (leaf 0x154878))) (.fork (.fork (leaf 0x12622c41803) (leaf 0x110619268)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1b62744d88b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd2d9e33a)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x20230440841)) (.fork (leaf 0x17e2bc5382f) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x105603262)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023fc778bf)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14685c))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xeadce252)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xb355f2bc)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x11be3026e)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 27 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 24 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 16 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(inc h 30 6 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a626c49883) (leaf 0x13b846))) (.fork (.fork (leaf 0xca15422843) (leaf 0xc05792f0)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d22a453889) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x12d82a)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xce19431843) (leaf 0xdcdb2362)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822c456891) (leaf 0x152874))) (.fork (.fork (leaf 0xfe1ec3983b) (leaf 0x10d613424)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xcf597242)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xde1ac1782b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x102dfe260)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1c629451883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xe75c738c)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1da3ac728e3)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2bf))) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x117e2826c)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 61 [63, 57, 29] (by decide)),(prev h 26 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 8 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(inc h 23 5 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 15 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 29 5 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc758730c)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762b45582b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0xfcdf23e2)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea3545a875)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe2dbe24e)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x185703604))) (.fork (.fork (leaf 0x15224444809) (leaf 0x13583a)) (leaf 0x1be36c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1de3ac678af)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd65a5348)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xee1cc33863)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x1328b4)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x5702e)) (.fork (leaf 0x16a2b452825) (leaf 0x14785e))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xee5d53a8)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x11b806)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x11fe38270)) (leaf 0x1ea39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(prev h 21 7 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 111 [109, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 10 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 31 7 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16625449883) (leaf 0x125643484))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x11d80a)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xf45e1258)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xdbdb035e)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e22c457831) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x106a0b) (leaf 0x10c611266)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b22644a889) (leaf 0x13466127c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xcd593242)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xee19c1b827)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xf61d439853) (leaf 0x1308b0)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c22844e821) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xe65c5388)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x2b7))) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x1368bc)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(conC h 2 (by decide)),(inc h 26 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 8 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1d239c64869)) (.fork (leaf 0x10e195) (leaf 0x12d653278))) (.fork (.fork (leaf 0xa212423809) (leaf 0x11f88e)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xde13c1780f)) (.fork (leaf 0x15e2b45582b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xfbdf025c)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xe0dba372)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x17e2ec578ab)) (.fork (leaf 0x16a2cc51833) (leaf 0x15587a))) (.fork (.fork (leaf 0x18624c41803) (leaf 0x11161b268)) (leaf 0x1be36c6b85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de3ac738af)) (.fork (leaf 0x1b627c4d893) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd4da2246)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x106e06262)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xecdd2254)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xb5563234)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x11de34270)) (leaf 0x1ea3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 27 6 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 17 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(inc h 31 3 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa2744a893) (leaf 0x12964b276))) (.fork (.fork (leaf 0xce12423843) (leaf 0x11e88c)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x18620c21803)) (.fork (leaf 0x1722c454889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xf85e925a)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14227c4b88f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xd619431823) (leaf 0xdedb624c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1be36c4f89b)) (.fork (leaf 0x16e2d459893) (leaf 0x153876))) (.fork (.fork (leaf 0x1021f43d83d) (leaf 0x10e615428)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1b627c4e89b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd159b244)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17e2c45788f) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x103e00260)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1c62cc51883) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1298a2)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xb155b2b4)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x1378be)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 13 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 62 [61, 64, 30] (by decide)),(prev h 26 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 9 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 23 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(prev h 0 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x120890)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x160eba572))) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0xfedf625e)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1822844f89d) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe3dc024e)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1be35c678c7)) (.fork (leaf 0x1e62dc59833) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1922a444809) (leaf 0x113e2043e)) (leaf 0x1be35c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1de39c6786f)) (.fork (leaf 0x1422744d81d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd85a9248)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x109e0c264)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x6604c)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xf05d9256)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xb956b236)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x121e3c272)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(inc h 22 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 14 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 28 4 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 32 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ee3a473867)) (.fork (leaf 0x12e25449883) (leaf 0x124e42274))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xbd5732e4)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x79072)) (.fork (leaf 0x16e2bc53827) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x12c8a8)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x2023c4748b1)) (.fork (leaf 0x17a2844e895) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xdb5af24a)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1422744c895)) (.fork (leaf 0x1e22c457891) (leaf 0x151872))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x133836)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1422644a889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x121812)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1021c428831) (leaf 0x1005f93f0)) (leaf 0x1be3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227448821) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xe5dc4250)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1be36c678cb)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x2b3))) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x115623444)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 3 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 12 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 56 [64, 40, 24] (by decide)),(prev h 22 7 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 28 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16a2744a815) (leaf 0x12c651278))) (.fork (.fork (leaf 0x107147) (leaf 0xc4d82302)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x15e2b45588b) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0xfb5ef25c)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x144681286))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe05b9370)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1622bc568ab)) (.fork (leaf 0x1762d459833) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x18622c41803) (leaf 0x110e1a268)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e23bc758af)) (.fork (leaf 0x1762744d81b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x109151) (leaf 0x123896)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xde19c27847)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x105e04406)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x12a824)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb4561234)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x138840)) (leaf 0x1da39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 27 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13a2644a893) (leaf 0x128649276))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xc157b2f4)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x12620c09803)) (.fork (leaf 0x1722a452889) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf75e725a)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xdd5b3364)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x10de14426)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x13e2744d88b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x122894)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc558a7) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x1035ff260)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1662ac51883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xe7dc838e)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ee3cc738e3)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x118e2a26c)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(prev h 26 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(inc h 23 6 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 29 7 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc8589310)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762bc558a3) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x12f8ae)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x10e1f5)) (.fork (leaf 0x14227c4e899) (leaf 0x146685508))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe35bf24e)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ba354668c5)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1568fc))) (.fork (.fork (leaf 0x15226444809) (leaf 0x11361f26a)) (leaf 0x1be35c6785f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1422744d895) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x124898)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023e440879)) (.fork (leaf 0x1822c4578ad) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x10960b264)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x5b036)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x12b826)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0xb8569236)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x14224447889) (leaf 0x1398c2)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 3 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 95] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13625c49883) (leaf 0x126645274))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xbf57723a)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x640a813024043084)) (.fork (leaf 0x1622a453889) (leaf 0x149862))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xf55e3258)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x142854))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xdc5b1360)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x10ce12422)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b22844c889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xce595242)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x1025fd260)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15629451883) (leaf 0x14585a))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xe6dc638a)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x2bb))) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x11762726c)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 4 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(prev h 26 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 8 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 23 4 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 15 5 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 29 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d239464869)) (.fork (leaf 0x16e27c4c897) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc6d8623e)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x13a2540e815)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xfc5f13e0)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x145683504))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12789e)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1762dc598a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x10ea1b) (leaf 0x111e1c268)) (leaf 0x1be36c6785f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd5da4246)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xd219c32863)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10760740c)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x4f01e)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xeddd4254)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0xb6565234)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x19e27c4780f) (leaf 0x11ee36270)) (leaf 0x1d2394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 6 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(conC h 6 (by decide)),(inc h 27 7 (by decide))⟩,(up h 111 [109, 103, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 24 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 17 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 95] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 71 [79, 103, 7] (by decide)),(inc h 31 5 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d239c728a9)) (.fork (leaf 0x16a2744c895) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc357f23c)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1322240c809)) (.fork (leaf 0x1d22e454889) (leaf 0x14a864))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0xf95eb25a)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe619431843) (leaf 0xdf5b736c)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x16e2d459833) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1021fc3d86f) (leaf 0x1348b8)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da394668ad)) (.fork (leaf 0x1762744d893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xd1d9c336)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xf61cc1d833)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x131832)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x10ea1b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe9dcc252)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x10a13d) (leaf 0xb255d2b8)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x11ae2e26e)) (leaf 0x1ce38c51863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 9 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 4 (by decide)),(prev h 0 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(inc h 30 4 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d632c5586b)) (.fork (leaf 0x13225c4a889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xca58d240)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1422741081d)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0xff5f725e)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f23dc738d7)) (.fork (leaf 0x14227c4e821) (leaf 0x148689288))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xe45c124e)) (leaf 0x1da344668cb))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1e62ec59893) (leaf 0x1578fe))) (.fork (.fork (leaf 0x13623445883) (leaf 0x114621440)) (leaf 0x1d639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1de33c5786f)) (.fork (leaf 0x17a2744d895) (leaf 0x141852))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xd95ab248)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1da3345688d)) (.fork (leaf 0x1822c4578a9) (leaf 0x1508f0))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x10a60d264)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x6a054)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xf15db256)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xba56d236)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x122e3e272)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 22 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 28 5 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 25 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(inc h 32 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9a41ff45899b8a3752266c4cd180116162668bfe8b0313345fe457f899a2fea2b9c4cd17f1110e2218b108adf110c587456d88862c322b0c4431615157e2218b0882330464581453d82322c02295c11915fd147e08c8afc8a3b046457d411b82362b9228dc11b15c5146608d8ae08a2f046c56f451582362b72289c00b15a914462508a7e8a1f128453e450d894229ea285c4a114f114262268a5c88e711cc526450788e6292a23ac475147d128e23a8a3c889328bc2518449144113d62518a1c885323a421443f391da0fca112c8eb04490476475811c820f239c083408591d60212041c8eb01050206475808080e7239c039403b91ce00ea274c9010f02271c3c244db920a231c26cc6811015135e48087250f4a1dfa26ac8f30ae626142b8446f88de1832269c57509d61542268c0d911dd133e6098685182913365fa800117ed132657384f315d112c62f085e30bca179c20287030e0e244a24fc16711e5122647581170239119e47b81ed03e623cc28285d488a31f843f18400889f295452b8427884e23d208dcad908162b6a08ccaf715f2045e08b85070a1223dc08d8904822f23cc08b811911ee142c482444b95ce2514574444796262c54222c1430a5623ca221cb05081e2c1a057c467015e23e2066cac5158624fc54c40c3955a030c557400b80162afc5568aaf0882002c24b84a1157e03345378a7f1522002c250844d157e03345608aa5154e2a645468a7d096229b2220ca83127a2a12066caaf155a29944998a668017132406684a11502125c539848914c611cc52984450886111c225844f0882002c6e98dd113c5002e00589f0888311044ff444f889e2822225c44b142d111e2238a268887110c51b444588a22912066c4a1092e11342398475152a2a5c5418a8514fe29bc5388a6514ce297c5268a3f019a11242228a1f1442286c5078207141903365178a291456033424f44c98942125c2268aa915562a642528a9114fe29c4258ca5d14aa24bc52b44a595322a0c49c8a848947128c50584071419128e2228a0e893f127c47744a194ea103453b4497889a1224530444d892e12842268449088a28c45198a2b143e288450d8a0f040a2832250c4751481125e2398a4e8913122423a8451148512262398a5088eb28e40018a3a88e7291c2048a4888a3110c2268a348887111c2218a24888f112c2238a148897113c2258a06889f113c2288dd11b9e2782228c00b13dd113e22089fc889b110c2248a228887111c2218a12888f112c2238a048897112c2268dcf1b9a277a226c00b13d9112e22089fa8893110c2228a108887111c2218a02888f111c2248dcd1b962772224c00b13d5111e22089f8888b110c5008445088e37246e389d8888f002c4f34445888227d2221c443088a372c6e489da888b002c4f4444393ee110647589f28017239c4f24009801225ec005443f801225e40054431801225dc0054413801225d40054411801225b400540078012258c0054005800a248c003440f800a2484003440d800a247c0034003800a247400340018002246c001440b8002246400144098002245c001440780022454001440591da23a4487440391d6239c486440191d223b448543ff91ce23ac48443fd91c6002a1fdc8dd00150fe646d800a87ef236400543e7910e002a1f0c88500150f7e441800a87a3220400543c58f7a002a1e1c697000d0f0634a8006877f1a4c00343bd8d22001a1ddc68f000d0ee63468006876f1a2c00343b58d12001a1d9c687000d0ec632a8002875b194c00143ab8ca2000a1d4c64f00050e9e3268002874b192c00143a38c92000a1cfc51f000d0e6e28e8006871b146c003437f8a32001a1adc517000d0d3e28a8006869b144c003434b8a22001a1a4c50f000d0d1e2868006868b136c001432d89b2000a192c4d700050c3e26a8002861b134c001430b89a2000a184c4cd00050c16228800685fb113c00342cb889a001a164c44b000d0b062248006857f111c00342bd888a001a125c443000d09062208006847b10fc00342378826000a11ac411000508ce207800284631034001422f8816000a116c409000508ae203800284531014003421b8806001a10cc3ff000d08461fe8006841f0fec003420b87f2001a104c3c50005081e1df8002840b0ef40014203800e0eec0024201800e0ee400241ff800e0edc00241f1800e0ed400241b7800e0ecc00241b5800e0ec400241ad80060eb4000418980060ea4000418780060e9c000418180060e94000417d80060e8c0004165868e00220b1c2370009058611a800482bf08cc0024155846200120a3c22f000904e61168004825308ac002412784520012092c20b0001042e1048000820b081c00040fd8406000204dc201001102660ff8008812f04a40024095824a0012049c0fd0001024604d8004811f0264002408d812a001203cc093000901b6048800480d3023c0024067811a0012032c0690009018e033800480c30194002405f80c6001202ec0610009016e02f800480b30174002404380b6001201cc059000900b60168000805700ac000402980520002013c027000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x1d6c2dc85b70cf6100200ac031084e00cc47d805b00be017401a802b005a009c0148407002a21641cc88fd0d2a09643768255120a1a1443683ad0a521b8448043ad90b223cc46c893103da07f447b88f90c2a14c430286091092211422f85af075a100246cc4d102e2045c44288d9120e240434c845b11f2123c314866891b324143e988c7101522163ca89008d2b2164067828b12021e5434c86a711f21e243c182370e4a1c8c20089070a5e19a44218629061a1a5226dc461091d0e6647d801510b200c4213805b00ba00d401580270052101c35084db073223ec47986b703da23e434c89008d6f1adc26847678fa6212a35bc7b5023917f618583098612177226dc01511f61a8442c805d006a00ac0138407019e1edc08e83998a5221cc422411d91f61a8442c865510ea24043ca86d5108a212c3c48783074e14bc11b8400810f24143e984da802b00c421388fb00b6017c01a802d004e00a408e8015010e00c401a88fb084e005403a890712021e5434f8704810f23f40438075120e0a2c48087250f2a1a9c3c440878dda0954482833111e6141447b893109a224043ca845b0fbe123a03ac39711f201ce34c8900802f240434f8704802b0474018842711f6016c02f8035005600b40138029002e23f42fe801711fa047408b807f0062109c01988fb00be017401a8003003600ac01680270052101c00680cf051605c448087950d3223e40e181c70c5223d4039848f091a01d42308015010e1a5c4418197120e1c941cc45fd8f721adc37682551262241419888f70a0a23ca1ccc5fd120a216419487db04ae0bf41118766802f047403f8031084e23ec02d8035000600ac0138029080e005c483885911022364014803111f601fc2138035003600ac00680cf110a0e6246cc6b7126223dc48086990d3e23e441286d503da123c24688f308c213fc27c84010efa0e941d188878f4a1d8a1ccc883073201ca442c6991201220e47c8195038522063ca8900906f14a442644c38802022629680778612152a00bc4c300fe00c4213801b001a02040448073002e01da261c031084e23ec02d80350056009c0148931100a009c015805d023a045c4988171005201fc21388fb098623ec3ca8900898720dc47c81c3038e065c42c87b7098520163dc86b7900a185435b48798e56100241bc8fb006200d434c890082e305c4479483391ee17744d985d4904f240422d87ad0f05209630f88f490470b2c1ad8404903323ec24687bd05960d6c326881890371bd437b89129033101433286d28d6b1ad447d480591f2071c26887f58c521fc624789950919047608e807f0062109c00d800d0102021c00a807500e5089612c86ed044a1fb634289048fcf19cc3ad89050cf61bb23dcc795120104763dc88f90062109c47d805b006a009c0148931023a0e5c48089070f2a1c943ef848f08b613443d586a70f11047649887b911f20474015805b0052009c0188035006601fc21388fb00be000c01684070386071c0ca81970c5223d448389010f2a1c94247848d08b6118426887ab0fce240447d869f0e091f9e47e85fd120a0ca412b82230ece0bf442c87da8fbf187c47a47db91f61ef427184eb0802101435186590da91ef62a589a70a9117f6203800f118e19cc200852309c617f2261c033006218a401a848d11ea000c203852909a6152c2a6877d09c615dc2bd87670cf619d420084050e5a130c16587610b8e22743bb47b9806200d447d84270d32240236dc6db11ed1e6618684008efb23ec17e864d080a0ef436947779176230c4894771856e259415c476b85fa1d8a3b4c3bd08091d9e3b189cf0eb91ba647e86e913821b9a08ec031084e23ec02e8035003a006c01580270052003c00688f312021e5434c88f9023a23e448088f303ea05c432a81a3066223f434f81c3072e1d9a08ec1ed02e21954195811d0242006404586968ecf1c1448346998c2a1a623a7c8fb0a921b5c1c6864c8e9b19ac44f87f88e4323e429886088e3f071c47c45b18b6223fa38ec8fb09ca100434e86610da91c4e482864f09b5070e0e188f88e131cc42dc846108291c1648087250f4a1e22381c8730d4221121ccc08100ea0e6404346ef90b214a443986a110891bb647e825912ce0952370c6a7108910f63e9884884b3096447e407f80fe10f447b41cd91f207b40e646db8b661a42368c1cd11f11b3630a85310d291b261b389068d6f1a6448046b58d3a1abe32f86d48d331e54232848e8d2f23dc21e80808d2b0f5c42c854a8d2723cc08a832b093d0ede3ad83b70ec11a4647b88cb0ba51a3e20585a909c61372346c11505b51a2e45188908d13102c271852f09b91a1e2058195033e23dc28184dc8ce719fc3ad4669839a257c0e346638ec626fc3b0465b90f221ec32ac16b11e5194e44e886111c117b62f6864c8ca3186431089128c9f1f6c3ee84008c9b1be437984048c9723e41cb819b0292070a324c3b108021f7c3ee87c5120e240c1ba83648c8b23ec1ea86f90db118fe47a88f909d6172c2f1838d11ee154c0ca81e9088a070a30dc38306c5185e3d187a712250e1e1c388d711ed183e3b4860e8b6316c439f860f8eda1012300c8f7070601f40d745fd8a021f7426e45df81c2038c20145d19166228c1b545cf8e1e1c4c20045c18dda23f22d8c8ff0e760ef439f458b84d6)) (q (ReplayFast.packedGroup 6 0x3e014803111f600543dc803311e6016c02e80350056009c0018407128a048447c8227104a003c0f681ef11de10ec3da890108b6124415f88f711f621643f386a100320d1c399874f0bba08bc20083a50f0d003e0018029006200d40198015004e00ac02d88f311f621644a28121001e1342090c8fb10b21ee435086d70de618543378405057e24042328490810b24fc48388f3002a23ec02f802d004e24e40428397120223e43ca84650d3e1e943c14085804e00b402f801511e624e401988fb0062016c01a802b0052000c2038859128a021447d87b912021a7c413408591f61ee43f388ef01b201fc0f681fd126223e447b86151202119434f84910dae0afc3798405069e0d1c296874f0bba08bc20083a509d1006647d864d0dae1a7c480400f8052009c015805d044e23dc0188033127e241c41288f90876000c01a805b002a23cc4a288fb0f72007400d800f001a05c432a81c3022e25240cf88f50912107c09080191202022c22d869f010a12443a7849d0bb925e64b5836a92ef177447b4975852e0d923a7c8fb0dae1bcc411874e92db241433e83a70f3125961c2836a92c724144698681101a1d741cd8690928b23ec067880511de07b447c8699120124fe479801511f6017c0168027127e23f4376893904aa0d0448287d310b2212c3538900927f016c0148027002a24fc2df88fa91b70e6c1a387988dc721643e986e2844f23e447981e702e2068c0e14083802a017c0168027003e006c008800d01060896112808b0686089a36fc7e70dbe236c3b4839b080924fe47988ef01b224c40f681fd11ee23e42d986150e4124f647c84650c0d24e647e833104a924d620d88fe86970d2c499c725120124be1d984170809248e1d986d30f3110c62188da8924310c46d3427784ee23fa48fc63703de23e2460c5230a021a3a45cc8c11172244a48dc6a5108d204635386d48fb70dd41b64799902224121d8c3b10f311b4e47d83bf07861b4a2dec4190fb511be48086150a4a18cc484846f0e5e16f21dac61508b212421d9c8fb07660ed436948eb91ee067c48d88f48cdf18544754217842e19ba48ec9050fa6232427e880a9237178c2ee4919883223d248bc47f090e12ba487c8fb0c9a1a8436b48eb8a620d3a337c66f12050d3e2a6834f0a951b7e36f88fa8ed31da448248db920a19dc1df8769901a275c40847338a5e137c2a5469185921a421c6c38d06b61522371c53110911a463b48404869323dc1a485b70d21192646386e288ab23f419482568857236c47b442988aa105200ac8fb0f6600521cdc39b06fe15221d7c8fd0662095a19ac7951201033e44088250fe101ce37b875a802b00cc01a8003080e01cc487807311d623bc067807f002a23ec018805d006a00ac01380290006101c47981710caa2524482890d0346245c47981710caa25244828117120e23ec20388e9066a23f43db86810dd20fcc1fa83af085610a41cb88f912021e5434f84650f0510a6482890711f6101c00788591102220c3f3861512021a7c23286d70f0e12443798231074a1ccc39482bf080a100447f8649085214b426f8074922f216443689010f2a1eac37086a70f0614bc36a8789045a0e94200491591f62164440882511ea106420f87db1201243e47d88591102209447a8419083e1f6c480463f91f6216430a85250f7a15341a7890f0c2a23ec31f8900921f23f4145890108ca1a9c3c1476991f61da434ac3c10da518fe232869f09221b5c15f864c85fb105c11884050cea1d8a08ec8fb0d421f9c36b88470c9a0c341d38417080101d62d084dc80e723ac48388ef019e01fc0198031006a00ac0148003080e01cc47e828b1202047447d87950d3223e43348629091e118424688590f7a23d427187db08020bf4351872300ea1b5208ec031006a23ec01988ef00e623f4067805d0056009c014840711d21a5203ac3a30ec501ce47588ef019e01fc47d8073023a1edc483803311f600c401a802b0052000c203807510b22204480869911f2070c412819f091e12343de88f50c7e1184271877d08021c8c487411d90b21a842948873108901ce47787b711d6241c067807f00ba00d40158027080e23cc0b886551292243408e88fb006a00c4015802900ea01cc441490f8cf61d8a486c01d0036003c00680810912022c1a1812091d723bc47d890d11f623ac00b490d91fa0a2c48087950e4a1a9c3c4490b918e198c1db82c90809242648084650f0909e647981710caa23a41a08949120a2164353876684ef09dc4b282788ed30b243b448f1880a193434e86590db123b62ba84df0aa523ae47d8795120123a647983310ca9021e47981710caa045c4a48875010d22166a482ef1a9521e66c9837b1b291b8e340875a8dbf1b7c37186d68fcf23ec36a89c10da510c66d184311b490d2e47b88cb0fce1d841db834a895700c401a88fb110a1f7c3f84015802a23bc3d988fa873312ac477434991ee1bdc4658398868f0d1c1a485488f6724043ca845b0f6621e2473c4ff0ded238e35088dd92021e54413470390b214a438145bf92021e5434f88268b7b16fc2de840091b7232428285d290f31a9c3c146f78e5a21e2256c8fb0dee217436b44ab8956265425643f791ee20cc2e983f7118b2314489434b875a1a442ec834b11b30c1420243ad8b7216dc20043998ba6) (q (ReplayFast.packedGroup 6 0x193435086d680ef23ec03b861f11e901de47b8439119623cc03b8347071a20cc2eb891f0b76070a03bc8f70872232c3dd88f3010e23f403b891f02e219540e1811712920d0447a85bb0bae24143e985e5061f204c40583b9080901de47b843911961eec18788f711961cac37b83ad00ee174a187c3b70ec2101416487f10f2a2402043c8f70872021c3208349095e1bdc03bc30f00ed12be47b88cb076e1d843ad84050cf60c141d685d8895723bc0f680de8113093c47b85b30066185402e8035000600ac0138407119613a43dd84590c5e10e425585d3022e05c406984af096e10141db80890ded13a612788f70b661854479801900b6009c01488ef01be07f40f68720895723dc1a3838d0bb511be32188e4849f00a4013805b0032093c47c81bb0f7623ec480879508b61c943c2424f80521f7c039805b004e006447d84070a4a11bc3dd824e89372414463864f101d120611e82bf095d11be47781bb01be07e4302846512010ed66be84131afd0cd627d8404849f24043ca846e83ef256c0e241bb91de07a406f411d84821012039c019006623ec018805b00ba00d4001802b004e00a420388f3061a1f7c19a84e911e60c3447d8003023a23cc3ef830d087624140dd88f3061a1f7c21d89050f7623ec00184590902251c0f381f702da181443d824f0a5a01cc11e822b0c9e100434e867d0dce1bc424d864d076a1b2c46d407388b218143dd89050a5a01ca240c8f3061a1f7c21d89050f7623ec0b886550cb6045c1278481076a0afc42c86df0d021ba20ddc8f903ce05c432d811711ea1064389411d90b222040dd811502e205b40f3832b067a23e4366866f0a6204720ddc8f30fbe1eec47d89050956251c0f3816d11f221ec12783b5057e06ec17e44ab920a241c3ef87bb11f605c432a88830cb6045c12783b5057e06ec25544e991fa1bcc47987df0876241427488f903ce05c432a81c3022e0d0447a819708321f4c3448401118e16f2379c90710b222043714335805200c447987df004e016c00c830d11f600d419a87f08dc71adc47988fb08b20ed415f86e3128e079c0fb816d06720cc41a089050d9a14c4305822f061610043ea891a8dc723cc0b88655022e04541a089050cde101449187d50fae246420046b791f2079c44145bd8cfe202a274c43b120a23cc22c84e903ce07dc298860489d323cc32a88e906821b8a261c29706d90bf63f388fb09560d1c348840505fa196426141bb8d0206ea255c66f120a1f9c47d8691080a198c17e89230cb20ec4200852d0a9512766a48d4b105620b420240738d02231c03944818f2a240221dc8f3022a05c40f381f711f211642988604861b23bc0fa80de8377126c37441a581be23ba0d0c4050cca1d0a00cc019006600d400788fb0006101c42c882500fe23d2068c6390c7a1342041c8ef1262036203fc8fb0f72107c2de8900803300a401888fb002a1ee402d80350056009c40280830342020447d8859001e00a4013802b006200d402d88fb002a20143dc8083034223dc31e843b104a00a4013802b006200d402d88fb0066005440280d100fe1ee43f3800f0106068447c8003080e123c3de81a5003200a4013802b006200d402d88fb00660054402800f0f7a1ee4246807f0fce020c0d088f70c7a000c203800d12021a7c38486d70de6208c41984ff09f210043be83a50746221a00cc9010d3e118400c852910e6211c18681ba887723bc21d83eb0f6a0e62208c529108d0206113801500be007c00d802d004e00440068080844f01fc21d88ee844b323465041ef8a5221cc350884483770e9c2004019891e118447b863d091a1f9c00c84ff09f210043be83a50746221a00cc7bd091e118438e8903052e006447f8375091a23ec34f86d70de6208c47b85dd0baa067c46b836a834323e449881a111de1fd40e241a99a02104468141a5920e020c0148027005600c401a805b11f600cc00a880511de24c42038003001e01fc47c88f703e61ee43f3800d091a1ef4480869f0e121b5c3798823106613fc20083a70a5221cc42640859b3e2482041c031006a23ec34c890081030894040401991ee1ef440c86b5080213fc18585dc801f005401988fb00b6017c02e8035005600b40138029080e23cc0428859001e006404188fb10b223cc29886cd035214c430a88fb10b223cc35b86a1037621144218875061a05b40d288f70c621824302822f090210041d387e6835323f412a83410dc22402041c8f9034624043ca86a708b6209c36a878111fa08c41d28255068210042978844803323cc00a803100b600d40138029003223e425581a2803323ec34c8900801f23cc00a805b004e00a4007801911f2068c21d81a903da020a0d4c029004e016c00a88f3003223e40d1843b00560174113802d00be003c376890d02e1068e47781ed01b10066479800f0c2a14c400c88f7034606a431881ed1202119430241a991de10ec04141a3803200a4013802d0056016c00a805f001e1bb402e84d102e210ec4864019806a00cc01888fb10b219bc36680030052009c016802b00b60054479893f00be003c376801911fa09541a087b900ba101c0d1893111de10ec04141a3920a23ec42c890709a205c41da81170352068c15f840512461f6418687d506c60dac200896b12690066067880511de07b447c86991201) (ReplayFast.packedGroup 6 0x23ec42c808681bb12ec25e88b8810f23cc00680190066016c02f805d006a00c4015802d004e00a4203808701ba23dc0e3805d006600ac02d8029004e00c401a8019080e00b402f800d010e037447b8073023a10e40cf411d806a00a4016803111f6003402e80330056016c0138019080e017c04380dd11ee01cc40286410239071e47e82590dda09541a089050d0a24720cfc8f711e6067c1a3838d046220cc48f85bc833f185431488f9038e07b4320819e846323dc48288c909fa0e341cd85d70b7213a206ec8f300e61f7c21d83470736241411887df08760e6c1a388fb0f721fc43f3830901ba08ac399840081bb1f7c21d80dd120908c647e825904aa0d04342876881bb24cc3da8648810f00a4013805b00320034039802d0062017c02e8035000600ac04388f701ba185431488f9038e190408e41c5885e17620cfc48708fe245c4c184b2823b23dc014802700b60064006807300be000c016840708720d2c3d4890081bb23ec3dc87f10d2201dc4998439119624143b087b50dd9021e47d87b90fbe10ec3f8890500ef1a44463893300ee264411e83b30ec901de463890b0ebe1ed4342825880e70374477400d803200cc47d803100b600d400180270052101c42c8825001a01cc294834e80e701cc47d8915019d01ce11888fb104a220447780df11ee18f447d88590f7a01cc03b81c511fa0a2c257407792021a9c36b86d5136a1014165823d082e0472039c8f711f62164247848d00ee2404230840109c623d2006c029005600c4019800d005a006402f805b00ba00d40018027080e01cc04388fb120e2164412838d068e23dc4798881049e23ec4838859104a0d3c1c6834711ee23cc44087b70fce0b3c067843901a616f432085dd0baa0c94117838508021ad433088ff12060a441ba836b0b6a067c47c42cf895619bc47c424f91fa19bc39988f90956033c21c824f11a6235c48285bd067219040b6825711d617741678363045e0dac200896b0d4a1abc47f411d823a10020e2c69111f61f9c3db8659077a08f4202411d8bfa23da03bc8fb074a047447e828b12021a8c36a8659074601dc20289930ed5047647d87e7038a1edc08e423191f6216441287bd110208c447d8859104a220418583ab12010c2e47d8881037623e4477863f11f61a64480423191fa0c2c3dd88fb10b222040678691104a1ef425784df080210d4118892f0ec50c2e47d88ef0376037c0fc828b11f2240429284650d32182c117830b08be10021d9c3b30809137e27188f4895f1a4447d83a50d4a1b5432c83a3080a08f43b144818e8623fa22fc3a50d461e1a08ec659023a0ef21d4c2910fb50c26482886912d90b561d28400849f23e447b85d50bae247c0cf81c281a723dc21c890512c6234c32d86410ba9021e41288fb11020b5406788fb10b21a443dd88f711e610e418488f711f621643dd824f0b7a021c32080d30902116c480430991fa0c2434888f711a6198c3ae823107660ea420084050a060b2c29785d70616152a184c9050672095c111876304620e94200852f0a96138c47a42d591e623ec44088ef0956037c0fe88f90c2a23dc47988fb10b2117c18488fd05160ce4480816d04ae1a642328223059e0b54348842b11f2241c39187290e4e0d8c20085b50a5a182a22fc8f90c2a23ec48288d3049e23f414589010d3211943488491130e101433c875d0eca10dc39184010a5a16bc30543ab91f61a7c22d86d7092212dc32643a591f60e941d586d488571d944c987628613185447b87b70fce021c0e282cb08660ef421588f70a5a16bc184854a8857100422f8417091d0ef633d83a50ec5093e48288d311f61edc34081c50eba10cc32686a10dad0716348877d091901de32c83a5080a10cc3ad400d801a01dc12788f711f600cc01a802b00520ef431c843903890ef60068077049e23dc00c803311f6016c01a802b004e00a420388ef01be18f40e2843710b20d2420086f7077a01dc12788f7001a13e4014805b004e006447780df0c7a15d421585b311f212ac29484d4885701dc12788f7001a13e44658029006a00cc47d805b004e006447780df0c7a21642ba85db06b614a42a743bd91fa0a2c48087950d461e221dbc90108c21cc43c343498aea148c26f854e838b23dc46584f90ba6175436d85bb06b623e40e2862910b21ef217fc67f0935003647d8859049e23dc1a4843900ee18e43dd840700060edc48282ff001a24021dbc8f7119610ac2db83ad0dee19ca17fc7bb11ee18e421c82fe869323ec42c805b004e006401488ef01be01dc12788f711f600d4001840711960edc12788f700b600a401380350032101c001807711de037c31e87b705fe10cc1a443b791fa0a2c48087950e4a242447c83b7001a10cc20283b3077a1d92233c8bd11890b2e16582c1091911560e288f8877b0ef434a400d8e4a23ec3ca88fd1196017c01a8003005a009c203800d0ec21d6c34882230e12095c22a833b0a5211443538846876f23dc46589050a0a0edc48288cb086610dc202864f0cf21b4c40743b7876e1d8446c8466869323ec487879512010bfe47b84af11ce0d2203bc8fb10b201da044c2ff122101de127805d006600ac02d8029004e00c401a801911e6000c203808911f201dc25545bd91e605c44a4865489d32414464864f101e26f4409408791f6)))) (q (q (ReplayFast.packedGroup 6 0xd2458e43b78a360fdc1f88abd076e0da455343f795a60fc455b8aad155e2b44562894115850fc61db8aa3154212941dec3b315110ede1d9834b151d0ece28683b3076e11cc23a83b108910ede2278a5a87670c3c53543b187660ec44778a2907de28aa1d9c8fd07660ec44778a2b07da28a21d9c8f31456015c51443b19452005451543ad97ce001c5f443ab9842001461143a5920230bc35e8c30871b240467a87ab19e508c66b480331ad5034e0698d9501ba364a069c90301a636541188d9281a7034c48343859b6a10fc6db43779b7a00246df436986962a4c288830f092e29ba1a5c50f0696113c284434b861e29b21a4cb13088e23e42a38b14866b0cd460a8c13099e088c482433591fa304c3418c14835f06bc47b433391e605dc0228654861f29941138a6682d72b0c56284c7098a10120b3c8fb0d521e541e686d4812b23cc0b3809502d50c3647d83d70f2a1f9a185c40d08050c2647d879511f60f5c35186d485fb17942f1864c85ab21244e48842859f172447a42cb8df623ea157c2550bde206a12cc73911fd09562f985f70c9908f65ce8b9f0bf623d211bc843135a212a118c37701ba240a117c369120d08ae02386ec83f3241c46387d3111d071e3e587cd080106ee222853311f1037645888f480a71a043b24015802a014c47940a785d60bb420140a5814a029c1ff40cf855e0ab41ff40818e021c2c20240778e7623fa02fc375052e0dba02ec7f91205016e3c2890080ab35244108d4a806b214c35288428067216c47d402d82061dc2014c56b11e5009e47c81ed025619a200cc2e512920b7a00ac05507e223f2007c0950805003600688fb12021e5422d86a70f521e0a006c019001a00cc02f8035005a009c203800f002a241c02e852911f6216438188fd12021e5437086a710ee210c12a87ab0f121e0c11b83b10f7a187c47a401591de016c013802909a2005406f400f91de016c013802911e6003c18684ab01be23dc47c86310c2a14c43028465120101761cb890111f2119430a85250c6a1812018c6a30801006647d805f005a009c00c80dd019e00cc0138031006a0204016805f003223ec00680dd00ba16fc203801f00060e541cb86ed11fa09541998259120a1a143ef8076819f1c0c47e86ed04aa2164294890510ee10f203bc8fb12021e5422d811d120a1fc424884bb096e12f403b885d10c222e40e38913019e0364398822f0d7e1b1444983f907f61da434d8334819f241432780ce80ef24043d48076819f033c200411d92021cbc08e407791f624043ca845b03761ef424884b7120a01dc3c284050e620ec44918501080106ee48088fb074a0476351878080bb23e430a805c81bb006447d805f005a009c47980dd10b206ec04088fb0d42047441341bb91fa1bb412a890506821d9c35389008243116c3c5411d8f2a240206ec0810032017c016802711f623cc471893881b3240423087310f01034e6c98d9510f2229447f40818052009c02d801900e623bc06c893111f624043ca80170101006647d88590031033e29189050a02124447684b701ba0c3a03fc77b0eea101203bc529069d017647c852508b218cc302401980321ecc47d402b91e223ea00cc8fb11de006447e828b12021c943ca86a70f1100662038029004e00d402d8033002a0064479802b069223ec48087950f5e1a7c3c483b705a900ae47d84070052009c01a805b0062005400c88f311de037c0158029004e016c00a801911e623bc06f81bb03f223e430a85250c0a1194480402b91ee18f448087950f5e1a7c25686d70f120edc37a864d074a10041d6852309fe13542bb802b0c4e0fdc233898d0bb500ae1658833047a0904246401991de037c18684ab03fa23dc47c86150b6624f4480400d806623ec018805b006a000c0138029080e0064006807310b22094067802b00fe23d2015c029005a00ac018803511f600cc013805b003200340398077120e033c41288590f72017c02e8003080e23cc06986ed0b7a047448f8121068e0e3439988f90d6e23dc11888f70fce241c47d86b50cc223fc481843905220dd42ea88eb12c9034e4798029005a00ac018803511f600cc013805b003200340398077019e209442c87b900be01740018407120a0b3c48288f3005200ac018803511f600cc013805b003200340398077019e209442c87b900ba000c20387b5023a0d1c1c6822b10f6196c0b6894701a508ae47d8859104a033c08e83470f720e343da88f301a623ec4838859104a033c08e83470f721f9c1cd8309069e07fc3da86b70a5a100411582fc859f23f412c825506821a1416788f3120e209437142cf859e236c39987d50802106447a42cf91ee241447d87b9059e2694281830b11f61ee43488905074a1f5440a86d3080a08f43af430b8802105c20289010d4e1b5c1dd86d4859f241447d87b911ea107c20c84051246093e3eb87d5080108c6200822f0456177208ec8fb0f720eac48040878d4a1b5203bc087004e003401688fb006600d402f87df023a23f412c86ed04aa241443e868500ee13ec3b48859073501de47d8859005a003402f8027010e04743768905006200d4014805b003201cc47d87b90fbe1fc40018076838f1ec4237419f969e2d9208ec031006a00a4013805b0032003403988fb0f7200cc3ef885912020eac294834e810f) (q (ReplayFast.packedGroup 6 0x364406946499b1e034a252cd8d0949191e6c584a48463359c11846439aca08c22b0cd630ac114ae6b085608a3f3574295451799e2147a1c6ccef0a2d06a667681a9071a33ea0d4c1a91a111906641863f98da15ce62b850b866a3102283cc110a1513d660785068757303427a43a59812133219ac3ad074a0eac6038335182d0eae1d58c24874b0e9461944a397ae128a227cbd5089d0ec65e983b088cf2f3c18743ad8c7a15cc1d68bcd08ce2f721d6c3ad17d518f65db8637974216265c5858596ea16065b1857f969a157e59c851d86922c9228acac905390d262b683490abe14745758ac70a290d261a48b168adb2ac41daca8715350a5650d8294870b286414a4377876a0ddc1c28dba86ef0ddc6e143b58b120ed41c28db8876b0ddc6e04231876a35ec1188d70876b0ed46c245618ac235e41188d6e8ac30ed46c1452b8a5635dc1188d6c8a570ed46c0451f8a3e0e3467f451f8352343228bc517071a33f228bc1a91a15142e2858517066a307a28bc3ab1859142e1d28c3a8a0f141c28583351839142e1d58c2a8a0f0e9461c44f589ea141c19a8c1a8a0f0eac61444f5874a30da266c4cd09ea0cd460c44f58756309a266c3a51869128e26684a308ce2f92251c3ad17e5113e2c2844f08ce2f8a227c3ad17e10ec62c083b108ce2f821d8c3ad17dd0c3e2bf830f08ce2f7a187c3ad17d90a96152856d01462bbc29542a586922c6a14ec29d0ac2147c28b8aec853b0d2458c42958a160c3c2278507094613d41d8428b854a241414e87c7120503fe3dd88ef05161edc47e409d91f204dc21e407d88160a5408080fe80d7102404e807d00d5130e4838375098500b648182ed0059172e46389051196233434688f68b9306544754441877e23ec1e184410da5037e47780610086037a1b6c9010f02266c3c441c991f211544a881c8856f23d42e5898b0b910586481815502c20ada1b3c90706da257c1b34083810601ca31ac771120518ce3ee88c086d70dac483436386c6241a318c36d120d0b6e16d89048bb7176c47b45d78bae23da2e3c5c711e917162e288f48c5f172c47a45d98bb223da2eac5d511ed001e00386468ae315c4479427384e623fa313c0010cad104e20988888c371fec4814615901a2412305c8151209182640789048c0f001434d460590162412301c813120917f637388fc873b10fc1ce45fb8c0623e2229c40d08a517de3a088fe8be71cf447f420d800208322f7c73f11fd17a636e88fa8bbb1bc447e45d38dd623f22e1c789120116fe3c089008b771e0c48042b38566240a2dcc40b01fd09c613888fe84eb09d447f427b84f623fa290c40f0a4100be203802e82db05b447945b78f0e240215dc2bb12050ac615889028b6b0adc48142b5856a240a15cc2b912050b7616e890485cb0b9448242e385c62412170c2e1120905a60b488f289bb102c26e41b1836223da0d9c1b311ed16ce3bf890084a7094c47e45af8ffa240a2d5c7ff120515ae40089028a8f1b5447d4545887e23822a1c6d911f5096e12d88fc84a3094447e4533912a241a004c00911c914b644789068a37182447c45198b8623d2289c7f71205144644b89068a1f224c483450d9122241a06bc0d711dd035606a88ee86cb0d944834509839223e20e5c1cb11f1105633488f88743102420a42f580120e82178c2f105ea2442274c52910b2153a250c40b0b56065426e84ff11ed11064e186d887b7240c42f80dd00b90ef647d83da814714640518acd019a2b0c5628acf097e23bc5578ab3153a0ef454180af15090fc65418a8508e22402051c4a107e22abc556844107e22ab425080a3077a2a7c543850b061e113c28384a3076213d450c89251435110654c8a9d08820ef2051ca8301462a1226fccb900fe32ea26ac8f90c0626ac30344cf847208ec1ff44bd92021dfc4e1805a89772d242be8b4a89671d34481429b85360ffa06dc0db11dd12be43584ad9092271442043b1876228b21f8c3f1156d034e0698d98894b034c6cb44a187e22ae2227c44f14b10c3e1878a6889331b5c47d449791ea17942e344879ae635d423f833b120911fe6b9886d1ae911de5ce85e9173d11d647a85e309d6172a239ccb90ede32ea237c9010f2a04743c086a90801119e5ed81eb17b1117e5d58bad173a2e7c5c889611711116663486fb18d511362e988f6889723344638905043e0b92224c11505c5111e47b81b3035e0b8c03680a687df00541f788ee82df05bc4794445913a226c48944438e221c5430d890683fb0dd4159412d866204b418b41f38a5e14d420041eb83d607cc0fe863511e507ce31b88ee83d723e40f581f311ee1904477443d91f2075422a443b833a066c1ff402991e6141401443fb85021dbc47f425784ae23f21fcc5430a8a100216fc2df12090f1e20383c686d314fc29c8400869723ec35088530db9046e47a85cb133e171a08cc8f709fa178c2eb40c38e361c5c20040bf98d2098c635400b87f20fec2218119076e2bd408d83690696002c226849709422b545618ad71506129405f8a85158a11dc52b40bf94ba29c40618a8515062b145618a6514ce02fc24c88ee818729fc5368a7d15262a940618aba86970d2c5468513019a2a821b4c513019a0da45528abd00162b5a1fdc349163d0fe65998b3107f22c8422543f9876e2bc429e856f07ef) (ReplayFast.packedGroup 6 0x226231fc8730bf900de01b802e8787240c47d84050c7e199c1e185e8901b241c465850e897312e41e986e91312124203bc42500ed201640289890c79202e43988f28c7b23d42f1863c900b23d42f184ef059d200642c88368fff1a0440b47fd90be13c43de47fb87ae21640f9834e8ff3084c3fb43bb89320eec2a3477f91e6013c4798339022a04fc24f45c78a5215d227bc40106d213dc3bf435b8a320d6c2e347f7843e08323d0c8531205086e3d088fa82c7058c14284028433086c10c848c873323bc21c839887730ee43024123807a048a3fac8fb0c9a101433385e884bb097420147e587060dba2bac57509d6134c4bf85528ed323e40f387688ecb15d420246758eb619d43b282bd080917166a98d55110a34d469e439d9a7a353a0c1cb4903062d2a1bcc37907390ece1748018853b23d42e2899d0b8d071647b864d05fa0712066c3b3019a0a723efc4f111e91f766238c5c8fb72d242c88b4a8fb335244188d4a8f8f2d240bd8b4a8e7f1cfc47e46f791fa1be437b477f88a21dfa16fc90505be259c17147bb89d616442a847b99116210a3dbc74d0a9d1d0e0ed81d50e85082e1fb856e805323cc014850504151ece5b98b7a8e031be438047b183da1c7a164c481059201da3d7c33d11e51eae0ed81d510b2134a3cdc19103260ffa0f1c1e30e3d174e47e85d3137617023cbc8f903aa04ac38f478191ea178c3c041ef90b207ba3c4cc911931160e5a4858316951e1e4828d37110a1b5c6a08d530e711e16601821718091cce46383891209179e601856d18090ba617487328ae307640e989108417082c2b845e18bc2179a3c1c6650bd20f0424043e191ee178c1f0478191ea076c16784ea86ff0dfc167477d8efa23ba3bfc40109c213723bec1ed01a9179e2f389128ee332c4663476f998e336a3b5c8f903da1da60a081c28443088410647038e9a1c0c47c467591fa19d43b283c10bb91d9e0f488828ec723f432684050cea17723a7c1f310851bde37b88fc89d313a43a6c99d0a991d0e1ea88590af215323a0cd411aa51cfe34088690bb91cf61fd84028e7735cc19e8d748e73190c29584310c8e0fdc042856e8e631cc447c473385ce2442398c1d5004d17260ca88f70de2264c2e4472d8cf619843e586268e431794202471d8bca114a38bc1e911dd1c5642c852910d62112389c5230a4e1002385cb7b17211c262ca85488e0715242a781db0376105237bc6f713761c0a380c8fb07aa1c02381c8fd07c621cc2e0470190b21bee24c89b70a851bde47e83e310e6174a1a5c8fb0c9a1014333834a8cb3179421985d8892b23ec1e984990cb2086c4c484948deb01741bf856a8de723e40e1894f0a1108a61ea8499045215321e4c3c9078d1bc647b84f90bc6176a376c39f069a176a375c8fb10a619ac2d8c547043217a20d0c8ff0b62183c21181a08dd30f4c25c84948dcf183c20286650bed17260ca85c911ed1b8e18e812c8dbf23fc33588af00ed1b7647d83d710be151a191c323062d19b63ce83d7084a187c24741e191f2074c0f0841487b7240c33584f107b5172627c85c881bb22cc06e88fe8cb3086c10c84908583146416082ce8b13162447b43e189fa176a1e8c3d107c2211225bc84f109510be21784b70969194e1e683c6826704cc1ff455f879e0f1a155c7e5120e0aac3ec8904883b23fc20e88af11fe19ac2af4641880a193433b85dc8c7f240c2b585ab0cce13bc20243bf8b560efc02e463d89de171231bc6610c4d162621785e512ee26942ec4585903a207c202428b85160a3c151890305372284286429985320a6a1d4c3a9120d0dee109820c85530aa415383fe82eb05d40bb84028033006448240dd81ba0dec48145818f9e1f44200457f8d7616ca2b9c79711f515b633688fa8abf23fc3c78076887f1e4c21f86210ca50eb61d68cae8a6f3254657451d992a32a228acc6f1909142e6218c5888cf310c62f43a588ce0e92280cba3177113365bb8b8c881310245b2434986922d0221acb27168110a61a48b3a88172c9c59d43ad875a190464b43ad866a18fc6434335861e15cc638430f861e142c62d430f866a0c3c26683ad18150cd619a8c44861f102c187863d17a1102e20586371775102e20585891749102e2058585171d102e205858116f1102e204857f16cd10261da855f16a10ed61a4851d16790d261188349165101d629b87c508161404273807487171cb420c84090b5a10d421443438c4210fc3cd8861115a2382146c8df116d099e1468266807b0a3401e41098686042208fc38b023d0ece1d98658853b0ecc559829d0ada2b2a118c3b30a2a0ed455a40d38462034a324c2310c91190e32186488db735146ac46d99a8e355a36bcd451aad1b5668e8d328da7347469846cd99be145a365ccb719991b1665a8ccc8d7f32dc66546bd996a332a35acc8d19451a766328c7a8d37319c63d469998ce31f234ac507189d128e5e284a28d232f1c251468597362eba339cb99175d19be5cd8bb08cd32db45c1400b80162d7232dc00b16b519665598514876719641d98a8a8cb32a1c54f43779b5a0dda2b7cdab06ed14f66d68db087ef36ac6d840a381462d121dbc0a31685002e051800b168d0a961528b2a814719641fb856f0a7a028c1db8af28cb30a945974657854a2cb21bbcdaf06ed10c66d0843081a7))) (q (ReplayFast.packedGroup 6 0xe2447b433b867623f443f87ae88e302bc23888ee8c4b189447a44d989b22402320c64111f91fde0e387f6863f004c18f45c9832e1722493c79d128918be31788f491131c444934135826a2412191c38306451f7e46588f7118e1ccc444455f8a4e157a0edc1d503b61f7c2a84037813e00da436c86d120122d60ea81db0fbe152a402c80511e91fe614987f88e5b1a943964449920a0e0c22447cf81ba22d2344c1ad0d111cbe39787ce91630c0c45848eb91d623e22f9c5f311fd21ee43d88f28df71bec47d443588fe10d24b1c9010f22116c02d40db91de01ec06d47858f0a23da4a9c6bb0d72100206bc8c70a2101ce47780731276035a4a8c8590775253e33588530a8d25260ce880d11e9251e483839706c925162128940841b033c10649418cd622bc3a2493f8cd623ea49eccdb07191fde200836909fe166449a431f85521fda173c903063e0b9c15d480d901a241a49cc8fb10b20f5c2a3480d8e22228c2ce880c925f1c4449749378776101249ac4e709b90f1e1f283c69267241440e86790c1124c645685449247234c4918904925f1144493462f89c2178c317492d856a0aec27980330a951f960ca87e4924f228c492c59d11790a863448400853f0a7c15083fe9247235c46583670522241a344c1890302166434440ab815602b41ff491d838e08da130c21b0da5097e12f826112210fb648e847311fd015e02b83ed11e5248647780db12520692448ccc30353224466b81a8830b2d240c28b4a923f23bc02881a28ecb15e43b2491d99720a1465d40ed958a2b0c07684bf11dd1dbe658876f0719246e35888949233221424e890484c331a41308c6a84bf31ac634825f064f23f422c88fa859731a44b48c6a84c30b2c13088fc82f3244419381790ca900c63548030922f0144479482191e6050441049158f221e2a476c5d91342175a06ec0dd11e9043e48282ed021e0b7a26cc8f108021ae42d9413590d21362098c4610832166c47640fb826204d41ff40f785d203dc07d80a68c530f5c314854a921f23dc5c3847717222e9a43ac3d710e924366a9852a912b24344804469920211a444a44d79202135c4cc8704921b170c4cc85b280ef228c03b490b85b6051c171447591ea187c23a4909920613b402e48f18e461c9c20048ed8e4e10dc1d042f181ca039c17885de88bf2eb422f8b87172123ae0e589370385239e2c2860291cb240439288e38f5212f2470c0ad005d2186480871910c102961ff80a5005d237e3c885be8fdb2e742fa8b9e8137026c3f648b185de0c044828403105622c246cc79f1a592086198849e85f30be44108904919b23fc10a827a918b089c3ad48c18f4a1d6a45ec8cb1131085e10b88fa84f723fc13d892d04e922e60288938916f241430589a30c1122ce02380829163000c20248a58cfe189a3e7c7cf0c6d226e02888ee82db23cc0b6892702dd225e4808465112b1e542df46378d4618da449c86b10331a9c40040538f4a014a3e0c9030802160440c47878802193c33f87398d46189a38ec1eb0bb51b560fa849e8b631f04463889880d3134403480d48b3f23bc06d808300f6011c05343c18bd216c41e084048647241c39987250a1d065e2cf819711ed0c6618c83228d9b240434f86838f2a16ea1f7c0e501ce2442111c90706ea25d202bc05707de23f204dc683044623f204cc09b0132195223cc3d308fa11e438e84048d2b23e423284d4870b0e143c34657870a1ce210dc21b0d99147e1c2851e8353086c0d4447f88fe195a1d2c5e707490eae2f383aa89eb179c27a43b78bce1a521a4c47f076d0a9623f82a4852b0a5423f8348814711fc051430f88fe179c14a830e866b0a5423f85e7066a3212214c29508fe10a2118c47f052a08c2066c47f052a0332334c00b0cd10eb623f85e7052a0eb2321c3850c85034e1c280d28c930e143244561870a1582295c3850a55121e24386d48da7121c369438d84360e3228bc21b19c2145a448c4871a311e7e2438d1a8adb1e7c2a242178ada085c47f488f9206100c05382150569222e09e813f07fd22264828457822a06ca1e3c4570a7e0f1a443c14902960ffa2fcc45f16e22dea2fac5f90bea101243ec5e5023517ce2f989b70bdd21ee0b4895302e101de3c8807690f321ac48244bf958a12fc5614877879621d630f854a881323e40f480a10a110ed614a847f076a067c20484bb166d21b63c884630b7d21863c785be90bb16742d288f7032e079c368485b98ba30f4623480b8862191c042885c8f0b17544d7844c8b3f167c47a43e790b21d3a1efc3df07ce180a17dc82105f6241239dc33106821a9c32dc8531095002e23f865b0e762cd4264885b00151cee1db800a89931f1c59044879a1e0aac688447f899223d21c2c48711fa11fc4828d750e76202a14ac8fb052a0f641c245e78bce23fc3c288fa8437339410d8ce290bb36cc1bb485b854a028a373c6e711fd1e5e47c80a103da1e5a3a1c7430a51211e09b883386520c5a2afc46d07ca157a418cc5518b920be418882f080920960a0814310851cc647c80a10e610cf619e832b10950ee61dc86029047012c02788ef0f5a23f240cc66100b902a605485be902b11ac23684008f0723fc3c188fa89d315e429484e88d13100412785030d11204e05a80b104e5196632c88f6806f013401b480f8f92) (q (ReplayFast.packedGroup 6 0xdcc4a140f3958a03cc561408581a6147c21884a50a7a02141bb498f8de607b447949718d761ae43fb49439286240a3b3c1890ecd250e15d8943056912764c781188617103c05f43019a92352c24e830306020c2a401c301057516d62838d4087e700541f9448f8b32200a158c5b512e20ac2108c211091d26fe62e89b2937b24043c786a70b7d03e607c80f69377103c20149b986d212b24dbcbc1089d26d65a98640936731cc36f49af920211c44304767920211843b349ad926a352a4d5c4fd103e13bc2f18520833f067c5be49a9833e13324d3cc730dbe32624c1c8d91b12260a1d5cbbd075526260cf8b7d1721260e6a08d53101714ac4054963920e2594345465b8f7e196a3a0c6d711b21d0432b493586020c0c20148b987a61262456c66b113e0b2217ccd4905f2352a401c50312690abe33588531005095612a82ae909b241427e882d0c290ade27582b6905f22b44548912900713bc40145158a161452415c65f1149151631085448b3716642cd84008be71db42f947b3920a19e43d944dd89fe1372414c3d710b20d3a0f2c2bb0b6a03740f247b390561852399c8290af5124e232845b06b623ba108c211092514e629c84ff0f6517b621285ec8417034c252820a8b831ccc1c185108b0f1034202403f8b821012006c00d007d104e2c3841287d31a9c29f83e88a33146448246e788c60f3424746318bca178c37345b7915e2012270c9010e1a1e942db41e391f207440f144a189c212821b8c90706e20df4318420b8862021410546478c8e0212390c7910e1a1ad21b9c37106e6244235ac45b0d671ea42db43b58e1a1ea44b140af8d6602bc1da438593120e1232bc9890cad145645c85148cd322e435a42259172089214ac0af052910a60578428819b02bc066419f8d66067a2f3c6b30cd1002e359800b16da2e121d6c8b90d6602bc2f383ac8863262421840859312021236fc8b9191119de3598b6a8c831acc5b4460d9172322a1fcc3f9109917b63ce86de8b8323f433b864113061702157c2af0bda206a01fc03f005d16e62f18720820304042dc451991a624da0f2c4f30a3103a60f280e901b50cd6232860c861f1acc45c80af061e1454165833490172624324880a85f30be4206882e93470be416e449189ce12424d0c7d3095d267642a88489337214c3e48842807300e403085bc93330f5420246c78cd61b1a165cc53059631524c4c989120a366c46a8d9c9313366c1c48d9c917331fc48087291901117e5cb845e9013045c1c4880905bd1d7e45c88fc86ff0e7c1bf412f8a8204bc47945ef91fe1c343c885ee8d672d7c0cb8b608bf323dc5c48b950bf11ab669e8cc31311140646c8d4088231ab43598400827721642084133827604ca1d2c5010749189e23187950d5216ea0e7c1e9026e07540508397039d169e3af89cd0eb90fc620088f10c4d08c611880af95062a141f880af11dd065e0cb85a711f1265e3d78c6084b323fc3ce842504b125761ba82970446257431847398e461ce2355c6a50d561002118c231019a12fc55746c791fe1e3c240455f8d52157a361c6c30d8e123a4cac799137e180a1f4c3e90ca7118c32944d591f2184c26a499187562e9c5de45eb8bd6148204bc097080526260d48d28892f262429641138a0a205a03bc07711fd015e24b805680fb044c03e43ab8bce0eaa1d2c5e70749113e2f3844e8d23179c34844a38bce128a187c5e7061d0cd62f38334931b232c2ce852c931326c4288498790d2212a4acc8f903ce070a45ec9010f2a03644ac85be83571c9445e41a78356069c24f49858f3a0f5c247468b920e1c64345498191de01443be497f8e4a14b23d9c7cd12691c765d5845f08ee1eca17dc71f03ee1c7217cc2f905f6100a1c3c387070618522fac5f511e9154e5a4859516950d066a48d4b105a0d0205fcc6918d602fc12e45518aa625fc2a844f389e623d24bdc1f104021b9a2bdc5770af6185a4bac005080906c605088ee811f023c0d8496d8ed623ba4b5c8f902861ada4b4c07b124124a648086a70f1e0db212dc8fd04b624a412b4967909e219c42649658b5216b4200496198d20204635495988c61142430c9010d4e218238bc7170de524ee49d8904928b2404358870492770ce4346469391e6079c0a086928bcf2f2c3128bc88147179c05188b1167d028e0518b5691632d245a58b3712b22cd21a0cd491162352a19dc341067623f443489048a27240c278866b0a26274402e4325846a0c94200468d920a0e0c34648df8d4e1efc4358853109900de09d80368c37240c30d89b90b55169e2d388f49083212c4d4884083ef23e40fb871e8ecf240406188de86b71d9c47c405786b6101200ac057002a23ba49bc9050a0a21ac30247b591f6198436e474f857e24da1ccc8ef0f6a0e622d9c9010e4a1ea42d941cb91f2115449d81ca8d0b21543a7466f8d0a19bc5ce8b9f172a2e244b08b8691af0a7c1ba83668f3f11a40e144919206228402e42bf89220afc2474409832a1022369c9070a1a26cc288448791de2ab41f880cc888f111c482421b8436121a28bc517090d0ec628b86d287570ec41d5434986922d5a2f3c0a316b1121e3cf84868a0f1e7c69744f589ea179c2838c5090ff13d462647af89ea312a1c6ccdd07190d0619d890510d60d04479445d815e1174477438991ae) (ReplayFast.packedGroup 6 0x176a253c1eb094d00de11d8036894b227425240df81be32e206bc0d7120d049643184b6820b041409282da870b240c6908384883b21642948844882f105c20e47678ece23ea39ec40f09bd025e0b7894d012d0cce48282e512960b82139c1f310b2031a07cc5950a9903de10a894281eb085c13940df99760fb439e40cb91e607b419940c981ee03e407a80a6818f138c43a40c581c2031c06580c9018a037a1a5c8fb0c9a1a8445c834a8a8725f42a142b584260ad24bbc8690f7e210244bc7d3112d25360b78043093d12c62588844813f027c468c94d02d1083647c843b01561daa037c20d07fd01ae037806a918b0ffc445804f02e5229648087271235227e6a98d4111b224f44e88cc8912f21a43588840810306d40db808111f51de607f8725112918864298236834b0694268822701fe232c392875a8c3332ec65c86190c421dca06fc0950caa037c20147738ee61de4489483f8cc2229225cc7950971173e2ef82f10b9d204643587d310311e1e2398c908ebf24143af8402878323fc47d878f1206227c42f86c70e420f0238ec8c50349169666281a884b7169447a406592021a9c44b400f80ca003a0afc8d104f6057c09c825a82db23cc0ba8403021a05b237fc7250f0d16c6267897680ef23fc38c80768b4b24042d2879511f516964808725072e24042d885bf11f2169441f85fa8b630e5c47c846512010dfe45087250b610b06160837f08091b2636489068dfb23ec335868391f6214c408451f8dc212c64ea884281231bfc37e84b0811b2dec2fc8b970e3901e648086a70d0501ce28f890080cf019c0398091011a09d2033c06700f209d24c5c8fd0f4a1ac434085fc8fcf06ec4ce405b88b6016a3d0c8fb042e084c3d087e68a4b14942ba498587ae217c2aa43a18b460e82216c855108510863ce8420877330f41dc441d885a0e820c1c8ff0e3610720bfcb49169612ec479818302fd129e11384a701a907e6483872503f104863ca872502410de62d988ee86430c841bc44e589ca240a37fc5e10dfe12c2125c8fb10be092a42bc14704a51f7e07085df0efb097410e82528d930e0c364475f814e173e10e82e48adb1e741eb848c8837106c4c2426387ae1532094c8ef09a204a42ef425d84c609722b1c5cf10ad04a6094875e89a71df42b6425189a61eec32a41298252094204fc1eb0ac500be04f802e8a23241c2868511032e1f7a4bbc03707fd25a63ed8553080908a611488fa921315e42a74877914606821e0c8fb0cd6227c12583c1079e160448444e5915e1392289c87708011396481885f0a2512ce481885f09ca1f44259417f82fe100a2b6c56d01a924fe4828d37110a0e72334c031078117de0d0860f0bed158e08b8563093d08fe11f824d18d219a21cfc34d073e175212bc09b0d02095a0d7c8f7070604540d7445791ee0e0c22b492d91de02544ec490f91de03844b4469185d21a420aac90f1209049e093815504a5243e08682ed05bd2346093815504b51e6647d83d710b21aac2a343f990a61efc1fc45fb8c2611942fd476d974e113a305c60b134a1e62376c7af125909664e582588c0731dc306444d88b230fa125c93f0a8d00a647988f7120a1414014844d0496176a2f9c4330bad0ee647e8c5308b21452125c24b0771120605f840d12c110c65bd890e866b18b429d833480131e9c468863b00110ee630183b90dda10121bbc43106ed0cd630983348847108c2f942c985920f04240438d99860e323a2c87f18c10c2e662838c83330c2c4b0406b833201aa1f1c8fd0c9a1d8c1f185d28adf264c4bb442188421db43a2405d89ce01721fbc3f70add1a5647c85a50c261a524bdc90f0755114e211843308a50d964b9836492bb0334205492d98c2235e63b86769063329428e480f8f2e2aba1ccc8ef07d618e41cc4767987a185a1b9c37312051ab66598cc68d23026c00c4669906226ca30bc46713661b7c22c8c550a1502166a780848c03066430045f7931617da300c8f703ea18022f8c6ad1a9d08f65ce8b9f047a17c430b45219196203a277c4ef0a4113d60be87668947128c27a43b78d220eda29ec4a3076d10c6218853c87ef10c41fb460d8c1a19a2459c60d193d19de3068c9c86930d2433b40a3814619da227cbc3089d19065aa8640915b250c49647c591ae241a27bc96509ed1c8645688fe8d6b1ad4480449388e2124a0e7c195039d16664ae89068813080c4bd431f881223e2008c011063d077631281dc891f1f1424745398b3214e2354c72112010ed61da89008bdb17b447f46538d52194a411c9951209189e3138900864b208c480410789e6041a104c2090649215e127885685630ac448143dd91de038c45943c987ba0f224edc8ef155a12fc1d649d98bbe13424ebcd53135b26b46a4480b9aa6362440549d3835e01b40d940e981d223ba4e8cca51959016e3d4805a939323dc28185990bad1cfe3d2873e938f11844e2c4630801246e48087a51235215e355882b0801188e3ce88570c45249e3078926926323e40f481950de5188e31189308a3f1e3c35385c282431a9c3d48120841714ac28f820a938716e42eb4937920a234c33f87d5126d270647b88d3087218e428287848f2f0ed448046df98ea1b7a2b6c1eb0a350e1646c838486e70ba41b944a590ae188c2b64487890e08c43cb8a9886e7))))) (q (q (q (ReplayFast.packedGroup 6 0x8823c5c7af18c50eae5d483aa86930d245bf468d86922e02005c3490015028e0518b7e899b028c5c044358146002a057c0af099908c6118843488ff08c423f40cd819a10d22aac1ff0aa9197632e840089bb20fc4824447913e23ca192c68d11f101f607d807c8587111c48342bb8b361372138c27111fd042e027832481fb042c07e82c305750fae22d83ea8ee723a447944e189c2240206cc0d912011abe35788fa8ecb22744804365832e0d9224bc497120d021e04388fa84e723b448041c58d4a07120c4c18904e517d60db85f48d471ea4478878a8bf71a8c39185fa8ba317440d045558eca13ac2aa476f8cde1dca251c1d50f59121e2438bb50ede2e0425189b716e202323b9c77309452676294899b90b21a9c4214999819a11fa4a5c8f7170e11dc25a476f80162e04337465b83ea241224ec905051e1a6201fc49d007d0a76434865a84ab095414e43b9877223ea1c2cd210d7e09843b78384921f24043ca846511d9027e47981eb022e027a099c31d02660c5a38ec5df0c1519d610786748c17134407f871c842b240c1ba801f042a182a080c13302010ad615a890291cf23bc05081e9121d234647780a107b907d64798339022a264c0fa805111a11b7e2a684f300660aca2fec94b120d083e10785fc87c723f434f83e28593239c48240638dea0b2202cc05900c6020a285c47108ca070a26ec40109c6137219bc9b30dbe0b2c285428985120bd619b82f48e070f54381499592021a9c47d499391e6014419c86d4930f1244355493b920a087c49d416380fe000c0b1497f914208ba243c0a306920a9423f8b35090e2c82474c05111d101f63cd807d07fd25f631286110a1117d610185f4904323cc028882092f323ec3ce867092b3234424f494b8546252a4abc33b0ca9254635889869183085c2a343eb8c720faa3d6c13703ed10be21d839701390fae1f587ad085d22e64798b3509761f923b9c08d136d1cf65b8808c810f214c33080868a5b0c141aa852c8d1b222c4ac406d91ee2414151806c81b31e5406c44918922240a1f8c67f07e1051e39e80de80db23cc48284490d1a051c03644118ee632e2102c8fd040a104234dc68111811a66482821d05d60cca110c6990d360b2c63040118022088448287bf0a31102e118840a8feb085c15942fd91f6178c17e87f48d9b11943d286cc8feb22e43fa46d591e6045436a481d9206199c40e856a886323e45da84310755245638689148fcb2cfc4da444f936e113c2188bb28ad715ac481402585560a8c45b401f8046009400f890306ea1f7a3c8c2910fc91856463871111311826482860913aa1852338c8fb07ae254222bc8fb0d4e23ec42c84568cbb19c432e83f089c31e4427049178cfa23ea25acb951755098e42c82628917122c25a467d9202117433e89cd00f11d3e35388ec8c431a9c31045ff91fa314c22c89be8b0f241c0ca894a88af23ec3ca83d7105208a43a7416d819605b2168c5530b0d0b3616682d0822721ac08943f982ea05ba0d7c6a707f10126024817702e501b647b8115129a115c0d7806d113d035e06b89068bbb141448b85fe841f083c2ee494f920a207c3df86088a930f5c2a4494b920e0e0c1b14863880200c44314935997209fc65d48c582ea2312495c6ab108516be47e8c55017e1a722b5c56b133e16ba476c5bb139a16fa46dc6a710a612c2415c8f11235200e41589068ee71dcc65d46af8f3a1aba3f7c22311fd19f648086a708d1152e4808729123500ae482867d11b600aa223c64f01ad0fbe1eb854a85ef0f344a742f391ee045422342f185e20bcc17b83ee882305f40c084110f4a17f20fec21709e61fbc0fe89028207240c1ba8935042a18d40818402842b240c10a88028e271a9c4cd44dd8e261372424cc99033226ca38fc90705c60c144bf42b992060a4417482b884970f3c12546c787ae1ff22c4c9990f6d114e2dc860f08a610120e2c7d50d8d05c638f8900807f23f42c483e1038a00fa0b7c8f302de24ac0b846bb8d7207cc42486bb09611ae63ea86b9109521260f9824f1091161e3ed858702fd182e30589048863065447a8b71086120ae3e4882a8f6f14a43b287b691ab137c00180de913f025c0868402913b1e9438fc70d00e518b60f5862d0e3d21e632c864c90c723c42fd483f91ee234c0144831920e10ec111482b914214ca07bc02d01ed0fee18289cf09850a66483843b045d04b6267812c82030ffc14c810084e308541fd82708d93241c1ba82910d911b2e48283830522043a35bc8f911161ada32bcc9919661b2c13086d7113e195a168c2d1093d035e46380d7136214b21a7c62503aa0d3a2ffc1170a0a20820d4c1a9106233121b2c4710bfe1b42117c90706ca08ba3efc903052203de4818403014e03da3e1c1f500a205ca2eac903063a00b2192c015064a17f22a1c8fb0a8617a21c4c33b06522102182c38911aa241215ec305057a17521ecc6250c2611521a4c3491692028c1528b2112ae2d2a01dc8fb07b200ea2fbc7df11f903162fb88fe8183030406245218e4a1482157c8af055d09ce0d682728e1f0a5c155829110f204ea2fdc7c3107d016e02d89008b2f17ec47c4423884623fa19ac59706691b1e387882a8bb71b1c47f4363920e25e41b14533920e14cc4e7850c8adf23b447b406b84d601aa25bc8f70ade) (q (ReplayFast.packedGroup 6 0x140436d81690eda352c1bb882d0d4623544284285927e0a123ddc4b70cb20bb440443e390e60f8a38ec8ef000a19e438e46d98f761b62424c573109109f6488827d11992126038842a81a727842e2852b0d46034c1bb44c989921f921a0cd21120632b44b5893d13ea140469486db11221db465d83f70ef61a8c1a0890c8eb71a8c1bb46738eda27da28dc6a307ed13b62b484ec82d31b14656826112d6134a07cc0f902d1134e36b893d13050b864c28c470d8a317413086d70eda0fdc351852b1aa6140449e87710ce632ec656877b109101164778051120a23fc215875b044e011426980a7049a0b8408689fe8957192449f83f7050b158435142779a5227d2022c8ef01c601144ec84ab03d6146a038c8ff00e20a1413b4a01814e22b24ffc403050223323a0c6bd0ee209843a049fd8eda354c4fbc9f707ed27ee48686a293f323644c149f78a561a8a4facd21120627842e2852b0d460fdc069c0d313e71b6c46c88851a692146448852b1a521712179c79b05e5113662988fd0d3a11343d642d191ae19dc4f582d08db303e4202458d89be163442845078a0e1b624f8c5071a85236646c86d893c323646a1496b99663322362ccb10d8919ce6588cc8886b10d4339400b801619ca337c4350cdd2586005866e8c87361c32146479b0e191a3b6cd890c8519266c486488d473624323417982f223ca320c45b0d450fc61f884008aab0c14320420384061552290c59d0a4118fe30f896a8bd7258447944ed8c7e23f21fdc9dd07f50ede27685ea870b362447b8477170e10d433984cd12960edc34e8225070a235c4cb876d16e22dea4ecc8ef01c6011430549b581fe134249dc9050672278237ac43705410a5614a89b487871bd41e142df920a0bc419c85cf021a0b7a2c7c2250d7d0a9e48282a71275163626f858d0b1d018e47d8c3d00c51b1e4ae86c7166d21e64ec88fc8703107c08d428991ee234c1f0887883f70e040fd82888ea703fc3d281288e5b23c43968400828b01440a2823b005d1d463a987510bad1c261ea87088c0323dc08a860085532414154893b07fd01fe03f85a68edb23dc5c384770ed9195e47e845918a6265c3018d37120622146908d89188e17fc165865708e632941c240ed81da03cc3ef453188ca14c422b49758d4e23ea41fc00b0cde2dc41a446ed987a23ec47e8c5308b21bb2168c2d112f5018e62385fe80bb23ec481818311fe19ac457878f10a6071c02e80628bd713f42f545538fb6154c4ba40358f9600d2165c83f059621fa263cac5098e2b0a4f4c0450b791d1662988fd0e8a27a24f7c5b9013d17d65cf85f5173927b60da81b7064d27ae1008203064d006e00d801d017d27a646b844d130917a62f488fa92eb25d40bf49cf9352273a233cc3d0ece119c43f49cf874a0ee23a0c93d1b121d0239fc73f11f92276469843711390efe2dc83be8c370aac3e48362877f10cc04f42c18c360efc16049278e1a249a4d2cb210fb6273a4acc337193121ee59f89a487c323dc46983e08acb005408b856510f51b364f188fa87572e241d542d78d9a2402169c2d705a625623d9c7b31285279e4d9887e90ef23fc3888876847308e43fc46a38f2a1a9c35149e590a6071c42149e392021a9c48749e182aa1d7a2c7c58f09bd1486450852093471d1433b4985988e2192168c2d1033d0eae0cf83aa8b1f163c20844a9955e12a455648658f5e268a428c4eb0aa1195e64886568e372194428884487df1e9444a40c389e20fba02ec903115e1c6c06181c700b925ae27889848a4b04c4292485b833a066c26745738ae6170a1a5c8fb0f2a214c1a5408392d623da021c04300c2020a403cb3511e617b421488068cef216c33b43ab97220eaa4efc4f30aa113a61ea84e8811f23bc47b807b011d24461c0837d12211276482832909392776394890090ef21dc47f49d990d2262a3c5c94b16e60232308cc470f15149620088f10cfe18da047c08f12411316480845b11c9090624682410add077e262841f091907763088524807b077401e81de902f13f4416881692ff312423346758cea23f24b9c90505ba25cc17049618672272a2a2c85f11561e4c2a247b191f202843d849558a2a1dec0cc45d981ba25fa14dc29b120d142647c86d112aa142204fc5d90ade027c2eb432792c223ea05fc0bf064d275630182cb0c19273e4ae89a89347235c33b82cb85963172216c42d120522c647d80310d5e100235ac7950d69201e0cf84ba862f0e5c14b831687df217c1f74641900e268a118c231136a1904458840a92b3256447943ab96e223d44c883ab08ee2e244d446758f4a19d207cc3d501f127361d2817f1351272e479805103da02524d8c8ef155a12fc21449a5936a1324066499f935213240574333920a0ca4199424b849623ea410c8f303da2082476c9010062243a474c64d18a922ce48383970b0d227e30f86c68bd319ac3c785e8913b1c9c34d43e391fa1e941f145eb903e16342f5449991f60f5c3ca84988edb2e443b6471f920a0454224871e8edf240438c80728c7f1ac431f40cd819a26d432088b112b917b64cc88b884b323fc33588af04b217b22f3c5e70edd173e2e7890485fb179417e42f385e6241214ac999052919de63c867690ff31e4459460d98f2183241fcc771165088643f82208f5f21fc63147ad8f5e) (ReplayFast.packedGroup 6 0x14419c806703c21054041826906a609ac16f891f050e0ba400c82e30486044405d80a4810723ec47f86cd11f224141488375194a32445da8aaf11de1cc459080cd133213340f680a100ce10545b8808d136e179c5bd800512be1b244bd8221044a0e4c1c781e106ce0df461e89850d8a311c12f88f708ee2e1c3128ccf1202221469b8d5b010623bc42c88ff06ea23e40f680a100261052041cc5518ba26cc64c8cad02d225ac690893d0a2e1b5c3b683770d4614ac6a985b5112216941f6851d030a14541d286c71351019e47f86cd11f22414002895f120223bc398813d027e23ec2c586a710b21b2441288f7008b23ec35381890f2a04c43cc8273074e2712017c8fd0a9623ec47f86cd11f224146528c91155e26644778731164203342668bb516e2179c04689b7089a08945bd800512be1b244bd87450d8a23f466788851a6e356c3778b3712ba30f447b8477170e32445bd897b188e17fc64c8cad12d60ac449e85b50a2e1b6c40540058d9a23bc47c80a111fe24140b0890101ea001405c813d027e162c01780050d9a23bc47c80a111fe24140b080f511f607bc0338143027a04fc2c58901000a23fc47d86a70e4a1e9436688ef11f2028448281610b3a232c07a833910b20a441ba81ed108a1b944ec8849127601141ac897c80cf23bc48281fb06720a4447c81ed01421ec40f088eb139607641ac8066805f315461e86cd176a2abc47787311642033447c80a116e22dec47f8375120a1e444bd8c4718ba2664266808d136e32444c2890111f600140418d2102c21674465872501ea121c3d6822510b21a9c0a1813f0f7200bc2ce890506720a4447f83750d9a23e447781ed01420d6421d81550ff2084c10f810504f6006408b82eb0bbe247c49080ff044e1d8404585d6805f072465286c511f2050c48288ef03f60ce402881ed0522221469b8d5b0e6207640dc81d30f020dbc1be825f13663264656896b07621b5c017838d0a02354c105893f1a52333c44840b991de24140fd8051052223e40f680a10f62078447581d906b20b7c48f81a5050e1a42045c5e302c500be312885911aa137c086874301f1001647789050d9a23e405088ff02c203d40fd833900a207b41488d5b000a3154017800518aa23fc36688f9120a0a441ba8ca519222abc4778731164203344cc80a1187a161c0b080f511f6216448086a71ab6050c09e813f0b160a640008213199e187c1eb879502621fec06188ad04520bb426f8481070900be3d881e111d618940ec819b199e022c1ab858b02aa173c48f828705d2006412180bb005d022e61e86cd176a2abc47787311642033447c80a116e22dec47f89050522161c4bd8c4718ba329464884871332133404689b70f5a08944c286c5170e07ec0b0847711f6221469b83a906e2097c4d98c99195a25ac49e85170dae1db41fb86a30a56354c28085b51a42224465c83ed011606141d286c71351022e61e88fb0ece3264656896b127a145c36b876d07ee1a8c2958d530b6a22442d28cbb07da255428e400591de241436688f9014223fc0b080f503f60ce414881ed000a1ec40f088eb03b2022c1ab815500cd022e36688ef000a23fc3d8837511f62164009890080cf173c48f8287049a0eca009c0bd0171001648087a511fe1b3447c89050522161c1ba88ef0142058407a833900a21cc447d88590d4e04f409f858b053208bc49180130ff2084c10f8197048e09ec03389810346089c34b80e30116029c0848973022e04342eb8403020e001414082b50b721d7432286e50fd21f9a0b0c37511f223dc300879104d21ada07ac6cd11f223bc48088fb02c223f43d288ff0d4e1c942b981ed10b20dd407a81610d9a23e447780a1120223ec0418d210e6223f40f78b370d4e10fc42c81ed0286211438d886f0436329464888fb187a1b345da8aaf11de1cc459080cd11f22dc45bd88ff06ea241409e813f0b161e444bd8c470bfe32645c3847712ba2664266808d136e1bb424387ad044a221469b8d5b0d8a32b44b583b10dae0e342808d53041624fc6948ccf056103d63d888eb06c202e605c80f50619086e20886190b1a164c381418591fe0dd40c2827d02fd020e3898521010505863668bb5155e23bc3988b21019a266426688f916e202344db8c910dda121c61e87ad044a23ec42c8b7b120a0a444428d3711fe356c2c38ca511ee2e1c4bd86c508ee311c2ff8c99195a25ac18588ef0d9a086c3668bb5155e23bc3988b21019a266426688f916e202344db88fb187a2dec47f89050522161c4bd84870f5a21646ad8143199e058210dc7b1176a2abc3988b21019a266426688f916e202344db8c910dda23ec61e8b7b11fe2414148858712f6311c2ff8c99194a32b44b588f708ee121c3d682250d8a2e1c42c88851a6e356c27888cd0a522cdc4ae8ccf127a0ac410d48cd8c5223ea185cd2107621b5c3b683f70d4614ac6a98501071a0c2c65c8cbb07da14743bd87750772154c1d289a912ba215e1eb87b7166d214642c87b68437086c2da882d8dae27f213bcd2104ed0ac664888ff1122169465c8cbb07da147414089cd0771058659080cd1332133404689b711f630f4482865709e221d2069cd2101a6240a093c12702c2215c15848099a42240c4828d37110a27e2181cc9902d235246a583030d8a0984656896b127a))) (q (ReplayFast.packedGroup 6 0x23ec35388f910b205040a184b080a7020c20a402f91461f4c4b2861480331b3447788fb10b2004c482833911f201bc028800503da028400c8397071e24040b887650d4e03fc48f806901c6039401786cd11f200641c7890500260e4c47780a1000a23ec0b880ff123e0bc4398890106720aac224804511ed00be4128237125a272c2de821d0bee094c2f4816512062444148875e8033001436688ef11f623e4009805103da028448086a70e1a00bc47d86cd0026240435388ef0e62216447c88250142011400c402f8106105200cc90511f223dc3008195054e0c92009c8fd12020014386891a801f178c15b40058d9a23bc47c81ed014200143258141072e10543b58883033a23dc480801906c20d44009833100a22654267802f1192148448188fb102220843b989cb0e4a1d4c2b980530252057c0608921034a089c12b866300e2003a017c6cd11f200141cb88ef014200640f680131202050444188f701721484481401391de001436688f9014207b41cb876b11f6050448088fd082a00641b0835110b2004a011c2b11a51006600286cd11f223bc05088ff03da192c1cb876b033a24040a0888311ee105431281e10e620064017833100a2133c4698067120623ec1ba829712ea0c6442c868900de01fc0da81f100061d0c410877313961c2436c85950ea613cc29a818b11e2063c0c6857304ce047c029848905b2223c1d78023010101fe00c86cd11f200140a088ef03da02841cb888311ee23fc32584150ed6067401788d3099e01442ee8901032e01fc3948269014a02cc490860b044e19e44e1407f8d9a23e4017806f11de1cc400c8005028207b40508397110623dc198876b033a192c26788ff082a019c481868911f6216414b831906ea234c02885dd1202065c0ec862503c2130c488807f052e23dc46988f9072e026c33c867f06f616e410685d7080e1bd203fc60900fe094404588ff11de02841de83cf014a23c410988130c15022e22085b9011502060408264811717cc202407f907a20e4302406f91de028414380e7123d019e47d80050d9a23e41cb8141005e23bc398885501421dac0f68051003224040cb8415110623dc46984f111de177431280670e4e10dc2eb806f0e861c243b9406f8bca1efc46988ef014216e42c286790e3a24cc08985ea80cf17ec0f9806e805f23ec00c8067120623f434080050d9a23e447780a111fe07b41cb876b12021e940a0888311ee234c44e897506ea1054344886910b200bc10789dd0e4623c40f98407040a0d3c21d8763042610cc03f827a80cf0064002806711dd01be42f88b5091e0f3c431406791fa1b3447c80a103da0e5c4808141110623dc44e84150d1223ec42a88fd10d21a042fd886303e6081445a4019800a24141518d3719222abc36688ef0e622c840668999099a23e40a083970e7a02843b5844f090e10c4110822503da220c47b847711fe192c0ce8901170e10545b88bb500321b34477800511f202841cb876b03da192c0ce890500ce050448088fb0d4e133c0288855065601bc29a85290a5e272c4788753112901be36688ef0e6223ec27888748033240c6908885194a333c47d8c3d130a311c36282610dae022c26781fb063200643b8893d0a02354c32483770d46158449f8d29112232b464c80b70176062409887950f32247c0a28217047e01ba045c8fb10b224144428d3719222c8455785ff193232b44b5893d0a02354c32483770d46158449f8d2911220ac465c8cbb12ba1dec3ba885680df162c037406791f61b34477873111fa001447c80a103da0e5c4808141110623dc0458414800b0014046890100ce0014481808d0d9a240447c814311b623ea033c8fb0d9a23bc48188550f7e23e4050895111fa07b403384148163254c342408d811a241408a86cd11de0014481885511f207b405080b1082a02d40288993067205cc29480bc816b1b3447780b111f2028448081ed082a001448188fd0d621e9405a85350a5e23c444a40bd8afa076a05ac855116a0b543e683cb105502c604688ef11fe01ac36688f90e620014481885509e2050c09e813f11160aa400088fd05aa1f34452851280cf1a9c36688ef0e6223e405080b700ce03fc48f408d8d9a23bc39888f9014207b4002890310aa13c404688fb0d9a23bc39888f7000a240c42a84f112021a9c09887950c521ed40f9408d882a050c43a88fa811721542788189026218a429a872c80cf062444a862711e1001647d80051202019c04586a7112e1c9436688ef11f207b4050841511fa0144041408b8fa61b3447c8143133623ea033c00512021b3447788f903da028447d86a710b2019c20a851f0a6a14bc478808b00a2020a045c52f0a6a23c429488590d4e23f443c873f0f4a21a44bb86f90b8612f435c86bb07e61e4c1048233045a0fd434d828d119e22fc3e78254810702dc4da8894805f234c47e88790d0221a400a802f016a182a033c6cd11f2001448088fb10b21a9c0a184b080a723bc34080530c1602c413885de805f23f434087a511de234c215860b13b219d407080b1081e09c42014019997232ec13f82830ae10016002801906aa240439286cd11f20e3c1c98905052223bc050802f05be247c47d80ff0d4e2252017c019120223f435884d680331b3447c8005071e0e4c482829111fe23bc0f680a1005e) (q (ReplayFast.packedGroup 6 0x9360a989571081090e0e881d711de23cc0f6805112060dd419c801f0b7a05b40a68069050e0ae211fc06902d908be202841f0fe10736338816a8287062442c892a816323ec42980b112021e5435382731086118c23081c6816323ec42980b111e614fc48087950d4e08bc13940b191f6214c11988f9028602c448081ef0f2a1a9c477827300a2118c23081c7123a1cec36a89050bf607ca058c23311f2050c47a88fb11ee02c40f788fa816324043ca86a7026209cc23181c7039a06243da80b0839b08cc47a88f711de240409888fb0d4e214c3ca827308c6247447c81ed00a2071c39d867d039a19540a9423393c623ea117c461123906a629b81a8845b27444b5422b994a1b12114c0b50f0e1d0205acc3d11f6261405a8740844323ec3ce87cb0f9a100435582f6843b021c200421b95322ab40aa899e841f17d415840af96422a644d280ae841723ec35388590931081647e80690efa100a0fbc8f9117a20943cf41db824224020dccca51a42240c06f81da81eb348436282611a6a03d2069cc4718ba34d469081b91366098400d89ed028e034a0f8cc47193212044df41ef92021ea405d40f5993203d20f0c8fb0d4a1aba03cc9010d4e01e4009889508c21c8c0f941db8ee226b426940859a42240c4d680df010905e665c8cbb126a037c1418095067e05e20ecc03302a2255c42541d392021dac35384688393028c33741b99a6a2414690890313460c0a02cc8ef00b208aa0d9c9010d4e26740d1c7191179034e69089031346311c3b88c5d127a034c2808d290db622443b68cad06ee326435189b30a56006c4eb4181849e12ba0bec90510d624043538795126e09cc2318461049e26e20b2c901030205f4231846e81eb32b40b286ad01e9063e10b84270e6e09d20bac46302e9063636f85508317240438c883b09ea21b42284185822e04020bac4610c9d058647d83d70a4e05820b9c4610835059669a890519720fb423987890681058e294861d0aee098a0aaca991361039e480870d1235015669489f102aa039c3b68d3707ee01544fd4057920a34d402b41618a4622c20afc0f3098e051a0aac8d90db6015469b40af82d602ba0a2c9010e4a246a09fc4370add04a644688bc822711fc45c4105920e1c944c64097920e232c0944005800a2402024c68d0bf1001600289070092240c3e488a10d9a23e408981e7012e075409585330b5a16a442e836512a602841bc4049827e044c36688f90092239c47d8901000a04844834049920204fc04b88fb0d4e044c36688f902560014483804905561f4c3f087e3120a045419c8699020a05d43e188ee8093240447d86cd11f200144838049014211c447288ee8093240409f80970d9a23e408981e703aa04ac002890710ba07dc36881910326035c0f3812b120a045419c80490e4a029c296871f05ba0a4c10e88c4827f240447e8005120e1c9448d413d86d22682094c7110a1d044e0028907022623ec48086a70e4a22f2089c00511ee047c480410782ee07b44f44097812e001406b8900812f044c00289071206228404b82ab0a66001448381070b5a16a44a98900820f04a4089890310aa025c15586cd11f22094482811503ce001448388a109e216ac08383390a66065c2ce85ad027a23ac0c3872b0622247424b85110b8225344e98555043a111a09ec2ab032e16b447583110d0904a60898005120e240c4508097055623dc2ce85328227241404b896f05260a3c08383390556001436688f91202044c0f38115023e042418282dd043a23ec42c86a7133a20943bf894d0f36274c22381b28227240404b82ab000a047c47b410791fa2404358800509ae241a04bc005012e035c4804097800a241c04b87251201025e4828113000a241c48188a109e21f2442a81070d9a23e424b829b0da60c140cb85ad0b5223dc0f381150366274c4808953067a242c04b8529106e157447d854f079e1f0208fc9071196042608489068227001448389010e4a23ec35388bd120223ec3538859023e001406b890502260ce44838725020e1b3447c8497060a232c46188bb0b96026c10f81290a5220644b385670aba1a3c09e810506da1ce43c686cf0ca2153209ec905021e0ce434c86cd11f2079c002890711de028402885df0ef21342094c905022a079c19c877f129a0bca08fc0051202241c39288f71196011424b4113800a24044838725123623f2088c4631229043642c86ab046d04263928496820f041c47d40d7920e1c943e980d6820f240400289070e4a1b3447c81430d4e050445e899a820b20542d940f98c8e0dda07ac93d0a02039e35f889104c234a436d8d3d1aaa19ca042c5011aa614ac35f889104c234a42838d3d0109038607083a4807f00fc47b40e58cae2412071cd210d7e0e341d8880881c310a44d440cd899208c2060cd5b0a5502f64b2837e8177116c03c40b988da15fa05bc7250e521b2205accb907da0b82037c56100dd02ce1e788b4814b133c371408d8a02019a045c8150979020e17c81470be1001600289010f5223ec22d8078810310a44e7407f99761dc2038c8fb0d421c02037c6490a35019e6a98cad0c9222441fb8d290509015e28080551059014e15582910859006639a805680272164353851e800b001436688f9002623bc02881ed0142240438688fb0d4e014c36680191202) (ReplayFast.packedGroup 6 0x9ca036c013120223ec35384f511ea23dc311802508ba116c231804501ce05c407f87a30f4e017c47788f911ee23cc4c0805103da009c113806900da23cc09581ed00a2240c14883390b7a05b40a8814d024d01b648288d3049e158c4e481250bc1017e47d86a70f3a109430f83d7041615b442c89790a5208641e283d111621b8410182370b720d142718871080a1734260882e808b23ec0c483d710b222c2014c20302d50096480801311f619ac3ce86a70db9004e47a88fb11fe004c4808029004a096c02f8013004a096c01488fb120223d40228695113e04dc249806c80bf240c14b83750e4a13140b288ef00ea1174232846109261da447c8931037605240a588f30b16187c1eb843f00be1e44182890502ea18cc018840107e2225433f8217116e063439988ac80eb24043ca86a704e501b648087950d4e09ca022c25b120223cc022845d08ca1da2022c8f3066224043ca811d13c623e40f3814112021c940438165017a01b2012c0291202004c47f88fb01260094481859904d209ac02284650926221c47c404592021e543538272804b024c014890111f623d4022889f0026009447c813709261e5413986a711f5009647f80130052024c02288fb11ea17f44828075120211943098795121e23b42d184190e4e01ec1d0841704221b0c25e86c10eb21d5c3a585850c0e0094202836310d613ec1c34093808a23ec480801311ea0e5c47c846509aa16842d188ec808b00a447d8901002623cc35389010f2a243c13988f908ba0e5c3b4402991f6240435388f511f624043ca812f025223e40098045026e0f5c30f88f7005216741cb8093120623fc0a581490b16017c18280c301b323ec1eb867110a1011647a88f7025204bc0808901002623e41cb80290c3e036428581eb08c6232c02240d991f603644808795023a04e2080c8fb11fe024c481837500260a5c09488f9072e24043ca810108ba11540ad410191f624043ca8272812723ec47a88f70052021e45089010e4a04c449281650b0100a648088fb0d4e23d4094801311f223ec0438903028623bc1cb890111fe088c39481d304d209ac44381cb0c4a0a5c1b1812f0f2a16fc3cf846303d623dc4808131060a01140498905126e093c435859b06d200a2022c8f7120204c447d8795008a0f5c29488190ce224e442c82bb0a9a1edc1d1855908660af42d340938652240c18e81330476133c0808093058a18d2043c8fb12021a9c47d88f511fe004c094812f02d2227c47c839702fa04dc480850b03d62404230846311ee23ec3ca88530a72071c3fb88f10cba198431b8087112a15ac3aa87470eae0e7c23c417d91f624043ca827282d323e444f8137072e23dc480879504460a5c353831d0e5209a413583630a7216fc44a879f060a118c23081eb038e14943fb89050c6e20cc3ab823b030a1e120a1c8fb12021a9c47d89010f2a116c139413983e6115a097c8fb002604a447c839711e607bc33e896c8253278c47d40d384c2326402b822d1279030e47b841f0bca0902058c52908ad025647d83d70c3e030c04381f280f7106426d404392021a9c0944013846623e447f88f511f602c44818375120207bc33e87950d4e23bc139846308c2004c0a287250ef2114402181430c3e0f5c42c899d041624e433883e7108206ec47983a3067601440f6891f03ee025424f865500d2077c1ae811700c20974201820504a6126c09c839b031e08642024043920223ec35380130f2a09cc230846308a226741198013120223ec3ca86a704e61184231845103de23bc33e88f911e6009c02881ed02560932009c90111f61e54353827308c2118c0f788ef0cfa333c0588233176a23e46ad8c9111ea30f454c847f002607a40218013120223ec3ca86a704e6118423181ef0cfa08cc097807b046602c447d81ef0cfa24043538795002623e447781e911fe240c1ba86c9052209a413580fb0da2056a03dc905049e224a021cb210312187c1eb8859127219c4118882b11e210041d384cd18aa22540a1810d109619bc07f81bb11e62cdc19d853d123e26044c980510816025432a81df00f6069c65285af008625a4024822501be0eac4db86bd01a504be47c88ef03d223cc0fa802700a204ac482824f0499004e48088fb0f2a1a9c139846108c607bc477867d199e02c46908233176a23e46ad8c9111ea30f454c847f11ee2e1c23b84350a7a06e41198bb5187a2e1c54c847f11ea23dc23b84350a7a240447d87950d4e09cc230846303de2abc477867d199e23fc058890306ea34846ad8c91025e004c0be8291110a007c65281811a6e057459a8113099a1e2c4db87ad044a187c1eb885904061bbc49c867118aa085c0b58997115a201c21482d105da25ec0f88168802704bc11988fb03de23bc33e890111fe02c447c88f3004e07b409581c3072608fc482801283732c840c48045041608c441588f10286043442084cd0f16315444a81bb11e60cec4db899701fe01440f680950caa1eb448f8069044a018405f820511ae34d411582610371057647f890306ea009c0adc15b02ba1fd449c423f91e604ac47781ed00a216f40a88242825f14a40978233120223ec3ca86a704e6118423181ef11de19f447f80b111f223cc013805103da093447788f303da01440978901065a093c4788905112a0ce400f80ff047d)))) (q (q (ReplayFast.packedGroup 6 0x101c02785fb11a61004032848f11de07b405588e10ee6053c0138839035d036e02c801311e6257c0cd819d026e04b406d81ed0ee6055a06dc8ef03de23ea03bc21702cd019647b88f50026065c47d845b097210e44f7402d91ea23ec1eb861f005a01ec150405991f6241c480872500ca04cc00980591202065c03b81f91209019603288f880ef23ec1eb89010f2a23d430f807b120e216406d87bd09d6138c01880e708c601da06dc8f30d26076c44d4059802604cc480810511f623fc47a819701b606fc1c8839503f2016206dc133002606440c984cf120204140cb814103f2241202cc907098a23bc4808795002e06440c984cf12b61c940cb8905093a0ca414786a7100622f43bc85d5092e016420180db01d201a4075804d05d2112c3cd4141863a0a3c423413391ea23dc47d89010d4e041e48089070e4a22f408f410591ea004c4818197100504064ad877f0f3503c63e4862081872cdc47988ef097e086a047cc91018500be54c8cad005d004e47d89e3002500be448815f11aa10a41074013802623d2016c8fb10be19841844013920223ec3ca802d11fa1a7c0098705120d00b60168013120e240439288fb0f2a1a9c2df402d80262404017846308c200b403bc8fb120e10fc1eb861f0f2a1a9c228880102c6082c06c810910ce107c3bb83c5091900b608288f9120211842318013120e1c9408388fb01e20b0c4828077063a1274147802c80ef24040098907005e034a016c45b11de241c23084630e4a0b0c48286a70ef21e5400b81e908ba04a42288313020201dc0848059005a0c140478402805f0414009890111f604cc0a0861f120e23ec09080d708ae00bc4774141920e048406b865b11dd04ce47c845b08c61184477812f91e6014448386a701ae114442c89050712209436a41058026240447b810511f504a64838451023d041648381310e4a04140b2845080ef241c47f80770cbe258a093c90703161a2a069c8fb0d4e1e5430f83d70a52216433881270406118c06941278f2a187c1eb899d00f6114205fc8fb08b612e43ca86a7017d047642c83d7068e1fec1cd818705fd041e009890712061f24009890111f6240c080c9070e4a22842868165092e16a42d6896500621cbc3aa889481e323e422e845b0e2d039e1dd80d3857e125420240c78d6a2402061c22b01a502fe47d83d70c3e19c411740bd987a23ec47f8c8f04b211cc4c28d210e81024e47d89010f2a016c22d87230271024648288d311f6199c49981670a06149203ac70d00e901f647f82910706110c2e8402583ae0c82009c8fb002623f401289010f2a1a7c382407991ee10cc2f2856e804b23ec00988fd05ae004c47e88f511f60094480869f0f4a189c44a818911e1011630f88fb07ae1e5403d84250dce0112012c07d11f2004c47e88fb004a0e5c35089010f4a225438687290fdd009600988fd11f61bbc47d8013120223f43d2807911f619f400988fd0d42237447788f300fa2404073879511ea0094148815c80f3241403c402591f223ec01283970d42024411189010e520fba048c25911f5009647d80250d42214c482890111ba1e5447782590f4a09cc33e891b114a189c05b8723123a23c44f288f7041223cc27382fd004e1894167811b0fe611f4341407d91ea23ec48189010f2a024400988fd11f6240434f890311f201f41cb87a512362294313872313ca07ca048c61f07ae01ec04a40878256041a03ec01311fa23ec480869f0f2a209c477807d12621174139407d802623ec47e88f511ee240c480869f0f2a209c47788f90cfa263c02fc53902620fa439640258d420a72009c8fb13c623ec009879d11ea1094012861f120205cc3738044805f24140dd8992804b004c47a88fb00be1c440b28025038a00ba012c8fb0026017c01284c511de26bc498825b120a07d40d9407391f6240c33587c910a6261c03a405f91f2009400988fb12021c3403983970d4e13d4436805f038a093c1f3405f91ea004c01289010e1a0ed447788f911f601cc1cb86a702e213d4436808700ea03fc33e838f072607a448286cb0522017c1ba86c904d609bc134894305ce03ec03e859f0da201340e8806906e603c43ef405f91ea004c480870d11f223ec0128073072e1a9c27a8075120a0e0c36583b511de05c4436808701ce19f43118d5b03d2333c239879d084a30f454c8c8f08123294048802511de24140fa88f50026017a048c08f01221fb411e83d3109e1c1c37d4091817e2e246908c55176a11fc21a853d0b5e089435e8261101224f43b888d7132e26dc25a8b710145021e47d879d084a214c4a086eb0442247430787470e9207d4157834d129d01d647d879d120622bc33588530dd6088421083c280e70ed4477867d126101b647d83d711620584063402591f6278c48088fb00261e7401286a704e5009647a89010026118c23080450026240447d88f511ee0094036870d11f20e5c22e845b11de1dac479846108c61bcc311807303d6021c47d88f512061e9c3d188f9072e116c477813708ba1bcc0f583d90d4e0c743b588f308c2118c14b879d084a01d449c4087920a24dc435824f0b360da426e4075920623dc10b86650cbe10042cd84ff096e07942f080910b720bbc4278867082501b648088fb00261e74353806d08ca09ca036c8fb002601b448086a70f3a) (q (ReplayFast.packedGroup 6 0x1ed410189c701cd00b647a8013032a23dc47786390b9202fa014c8590976009e47a801311f62a6421883d70c3e14a433880290529000e6488bb5187a2a6423f88f90026013c5b881c90a7a23d40ca80a3129626dc3d6822511ee11dc5c3819b033a00446ad88fb11e62cdc0668431188e26141158057120207b402887950d4e04c46678039199e23fc47c8013009e066c02b8901176a23d40ca8a9908fe2dc4051894b136e30f464888f3166e03342188985188e072429e87ad044a23dc23b8b870022356c47d87c7007a000c690802d120a34d4013803b155e329407a8617074a26a4214815f01e6131c180874080732c84032809b0c3e082c49c86711a42000439183a301260984055888b155e02bc1d28767193208b449e805b155e333c47981ed166e2a642f5806111e60ce40288945034a1de401c820480c309dc65281a9195a224465c8cbb07da057c3bd8553061d016e48288d30c16016c47d87950d4e19c447a83d70c3e077c4b48d35120a024c557893901360e9c5908ccf11e601440f68b371ab630f454c8945023a09e43bc884118aa05ac193806100d20cec1d689cb0109016e65280f4807723ec00988f511fe0044027805711f2066c48080031ab632445da8c3d153211fc5b881c90a7a0654051894b136e1eb411288f3166e03342188985007a00b448288f711a6065c21c8119017d009e47c819511ee234c479812b02621a9c02881ed032e0d7c25281210e4a010c2348165112a1de409280270f4e1e8c06a80690bc2076411389c9013e175c37f84010676045c1d1821507f100b669088f911e604ac667879500a207b42f5808703f6221406f803b0d4e23cc47c81210e4a11a4016403b994a1d0469b82d3075209a439480ab00b600b611f8026800723cc47c812b199e23ec47f8013009e015c480879500a207b46488bb5187a2a6423f8b71039214f447a81950146252c4db87ad044a2cdc0668431130a08ac47b8011032e214c290803b120a1efc048800311f6004442988f90026013c02b8901032a23dc47a803b120a1efc048852111e6333c353879519222ed461e8a9908fe2dc40e4853d0146252c4db87ad044a2cdc0668431130a08ac0cb845d092a16e46528077028e00b2001c02703c6075c652800302f200b2001c8f7000616e403b402d8ee224f428b802c80ef23dc48288d311e604ac0f680cb02ee0cec0b781170bae10cc164403b91ea23e4009804f00ae24040ca88f711e604ac098805103da16f40bd8077002623d40cd88fb0156000401d4077804e054a01ec8f30f8e333c00888fb11f2004c02789010d4e1e546488bb5187a2a6423f8b71039214f447a81950146252c4db87ad044a2cdc0668431130a311c47b8477170e356c0cb89031a3e148403b8aaf007a23e402788f300ae04ac02881ed0b7a023c479805700a223e40f6812b0b7a05ec04385eb01be0ce447a8013009e2404008819511ee240c29088fb10a6347c66786a70f2a2ed454c847f16e2028c4a589b7187a324459b80cd086226140e4853d0f5a08946ad819708ba125417c8099194a1d0469b87bf135620741df8404811f009c0a9403d920a023c46987bf0c2e0e944d48429007a2b1456184c703fe201427e83e113560edc2a284cb0592229c1fe83df122502666678d5b11a634dc652874080ef07bc47d405791de07bc47d402d91f61a9c49c885911ea187c1eb89051ab6004c0cb802d00ae118c68f80e70fe6201202ac05504ed013e00888f5120e013c48080d280b30b1c4a1404f920e23e447a88fb07ae187c027890103b61e54392807b11de0594097404f91ea23ec47b804d92021a9c083403d953210a40e6403b83e618fa008c01111f2278c47d40118022004c02c819511ee067447f88f50076004402c8013032a23dc48088f511f6062430f813108b604e40c38640807723bc4808131013600044438013033a066c48088f5032a23dc098809b00020ffc47d879503121e6410b8077099e013c47a861f0026257c480853111f61a9c3ca890306ea0a5c1eb819b033a133c1948833063602241ff80ab009a003401d80d90a521034500403b91e607b4009819b12be083405588e1001a105401d80990079013e49b804e813723d447d81890c3e271c09c408984d21fe203bc8f50026065447b80651201013e479804f066220844e588e1015a003424481230075019647d879502620252008c0590026066c0ce84cf032a23dc4af88ff11ea065c47d813700ca0a5c18e8141014a0c6418b890511e60cec1978505138224dc48081310d4e0cd41b480771202133c47d8853002101de067883509ba1464411809b00ee0222067c19511ee2414480813111f61e5414b819b033a133c067824f08c609ca067c19511ee24dc1b489050a0a1464411809b00ee066c0ce88fb07fe101c20083d70d0e07f42a3406580ca2402044c1eb11de0ffc055804d11c200340f1862d0206075c0ac80690c6a0a1c044407784d20dea032c90311ea004c02c8195033a23dc47d813100ca01dc15180cf120a101c2fd87f680ef0164009819503360674267890300ca23d447b813111f623fc429801191f61e5429c8011080e0f5c10e40118b160ffc000801100ee1fda032c8f5002601640ca88f70262240c09b819b033a133c47d88f30662214c06d82ab05460ab406789050122) (ReplayFast.packedGroup 6 0x11fc47c801300222dc40e4853d0d3a0654051894b136e23dc4af8197192200b46ad80391202333c015807907d6234c557800d01c900ae5da88f9032a11fc5b880a3129626dc3768d2111fa23ec350845918a630f40e4853d0d3a265c30188f708ee2e1c4af819711e62cdc3e380cd0862018c0728c9910d21cfc144898b005612a404040398006051447e402d91f6000c47e845918a62ed461e8a9908fe23e4009801116e2072429e869d11ea0654051894b136e265c3018c910dda08ac47b84330bca107c10081b51a4211dc4af8197028a24046678261005a07bc47d402d91de2abc016800d00f2018c4698c99120a34dc1168ca5110a1b5c49e808c805b23e40ca8b8711ee2dc44af8bb511fa065c23f88f3166e1f1c066843100c63264116893d03da10a44d483a5077206a469489f10b8a27cc037893f11a621a44c585d7002a159404f817706560c0469a839c804f000c47e802d002623d400888f9032a23dc0cb80270c3d00b61a58900805708b449e822b076214dc0d48054803b240c00e4027883e21f200ec00311fa004c47c8011032a23dc47a81970c3e240447d88530d421e541a582fd0701006648281ff036e23ec1eb88590ff621a43ea802a802f24043ca80168023000c47e8145120d000e008800311ea0114480401191f6278c47c80130022000c47a819511f6065c0134011920223dc001803b11f223d400188f7003a004c406895f1292066c482802d1ab6221469b8bb5153211fc5b880a3129626dc47d879d0022109400c804d155e1a9c0148c3d188e1ebc5c38477086a14f43d689d507a61bf469089ed08e6065c6528ccf008e1d0416589b318ba01c462a401980322402006c197153210c425d84750019006647b8019000600ea00cc00308e6004c47a88f9002232945da8a9908fe23dc4068b710146252c4db88fb0f3a1a9c00e804f155e00a461e8c470f5e2e1c23b84350a7a1eb44ea8197007234840cd895f12921c3421289051a6e22140168d5b00a223d4009800311ee23ec353819700310146647863110ca014447b8131084a228c46585ef125e04443a5856e80a3333c3a04019884a23ec3ce861f127225e400c404f8d4e1aa2026c45b0dd100a601488fa805b133c0a04027805a241a012c3d70c3e21642948202802323e400188f50026065c4798011032a241c45187110a1e0c144638905020207d419c8115043e23bc16d838b052601ca008c00311ee240400889050075004600188f7120200ec479801100061e5c47788f90256009c009895f0bd6009444288fb032e23d447b804712021a9c01c8d21155e11cc6678bb5153211fc59b80cd099a1e2c4db8431187a311c3d7866f0a7a1eb44ea8b7108ee2e1c6ad87c71a6e32943a080bd08ce0dd407680e0808f24044518043035500ee47a88fb07ae19b442c868903c2271a01cc42511f61e74457863d0dd6249a016c9010d161a9c0d1402791ea000c40688f6804b23d447b8003003a2402008c00311ea004c47c8011032a065c0938900802323dc479833111f204ac00188f50026065c008819d0336133c01288f5000623dc00e8900804b0c7418b401d91f61a9c09880748023241c4518096800723d400180130022070400e81970a76165c48040118006004c47c895f120e004447a801d1202034a00ec8fb13c6000c009819711f2257c0de801d004a264c48281f912010096001801311f2257c47a88fb009a23da00ec003002623e44af890711f61314477400d82d60a52001c00313c623ea001c011000600740068900803b240447d88f50c3e0f5c0c487950d4e02c403d8939138e0e9c086400d800632445da8c3d153211fc47c8013009e2dc40e4853d11ea0654051894b136e1eb411288f70022356c0cb88fb0262329401c89031a4200344828d35126e234c1b4813d00f200740db85c91232333c01083e90ca631542b480b5022610c200ec013032e23d447c804f032a000c47b800d120a234c03c88fb026224dc1b4850510d623fc01c890306ea1a9c0ce801d080e118c1e4843b053e101410987b280430da412784a10801007649b89050541003602788ff192200446ad88f9176a000c016803912060dd465288f50026065447b813111f61a9c3ca8c3d153211fc5b881c90a7a028c4a589b70f5a0894667803b003a103c2e485830bc603b431c8aaf052a10c44c2800d00660142006c1eb1206221414883751a4223e40ca88f7032e34dc48b82290e82315465c83ed126a037c0068047048e091412480d1094e03bc2b7830512460bd4172826d004a0ba200ec8f9009e23d40098195000623fc008803911f600ec47b81310d4e007469b803300a1007647c804f176a23d40098195153211fc5b880a3129626dc6488c3d039214f43d682250006329447f80111ab600e447d803b199e240c4428291003e0dd469086a70f2a007461e88fb004210341f684810e82235c4cb88e9041500760bf801d0e82261442c80bf155e009a019c90305220dd40cd819d006610ea028c86b11f6101c127813a807b240c1488375015a02ac019c58b0f8a084c02c401d91f6235426f801d07a600ca006c90305220dd40ce88fb011210ec07d800d07ae00ce48180f7014e00cc46089428077004447a80d2807323d400988f9009e065447b80030a7223ec42986a70f2a23d41eb861f0a52))) (q (ReplayFast.packedGroup 6 0x1dc433b8c910e1a26f4012847b08a500a601388f7000a23cc47d89010c4214e43e5806e804f004c4828907122e0e5c0258075004e0014479889f11f5009e690801f91ee00144798917120e0e5c47d89010d4e2164274852900ae137c00f87a90039007e5da8005166a23cc009890716e20d244a589b7187a23dc23b8b8716420a9425d87e50e162644308800b0a7a1eb41cb8ca5199e2404557895d13520e944bf801f00521dc4130893d004e00fc648870d026221b40364075872e050442d809c80af001447987ab00ad004e00288f311f6240c00980739202237c294407188e2238c477401391f600144798905002623f403880670ddd01c647d801311fa240400288f31206017c47b403792021e9434f878f0e1a170a009c00511e6241448188fb1202004c03386210f961f340374013800a23cc48188fb120223dc00986210a721f2c037401391ee00dc00288f30026240a01bc8ef120e23dc00288f3122e240c47d853900e200dc217800100dd01c647d8903000a227c479406f9202271c008406990be157c29383cf11de22d418f4067920e0a8c45940578c5a015a030c8fb11fe1e3c390866b115e01843e8849080ab23dc00288f309f21bc402a86390361016e0e7805a80cb001447981d5026e027431685c8806323ec0c1803080c70f54484406191f623fc0c185db0f1e19ac334405b800a23cc0ee80a103d206541ad897d037615d202cc80f12b9014602885ec80af172422a40558bc61e0417d405386ea162c3c84051818e2aba027c907052e052c0a483150b160dec418404d91f61a9c3ca80d88097241c0a581490b1608e441840478bda2cd44798b21097625744c4403191f623fc38c84b300620f02022c901014211c435988ee8083240c27887fd10be0f54160403d843e16c201dc68d12c100e601d868c8057279c015803904c2324436b8473007900fe4bf8958805b140446c802d006603e201cc9e7134e00a411680388053329401440138026240201cc261127a00e201ec771005e24f401e83768073140446c803900661d6a01ec50100661a8a01dc5ed133221ea01ccd530c9100ce6a980c0805f356c3b6402d9ab6190a015c6030d8900a630686c48047183435e4021833e117a00fc33710fd007605d890080330a8c029401581722402004c8710011004e29c813112e224043d4863908b610e413984d907ca122c1e3401192021e543a7400f920e228c2ce8096801b1d24652807e800723ec4f188f5002623e4008819511ee00342f181b711f6000c47e845918a62ed461e8a9908fe2dc40e4853d0d3a028c4a589b7132e180c0cb86a10056003c00188fd11f6003400988f90022065447b88f5032e005400f88d3023210dc48083e9004206b4415400f96420f5c30f885908ea1f6c27582310b8e20a400783470832152421888f3166e06ec0f98c91096e00642c88063000219ec3768c9903d616f421d822d0082042c0258147110221a441c801d012a356c071401f8026065c47a800311f200440ca88f7001a00542e4801f1a42240c31c8aaf11fa0e6401588fb0d4230f46298bb5153211fc5b880a3129626dc4cb8901199e1e540148c4700c60b2c011819511ee240447e87a50b9213e42f1819709da1d4448d4023966a1d9469b800d03fe06dc48c840f11f6000c47e845918a62ed461e8a9908fe23e4009801116e2072429e869d11ea0654051894b136e265c3018b8712be32441158c99194a0984116802f0dae24f469485b50b8a12aa00fc62b0c7613e447e887311f61a842f1880510a622ac453881b0ba6150c2ad87eb09dd0056015800311fa23ec35088f5002623e4008819511ee00342f181b7032e24043ca8131003e1a0427e88d310d20f8401f898b005a07ac4778015120600ec47f8375004623e40ca88f709fa23cc095819b033a257c0cb85bd059a00cc01e840705f6093c0a8881711f200f431a814d05f5008e42681350556093c4a18407079a1e8421d401f999e00ac00188fd11f6007c47a801311f200440ca88f71202000c47e87a511f61e54667802b0d4200342f18197100a00e468f87f30d0616ec241847d0235007e3b288f3120a000c47d88fd08b2314c5da8c3d153211fc47c801300222dc40e4853d0d3a257c59b80cd086223d40ca80a3129626dc0728d5b065600340ff81b7120624646908d37132e018c62382cb0256180c47b8477170e23fc648801f045632641308ca5045a1b5c656893d0a02009c6a983ed00de05b4011893e80772404350842509c2071430f862f138d00e669b800d0fb230f40018c53176a23d400988f90022065454c847f16e2028c4a589b7132e23cc59b80cd0862018c62382cb11f6065c47b85b71922326411688fd08b2072429e869d0c0608ac49e85170dae24140db8477170e257c2808d5300de353c69e8d2903520ee465283a5195a030c0438082805b207c43487bf0ffd008e0aa80228057000c0a288fc801b23ec00188fd005623d4006861f11f6062400188fd083e24043ca86e7105500ae326820b1201009e4828d37110a1b5c2808ca500cd007647a801311f200440ca88f708ee2e1c5b88bb511f6000c47e845918a630f454c89da801b23ec00188fd001a1934480820a801b000c47e88fb0eca08040b581b509be23d420f8027003a23ec00188fd08b2314c5da8c3d1532) (q (ReplayFast.packedGroup 6 0x5c4294885901520db400b88ef03d2016c1ad897d0342031418380dd1152085c159857b13bd0026000800711fe23ec47b8689038a01ba003c8fb000223fc01b8c5511fa24043868473176a323c61e8ccf000a2cd447989051a6e001c483800f114623dc41f84230a7a002400088ff000e003c47b89070016075409b88fb000223fc01b88fd120a0ca445189010e1a1dbc4948861003e03fc47788e7051e23440f4801506ca0c8a005c00111fe001c00788fb1202241c47b803711fa002c24e800111fe003c47b890711f600dc47e89010e1a1e3c00288f30ede24a442c80ff11ce13a446889bb10ed002607886a70ede24a400f8d2100a2239c4428049033226dc34e899711ae163c130802d127a003445e8108800f241447d800111fe00dc47e89010e1a00144798009000e241447d800111fe00dc47e89010e1a1e3c008801d003d00460098001120a002448080110015001e353876f1252007c07f8291000e0e0c47386cb11a21d7c19d841c800f23ec00388f2802724141cb800111fe002445188fb006e23f4480870d0f1e23dc2ce88cb002604dc00e80551206214c0304013800223fc00488f711122404002801311e5005e1ea85790e9a018a009c8f71196167447d88ff0e1a228c211878f0d4e1f8441a878309d21edc2c485b9079e04fc27b400b8062240a004c90511f6000447f803711fa24043868bb50f1e0014479800903aa008c3538171003e02a41b680ff052223bc005838311ce23440f48015082a0cec2a0884510b1002e0028001187a2cd447d88ff12021c343538051007614f4346878b136e1eb401b8c55132e23dc3c78905003e0a440b887a70f4626f466788f30a52216400d8237108a3484433800b046a0d14014400b91fe24144428d3708e6323c479802711ae00944f688f711fe004c0d0862b105d002648288fb000223fc01b88fd12021c345da878f000a23cc00586a702e214a442c801906da03fc422833b002e00841c18008804324144808001002e221461e8005166a2c8415288f309761f9401d853d0d1a23fc02c8021136e1eb447d86a70f1e1c341b68aaf1a6e11cc6478ccf11ee2e1c23b8047132226142c7801b1a42098436b802f06ee1a8c0198501127a32943b8402991f6118c1eb88b0804f163c13086d7005e0ddc35180330a0224f46528770804723ec00088ff006e23f4480870d0f1e007400fc903120223ec47f878f0d4e26f402e82070df9007648080750d4e0112004c8e70011006e29488fb0d4e23fc3c78183049600d43fb401791f61a9c47f878f1206092c02e400b920a005c008800a802f23ec00088ff000a23cc480870d11ee2164098806d08c626f2008c195072e000447f89010e1a23ec3c7800511e61a9c42c84e906da01f402d88ee801723ec00088ff120206541cb890507060a8c1b5800511e6240c1ed818300d2071a000c8fb00022404353890e8013234400a40018002240400588fb000a23cc40840018002001447d800b120223cc39286a7117a2672003c90111ee0024465859d0d4e1c9425280430022121444a847b046e22643d1884f088a17843158007096e15642ab84ac802b043c3af40018002002c26288fa8003000409b81d5002a2414480800b0e4a23ec47780a103d2128c36883950722065c0c981910516006c353801711de07a40508905007a0ccc06487790b3d005e00b88fc80370054477800103aa07a409b80a10da2065c0e788031205000600588fb098a005447781e901422414480800b0e4a23ec353801b03d2028400288f3072e06541c1806b0c960d6c4be814b110e014c2c580011206176430d806912ca010200dc01b003a002c00b88fa803b007418288bd02110076482828f12021a9c47780a111fa0ca4473810f0ebe1de41ee401b90b2001447985291206228440184f1032e16a42d6850901661f0200ac01b001623dc2ce800511e6232c03c890512021c9447d801f004623943d4801508e211ac00e8128804723dc480800511e6002c47d86a70e4a232c2ce807911de028400e88bd023d007e0028901001623dc479859d119601e4026401d800a23cc1cb807500ca0f8c47e401b91ee002c48085211205004e22c88fd11ee27b4009400b91f6278c005401393d6120419385b90f75002e00e800b002623ec00288f312021a9c483819506ea1c543878893072e251c3ea87d70e5209a4135801b110e23bc0f488ea803b23ec480800511ee23cc005868911261f54037400b920e004c482800b032a1b2400f8013120e002c365800511f624040ca8905016e019c3538383052223cc48b88590a52211419d80230f520072011c8e70ebe0f7407f8894803f152c47e401b92021ea4045400b800a23cc47d800b11fa1bbc48383971202002c47e87a511f61a7c47b8013120a001447989170dee21cc00d88fb1202002c47e800511e6017c47b401b9a42006c00f843d03aa01940cb862d0ec619641fd891a8037241c1cb829106ea052c0a48307009e162c14c80fd06cd002e47d890100161ea400e400b800a2abc2f68bb511ee11dc5c3800b13222dc4385400b976a001459a8aaf007217b43c589b7187a23ec01388f30dde31544cb88f708ee2e1c005853d0f5a00a44828d37002622146528d21199e24043ee802b003627b44f581470046098436b802f06ee1a8c0198501127a) (ReplayFast.packedGroup 2 0x11ea000c00086cd11f1000600088fb12021a9c48740019202001c06b800711f6240400288f300021a9c38a4001872e000447f89010e1a23ec004800b039e01c4251400b8012000447f88fb000e139414b8343032a0e5c480870d0f1e001447986a700e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080000800000000020002000000000000000044010000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080000800000000020002000000000000000044010000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080000800000000020002000000000000000044010000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 76, 86, 90, 157, 173, 215, 235, 250] 0x400080000800000000020002000000000000000044010000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
