import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e3e78e8ae09f1b3c7456f4f8b9e3a2b727c4cf3d15a93e1e7928a7e9f0b3c9453e4f839e4a29ea7c0cf2514f13dfe7988a5c9e573cac5264f7d9e56292a796cf2d147d3c867968a3c9e6f28bc79b8f2114413dee79b8a1c9ef323a42144f7791da0fca7bac8eb04493dce475811c9ee3239c0834f6f91d602127b6c8eb01053dae47580809ed3239c0394f6791ce00ea7b2c9010f02271c3c24f63920a231c7b0c68110153d7e48087250f4a1dfa7aec8f30ae626142b84f5b88de18327acc4fb0ae13d5e2ba84eb0aa13d5606c88ee9ea7304c3428c149ea32fd47808bf69e9f2b9c2798ae89e9b17842f185e50bce3be4381870712253d2e0b388f29e9323ac78c811c9e8f23dc0f681f311e614142ea4f4591de03546f980da9e871f843f18ef49e83295452b8f3f884e23d278ecad91dfe2b6a78bcaf715f23c6678c85070a1223dc08d89049e3323cc08b811911ee142c4824f2795ce25145744f2396262c5478fc139028623c429588f29e372c147838b069e53119c05788f89e772b14561893f15313cd655680c3155d3cf679e8abf155a2abc7978f3d1e663c9455f8f3514de29fc5488f3d1e4a3cc455f8f3515822a945538a99151a29f479d8a6c9e5f2a0c49e8a849e6b2abc5568a651266299a79ecf3d1e6a3c945408f3314e63cbc5318f2b14a63ca478d8f1f1e463c9c78c8f171ba637444f14f179e2e27c278ccf1913fd3c9e7938a089e473c8c50b4f1f9e3e289a78dcf1b146d3ca67948a449e6b3c947998f311e563cb454a8a9715062a1453f8a6f14e229945338a5f149a28fc79a8f211e3a287c5108a1b141e397c5064f35945e28a451580cd1e693cf67928f331e622aa45558a991e722a4453f8a711e77297452a892f14ad3ce654c8a8312722a1279bcf3714163bec5064f379e3a283a79ac49f11dd3c9653a8f0514ed3cce7988f2f14c13cc67988f331e4a3c8478e8a31146628ac50f8a211436283c72e8a0c9e673cb45204f319e56293a797cf2f1e5a3ca45214f2f9e562942796ca391e0628ea795ca471dfa2922794cf1b1e4a28d278dcf1f1e36289278fcf231e3e2852791cf271e46281a793cf271e5237446e789e09e533c5c4f74f279e3227f2792cf1b1e42288a78dcf1f1e36284a78fcf231e3e2812791cf231e4a373c6e689de9e4b3c5c4f64f239e3227ea790cf1b1e3a284278dcf1f1e36280a78fcf1f1e4237346e589dc9e433c5c4f54f1f9e3227e278ecf1b14023c7478f8dc91b8e276278fcf1713cd3c7678c89f49e373c6c78e8dcb1b92276a78ecf1713d13c6e4fb8f1991d627ca78bc8e713c93c56004897b00153c4e004897900153c46004897700153c3e004897500153c36004896d00153c2e004896300153c260028923000d3c1e0028921000d3c16002891f000d3c0e002891d000d3c06000891b00053bfe000891900053bf6000891700053bee000891500053be647688e9121d3bde47588e712193bd647488ed12153bce47388eb12113bc6471800a9ddf23740054eed91b6002a775c8d900153ba6443800a9dcf22140054ee59106002a771c88100153b863de800a9dbf1a640034edd8d2e001a76dc695000d3b6634980069daf1a440034ed58d1e001a769c68d000d3b4634580069d9f1a240034ecd8d0e001a765c65500053b2632980029d8f19440014ec58c9e000a761c64d00053b0632580029d7f19240014ebd8c8a002a75dc51f000d3ae628e80069d6f146c0034eb58a32001a759c517000d3ac628a80069d5f144c0034ead8a22001a755c50f000d3aa628680069d4f136c0014ea589b2000a751c4d700053a8626a80029d3f134c0014e9d89a2000a74dc4cf00053a6626680029d2f11440034e95889e001a749c44d000d3a4622580069d1f11240034e8d888e001a745c445000d3a2622180069d0f11040034e85887e001a741c41300053a0620880029cff103c0014e7d881a000a73dc40b000539e620480029cef101c0014e75880a001a739c403000d39c620080069cdf0ffc0034e6d87fa001a735c3fb000d39a61fc80069ccf0fdc0034e65878a000a731c3c3000539861e080029cbf0efc0014e5d877a000a72dc0070776001272cc0070772001272bc007076e001272ac007076a0012729c00707660012728c00707620012727c003075a0002726c00307560002725c00307520002724c003074e0002723c003074a0002722c00307460002721c39f001139061cd80089c7f0e340044e3d868e002271dc345001138e611b80049c6f08d40024e3584660012719c231000938c611780049c5f08b40024e2d84560012715c229000938a610580009c4f08240004e25840e0002711c2050001388610180009c3f08040044e1d83fe002270dc1290009386609380049c2f04940024e1581fa0002709c09b0009384604c80049c1f025c0024e0d812a0012705c0930009382604880049c0f023c0024e05811a0012701c0690009380603380049bff01940024dfd80c600126fdc061000937e602f80049bef01740024df580b600126f9c059000937c601680009bdf00ac0004ded805200026f5c027000137a60028025000d379e0028023000d37960028021000d378e002801f000d3786002801d000d377e002801b000d377600080130005376e000801100053766000800f0005375e000800d0005) (ReplayFast.packedGroup 6 0x41de74e8e999d32177283dd04711f61a8401988f110b237ec01a8def1bd63bec06787b720d240e62948873108941a647d86a110b23f7c43a89010f2a1b54422884b0f121e0c761852f1d063bd27b1c9050fa63d8a823c0311e7e00cc47888fb1bf237f401a8df11bd637b48239069207200c401a88fb006623c479f90691f76241c48087950d3e409281cc8fd207223c47dd89070516240439287950d4e1e2281cd01d04aa241419888f30a0a23dc4988f5512021e5422d904f091d3eee1cb88f91ed3400c480505992021a7c8125069a08e00c479f803311e223ec6fc8dfd006a37bc6f88deb1bda41a447e905920d223f48238f19202a00c479f803311e223ec6fe8dfb006a3c0c6ef8def1be237ac6f68efb1bae033c145906712021e5480188f92052071c31488f51ed2123c246807508c20054043900120ea065c48387251f7541667b99059203a09544988905066223dc28288f29f773eec48288590652413412b8e95044640e2834d047202a00c479f803311e223ec6fc80351e0637bc6f58ded1df641a4483885920e641ec6f6803111f6405479f8033006a377c6f78dd7019e41dc810507ba0b224c447b890120061a7c47c90610daa07b4247848d11e6118427f84f91dea410c7608ebf20f31e943b15021a0ea40847b4507791e2400c480507591f2065481450738f2a2402838c529109941be77a906d8a5a412674c854aa0d341a480a80311e7e377c6eb8f6b01123da400b8076a0d300c479f803311e223ec6fc80351bde37ac6f68931201237ac6f78dfb208e3c6449890671bda00cc80a8f3f11e223ec83488fb0f2a2402834d06911f240a40e3819710b21edc82450099ee6416682c8615201141ae3958ef4a0d300cc47888fb006200d48018900a0cf05c4479506591ee17744d985d4a0c7240422d87ad0f05418630f88f4a0bf3a4c7598ef8a0b723ec246904b1d263acc7e8905aa0bb1bd437b8912a0b73be433286d2a00f401c47d505991f2071c7aa90578c52415624789950919411e823901500623cfc6ef8dd71ed6021c00a80751ed13dd680b901d1eea414e3428904a0a33fa43ad89050cf640727b9c7951201411e82388f900623cfc01988f111f637e401a8deb1bda24c47b983971202241c3ca8725209e123c22d8f550f561a9c3c44f739262411c47c8f731bde37e46f68deb006200d401990151e7e23c447d8dfd1e0637c477d9029038e06540cb862911ea241c48087950e4a123c246845b08c23d543d59051120223ec34f9024a0a323f47dd89050652095c11190391d2a2164826504f8c3e23d2826c8f111f6412c27184eb1dea3be435186590da9412e478854b134e15227ddcefb1bb2231c7f48ef50a46138c7dd5049806623c40188629006a123447a8f031df64124019852911e141267ab854b0a9a410c27185770af640e433d86751dea3be439684c31d261d842e3889d2081411e018803511f600cc4788f3f20062402808d01111ed411674f8ef4a08723ec74a8fd11df23b5c36950419176230c489503f856e259415c503d9d2a1d8a81dced71df140e63b189cf0eb940de47e86e913821b9a7b9c0311e7e00cc47888fb1bf600d46f08ddf1bde37ac6f68dd91bae23cc4808795200623e47b988f9120223cc0fa81711fbe068c19888fd0d3e40a41cb90369ee707b40b88fdf06563dcc09080190116400281bd025120d400e30a9002a06b23c447d85490dae3adc7e850338cd6227c3fc503191f214c4304502f838e23e27d7cfaf11fd40b647d84e51dea1a7433086d4a05724147ea8f62a053070c47c50278e6216e42308414a04b240439287a50f11408e43986a1108940867b580750732021a80fc8590a5221cc3508844a03b23f480b896704a9406e3538844a0331f4c424501784b223f280ac07f087a23da809c8f903da0732808c5b31ff1403e0e688f8a01b23c430a85311ffd402e1b38906a013400c48050078d3a401632f86d4a0071e54232848ea00323dc21e8f6a9fff23c41eb88590a95386648182b3057638641758ef69ffb23cc08a832b1e953fee3ad8ed10ec13fe647b88cb0ba53fde77f85a909c613727fac11505b53fce48385a91fe3228c4484fef91e614042b54fed9dfe138c29784dc9fd73bfc0ca819f11ee140c26e4fe98cfe1d6a7f3c1cd12be071a7f2c763137e1d827f1c8c70e221d6a7f0c87910f63f7e0b588f29fbb227443088e09fb717b47e84fd98c3218844894fd78dd626f43774fd58fb61f7477a4fd3920e16a44d88ef50fb6225a7e8c6f90de63be27e7c8f9072e066c0a481c29f9b23f435b88690dcd3f2e7658ef50fbe1f743e2890712060dd41b24fc991f60f5437c86d89f8f23d447c84eb0b96178c75b88f70aa606540f48f1f03853f161c183629f871e8c3d389129f830e1c46b88f69f7f1da47df4faf9f5e1cfc7dfc76d1df13ef647b838300fa06ba7ddc5010fba13727dcc8f30ae6268c2b64fb781c2038c77b4fb59166228c1b54fb38e1e1c4c77a4fb18dda23f27d7c8ff0e763b5c39f4fad84d609a47794fab9b8a37527a8cf5118013ea67a88bfe9f4f3d445fe4fa59ea22fea7d1cf5117f13c6e78d8b109f433c6c5874f9f9e362c327cecf1b16153e6e78d8b089e2f3c5c5814f999e2e2c027cbcf1715fd3e5678b8afc9f273c5c57d4f1d9e3a2b927c8cf1d15c5)) (q (ReplayFast.packedGroup 6 0x1a7c7b78491206a12742ee510992d60daa883c5dd11ed441614b8364a06b23ec36b86f320be40d2881c9050cfa3b0c8225101870a0daa87fc90511a61a04406875d1f9640ea87ec8fb11e242dc80488ef03da23e48018900a1f323cc834803311e223ec6fe8df11bd643e447e901d21ea09541a089050fa6216442586a7120143e60198df91bda37ac83490f9212623ea87dcfcb1d5241127fcc8590fa63fe2864c8f911e6079c83381a320513db68348dfd1be237ac6f18ddf1bb6375c7b68f759eea022c1a18226a13b426c84e90c9218e3f2c77c50f991e623c447780d9126207b40fe88f711f216cc30a9030a1ef23e42328606a1eb23f41988254a1e7106c47f5051a0a243c63928900a1df3b3420b8ef8a1db3b3484890449e233c446d450eb9e22369a857d0af11fd43a640d88191225439e31b81ef11f1439629185011fed438e46088b9122543863528846a1bf1a9c36a50dd86ea0db2822c81112093b2e7659044a1b34364257509191f63b6476e86d2a09b10648264f5b92021854292863321663d6c3979090a1b7185422c84909d9b23ec7668ecf0da543664c084b0a1ab23dc0cf90d511e9433647886152199432e10b90caa1af24143e988c909fa202a86ac5e30bb9434e20c88f4a1a311fc24384aea19f23ec7e886a10dad43362988eb0a19719bc4814eb191e21534758854aa13b427447d4fcb9f9623c2863d0c71209432648286771db2431e40689d710214316478852f09be152a81dce912075430e75b8eb30a913fe62988848a07740ec77c4ea99d5223c283dc8f720f616dc7fc509f918e427a860c8fd0652095a846d08d11ed3de622a8414a0d323ec84490689f973ae475a8548a17f23f41988256a08f1e5448050b7a0e6418482a4fc7a0d61d6a834c033006a3c0c77d90691f8e41a485b88ef019e4054823803311e223ec0188dfb006a37bc6f58ded1e063bec47990671fbe252448290a9034642fc47990671fbe25244828f19120e23ec77d90a7066a23f43db8681206e3ddc1fa83af08563f2c1cb88f912021e5434f84650f053f2e482890711e223ec77d8dd910b241cc83a909b0c2a240434f84650dae1e1c24886f31cfa3b0439987291d1a3be477a88ff1f963de429684df1ffd42fe42c886d12021e543d5901b0d4e1e0c29786d50f1239e47608ef4a17b23c447d885920e6418447a8419083e41344804fc791e223ec42c907320c223d420c841f209a240285dc8fb11e2216430a85252096153475890bb0c2a23ec7e38900a17723f4145890108ca1a9c3c1503b91f640ec85ccedb0da53f1e232869f09221b5c7468fd09f77105c73e8ef90cea1d8a7b4c8fb0d42426c36b88471fa23a7c76184171de93ffe2d084dca0d342dc48388ef019e40540198031006a37bc6f68f031df641a447e828b12023ffc47d879511e2400c47c8fe70c52123c230848d10b2412c47a84e3209a3bd474a86a30e463da436a4fff806200d447d803311de41a447e80cf1bf637bc6f58ded1df6429c7ff4f699d7e1d8a834d0b711de033c80a803311e223ec8348f690f6e241c01988f111f600c401a8def1bda3c0c77d8fbb10b241cc480900311f240a4830819f091e123482588f51f8e118427190431dea1c8c85c4f6990b21a842948873108941a647787b7216e241c0679015006623c46fd80351bde37ac77d88f320ce3f7c4a490a920d200cc47888fb006a00c46f78ded1f763da483a50b98cf61d8a845c8d3211542a66f08ddf1bb2375c7b58f4901160d0c09050b791de23ec85b88fb2152416285bc8fd051624043ca87250d4e1e2285ac8c71fca3fec7488ef8a16724042328784a16323cc8338fdf214e0d044a4890510b21a9c83e50af84ee259413c503b9d2240ea856cef91fa21a7432c86d8a15723c42ba84df0aa542a647d87951201429e47983311fbd3d8e47990671fbe3c644a488751ec542966a482ef1a95428e6c9837b1b29428637889850ddd427e340875aa13b1b7c37186d6a13723ec36a89c10da53ab63bb89129e23368c7888da4a0a323dc46590510ec23fec756507f806200d447d803311e241fc8279054a08f411c477908911f5421684288eea0f723dc83588cb20f53aa67548eab0a914226480879508b61ecc844509989fe41aa84bc6a1212b24043ca9062a04721642949022a12724043ca869f20c542462df85bd1de9423e7ea888ea11b2324845c5050ba542263538782a0d71cb4835508791f61bdc42e86d6a10b12ac4ca84ac9dd723dc83285d31dd6420e46289129d5b42047fc85d91d5a3b2674b8ef8a10316e42db8ef4a0f7174c3ad85b90b6e19ec77a504780623cfc01988f111f637e46fe8dfb006a37bc6f88deb1bda3bec823885920f623f47ff9017203a0954482868510da4204294901b12014206478885911e6420449881ed03fa23dc47c86150a6218143048849108a117c2d78ec91de942064788f5520ce3c6483f9081120e2404801845b11f2123c3148fe6a10324143e988c7101541fe3ca89009fff23c442c80cf051624043ca90030d4e23e43c487831d061c943918ef5120e14bc7f388430c523a7c7ff503988c2123a83dc03311e223ec823885900623cfc6fc8dfb006a37bc6f58ded1df61a8483d903911f623c4479902103da23e48018900a04340847aa507d8fa6212a810c7b520d1) (ReplayFast.packedGroup 6 0x417c83c8905205623c4479905f209e41e448287bb11f63c0c22c8e9f128e079c0fb816d0c0a21ec127852d1f8e3a1473b8fd51dea1a7433e86e70de2126c7e890db0d9643ea7e3c8f108b218143dd89050a5a3f1a74fc8f111e6417c8279079120a1eec47d90671fbe3f8478c824f1d3e436c7468859213a1a0481b502b91f2079c8338fe11e3223d420c902aa1e7216483990f3022a419c0b681e706560cf447c900d219a14c47b450f391e223cc82787bb11f62414879894703ce05b447c887b049e436c746902d1f7543ce482890711e2413c3dd88fb20ce3f7c83a8fe11e32093c86d8e8d205a43ca870c8fd21c223cc8279079120a3fe447c81e720ce3f7c8148f19068223d40cb84190fa63fb477a88c71edd4386483885920e6434a823cded006200cc47888f3209e37ac6fc8f6b20be23ec01a904720a9434e81a88f311e223ec22c90db1d1a434c4a381e703ee05b419c83310682241480685310c1639ec74e8ef50faa4382869c8f320ce3f7c78c8115068224148668ef921da1f543eb90d31de940d647c81e720e93dbe33f880a9ff341e448288f308b23fe40f381f70a6218127fcc8f31fbe429c1a08ff8a0df0a5c1b64fbba13623c447d90f31d5240ec77c8fbb0cb241ba816c681205943ce8668905213623c447d903b1df23f947dd90ed0cb23b2c77a852d0a9542a634f8786a0b735246a5882b105a3be27e3c681118e3f1a74fc795120141e6479811520ce079c0fb88f908b214c4302505f91de07d406f502d893640da87ec0df11dd405677c86650e853dae7b58033006a442c47888fb1e063bec42c88f120c2413447a4f6d8c7218f47aa505791de24c406c504d91f63dcc20f904d12013dae6f6803111f641a47b9803311e237e401a8def1bd640247b590571eea23ec01988f110b2442c6f68deb1bde00c401a8df911f600cc478906920123dcc7b5905711ee18f47b6803311e241846f68deb1bde00c401a8df911f600cc47890692012034480a8f732136442c7b5905711f23c0c77d848f209643f48168ded1bd637bc01880351bf223ec01988f120d24024885904b1ee6123480a909b1ed6415c47b863d1e063bec6eb89010d3e409c36b86f320be419427f84f91dea410c7608ebf20f140b6480869f08c240b42948873108e3a7c82d4f6d91de10ec1f587b52109408629488469eeb43248348dfd1bc6377c6f88deb1bb6375c7ba50c9a02a10ec477507f991a328287cc52910e61a84422505b9d863bd2816c48f08c223dc31e848d213640b427f84f91dea410c7608ebf20f140b6478904b091e11848168903052e416c47f8375091a23ec34f86d70de6417c47b85dd0baa067c46b836aa0af23e449881a111de415c0e24f0d9a023c3468150fd920e3dac6f68deb1bde00c401a8df911f600cc4789069201223bc4988efb1e06442c80a88f911ee07cc7b9909b1bae123482589010d3e409c36b86f320be419427f8ef51d8614a4439884ca1d7367c8754f6b806200d401988fb11e2400c4804f759eea3daa82dc8f72096416c8038ef509fe3a742ee510ba0d200cc47888fb1bf237f46fd80351bde37c46f58ded1df623cc885885921fa43e483f88f111f621644798531201a4324298861511f6216447990210d4206ec422884310ea3a7c0b681a511ee18c430486051cf6120477a8ec32135432647e82550682406c480507f91f2376448087950d4e116c83186d50f0223f473e8ec104aa0d0477a852f108943e601988f320d200c46fc80351bd637b487c88f920fe376287cc8f111f6400c48050fd91e641a46fc8deb1bda43f487c88f91bb210ec86481ed1ed943266f68deb1bf241a447990f911f2376421d8def1bf643246f88dfd21fa407485490669bb323bc0f680d8a1f300cc47990fd11e2185429890f911ee3764879863103da24042328604a1e723bc21d8f6c9bb343e46f68deb1be237bc6fc90691bfa43f480e8dfb1eaa419c21d90a8a1f300d4019803111e223ec42c90cd201a3c0c6f68deb1be237bc6fc906911e643e46fe90fd203a376447e825506823dcc6fd8efb21e624c4477843b1ed943ce48288fb10b2241c7aa906721b63c640d481a31d1a3be487687d91d3e1f541b1836b1dea25ac8794dd991e242dc80488ef03da23e48018900a1fb37b401888fb20d23dcc01988f111e637e46fd80351bde37ac7818efb21fa443447c90c920c237640f681ef11de10ec3da890108b6124474688f711e223ec42c909b0d423dbc75490c5206a177473d8ef51d821e1a6eccf031bda00c401a803320d237ac6f78df911e623c447d885921fa44346ec8f54a21b23ec47888591ee61a8436b86f30c2a433477c8e8d12021194248510ba1f2241c479906911f637f46f88deb21ea442c1cb890111f21e54232869f0f4a1e0a885cdeb1be237f483488f321ea00cc47888fb006237e401a8def1bda3c0c77d885921fa442c47d8f7312021a7c831510b91f63dcc84d88f111de036480a81ed03fa24c447c88f70c2a2404232869f09221b5c74686f31df23ac4754852d206a177473d8ef51d823d927b7c8fb1fa21b5c34f89009bb337b46f58def1bf6432447b8031006623c487c890720c223e421d8f03006a37e483488f321fa23ec7b98de11bbe37646eb90671fbe40a478c8949033e23d47a4841f02420064480808b08b6))) (q (q (ReplayFast.packedGroup 6 0x123c24690431202118477a84e311e942ce6f68def006200cc8598df11ed637f46fc8dfb006a3c0c6f58efb208e3fec47d88f1120e216483090c31d5223dc4799073202223ec478890710b2418475890c31d5223dc47990730f6e426c86690b7087243fc7b786410bba17547518e7b070a3bd4803866111fe240c148837506d616d40cf88f8a19b3da486688f8a02323f486690c511f23da485b84392022234c46b89051ede0ce4320816d04ae43542ee82cf06c639ec1b58ef512d61a9480288fea0ef41dc77a50cfa07623ec84d87b70cb2433c7428ef8a0ef41dc47b504391f63b0482188fd0516240435186d50cb23afc8188ef9132640f2821c8fb2136410c3db90e09d3b23ec478885920c2412c8398e9d11f623c442c906120e642ec7638900a17723ec83990f311f223bc85d88f111f6400c4804e9d91fa3a743dd88fb11e2216483990b7207641848258ec51dae3bd421a8e7d21de1d8a74ec8fb11de43cc06f81f9051623e4480852508ca400c3058e7b1d3a40b477a4ecd9d9a3be276bc4e311e93b1681d88fb1d821a9436a86591d7e3be47428762a13b1d0c47f502d9d821a8c3c350378d0221e481b50e18cb2438486750dd85224372881c90510d2440a86dcec11de9404647c88f70baa175c873819f205143fe47b8439120a43fc4698fe10c8217527fdc8f120c223ec8398ffb216e23ec478885920761eec47b88f30872404447b88fb11e221643dd90db1ede40b432080d3213a116c480501191fa404481d88f711e2234c7f2875d1cfa3b347628ef51df2140c860852f0bae3a742a55011920a0ce412b82230ec639f47608ef50a5e152c27188f49ff723cc47d907311de3da406f81fd11e223e430a88f711e623ec42c8ffb202223f41458339120205b412b900308ca088c16782d520763a6447c89070e461ca439383631dea16d4296860a9ff723e430a88fb120a234c86d88fd051624048018465207612444c38ef90cf21d743b284370e463bd429685af0c153b1e47d869f08b61b5c24884b71fa13b0647d8ec11d8e1b5274cc76513261d8a808c8f10c2a23dc3db909b205a410c8608433219e404447b88f10a5a16bc74c854aa0233bd422f8417091d433e33d8ec10ec5436e48288d311f61edc34090430eba10cc7e886a10dad410e81d9043091940c632c8ec11df210cc3ad50b3a16640c486d88f711f600cc01a8def1bda433c31c84392021433e859903121b623dc7b5803311e223ec6fc80351bde37ac6f68efb11de037c31e9011086e21648368ef520d6433c81890db11ee42cc27c8ded006637e46f58f6b11de037c31e88f10aea3fec2d988f91ed214a47ae4ffba062436c47b90b309f2232c6f68035006623ec6fc8deb1ed623bc06f863d11e221642ba85db1d6614a42a750cf91fa0a2c48087950d461e226ebc90108c21cc43c3506d91e215d429184df0a9d404647b88cb09f223c42e985d5202216ec75988f9038a18a442c904a9fd319fc80650b3806623c447d885921b623dc8598439206218e43dd8efb1e063fa4482906d1bae24027f4c8f7119642342db908120d63fa2836c7bb11ee18e421c906ca16700cc47888fb10b237e46f58f6b1bda23bc06f903121b623dc47d80351e063bec46590b321b623dc6fc8ded1bd600d47b58efb1e0640c447780df0c7a1edc8368433219d42ce47e828b12021e5439290b311f23fec6eb84331df23b3476b8764a10722f484150c19d263a3c24650b9838a23e276bced72171375e39288fb0f2a23f4465803311e237f401a8f031be237ac77d8dd70ec21d6c81d8223204e095c860833b0a523d0c35388469ff723dc46589050a0a3fec48288cb086610dc77c8fd50cf242444074ffb9ff61d847648f46a19f23ec8678795120141b647b906d213241ea818c03311e223ec42c90309ec70bfc4885031a1b637ec0198def1bf237b46f58031006a3dac4798f031df640c447c8f631ed13dbe479906712923f7a7fcc90511923f5440789bd102540b647d8fd10d421b5a7b1c8f111f63d8c30f88f49ec723dc21c88cb11e63d8c75490c320ca175c87385bb20513d8e47b843911961eec4798f6311fa40b487390671fbe40a478c8949068223d42dd85d7120a1f4c2f29048a187430c47850499026202c7698ef8a05b23dc21c88cb0f7640b447b88cb11e21cac83590812092174a816cffb0ec23be474890550f2a24027b1c8f7087223c47b1864120f641b483590499d424122836c8f711963fec3b0875b1df219ec74b90810bb13da647781ed01bd40c686d88f70b6600cc47886151bf600d47818def1bd63bec46590310f76116431784391ed2174c78c906701a612bc25b8ef91ff641b48355031a1b623dc2d9803311e218544798f6b1bf237ac6f688ef01be07f40f690309ed323dc4788ea92186176a7adc64311c9436e6f68deb1bf23dac86d88f921e61eec47d89010f2a116c3928784a1b737b401988f1209e411c6fc8deb1ed623ec77d852521b61eec7ad500d920a231c7ea880ea13b3a1474684aea1b723bc87980df03f2181423289009f8f35f47878d7e9d3f13ec77c4f5b92021e547ad502b92b60712879c8ef03d2037a870ce871df1411e7b5803311e223ec0188df91bf600d47818def1bd637b477d88f320be413c82390e111e6417c47888fb1e0643cc47888f3209e) (ReplayFast.packedGroup 6 0x23ec42c902311fa24043ca901b0d4e21dc42182550f561e243c18e831d96412c30f88f49bf323bc6fc8deb1bda3d5483480dea21723bc01988f11bf237ac6f688f32216417c7b480df11ee23e431886150a6218142328900a0330e5c48088f908ca185429286350c09425e3518ef4a1ef00cc47888fb1bfa37c46f590f7212e40640198deb006200d47ba8df11bfa43dc47d8f6b11e2425c84490931df6378c7818395072e407447e82550666405c4828685209e3b0280cd02311fa407412a88590a52241443b90189d8323ec480879508b641f448288f120aa124425d84b7097a3b0442e886121c63d6c48990ab20f21cc473d86bf0d8a224c7768eef218e1a6c74f50ab920a3f548554ec192021ea476050aba1563bd283ec9010e5e41f2760c8fb12021e5422d8ec12096124425b890520da1e1477c87311d9643b42808ef49d83240447d8ec120fb1a8c3c0508991f218548445097a1ee00cc47888fb1bfa37c46f588f3212e216483e8f7511f61a848249062a0fb23f480e8255120a0d0483e86a71201436e22d878aa0931e5448050979eea43dc6fe8df11bd623ec479909721e941e648084610e621e02851cd931b2a428c45288fe9eeb37b46f58df921ee3a7447780d9126223ec480879520b23dd287bc03311e223ec42c90f6a15723c429189050a02124485584b720f241226ebc77b0eea3be2836c8f10a523ac2844c8f90a4a11643198604a1ef43dc84488faa10f208c4128912a15b42b447d50f791f623bc87b88fd0516240439287950d4e1e2287bcefb1bda37ac01a8df9006641a487b88f3210e41b447d89010f2a1ebc34f87891bae436a843c8fb006623c477d8ded1bd600d46fc803120d243dc47988ef01be421c01988f11bda37ac6fc906921ee23cc47780df21e607e447c86150a4a18142328900a10f23dc31e89010f2a1ebc34f90870dae1e246eb86f51fa23b0477a90810a4613fc7ae85772182189c7759083131a176a860d0c120ca3a14743848ca1ef23bc06f88f120be3da40fe88f711f218542d990f712013dae01988f111f600c46fc80351e0637ac6f68efb1ed642cc74e885920c242dc6f7904d11e937be6f68df11bde00c401a88fb006623c46f58df91ed642cc74e8ecd120e42dc83088591ee637f46fd8f031df623cc828901d1ede3b1c873910d1d52430c86288f9206a23dc85a88f72136241c47d90070cc223fc481843905220dd42ea90d5220141464798ded1be237bc018803511f600cc4788deb1bf23dac8598e9d1d9a42dc83088591ee637f46fd8f031df62414828890511e637b46f78031006a23ec01988f11bd637e47b590b31d3a3b3485b906110b23dcc6fd8f031df61ed47638ea92186440c43d8fe102da251c87f510391f623c442c9061216e3b1c7548f7321861ed447990ff11f623c4483885920c242dc7638ea91ee6426c7e591031d62395c3da90350a5a3bd473b8fbaa0a323f480b825506821a1482888f311e2241c83090d2a0a3414487d90c50faa3bd420c88f4a0a323dc48288fb1ee641444d285031ff223ec7b9903b120a3b043ea881521223be4742875e9ff33bd420b8ef912021a9c36b8ed50da9414648288fb1ee623d420f84191df243b4868c7d70faa3bd285acef51cf639dc2ee4ec791f63dcc7638900a1af1a9436a4ecd9d9a37ac8598df111f600cc01a88f11bfa413c86b88fd202e407412a890510fa1a1485a84fb218e21647e550b591f600cc47888591be242cc6fe8deb1d9a435c80e8905006200d46f68df91ed63a7447d8f73006623c482790551e0642d27adc7b11eb540265a78b64a1af00c401a8ded1bd637e47b590b31d3a23ec7b9803311e2413c42c89011d8e14a47584fef8a463fba766c03311e223ec42c8ecca0f312ec25e90e29d9b23cc8598f6b006637e46fe8dfb006a00c46f78df11bd637b477d8ecd20f223dc86b8dfb006637bc6fc8ded1bd600c401a8f6b1df637c46fe90b31d9a41e447b8e9d201210e48685009806a37b46f8803111f642cc6fd80331bde37e46f58f6b1df637f4766907911ee3a7447890090c82414286bc8fd202e407412a8341120a1a1486b50d191ee23cc47890d11d52430c7fc906521ce3dba868c6150c5223e40e381ed0c8243427fcc8f7120a232427e90c31f96175c2dc8ff8a0f323cc74e88f1209e41e47548fcb120a427c478904f20f23f2c75488fb1ee6415484d910321e239dc8628ef4a1e323c4827907921e2241284fc8fd202e09541a08685218d43c687887b5213d3b366f68deb1bf23dac8598e9d1be200c401988f11bfa37ec01a8f031bde3b3447b90770c2a18a447c81c70c824142867c42f0bb14346243847f21a2260c259505191ee37b46f58df91ed642cc74e8dfd1e0637c477d843920a21ea4480507791f63dcc82a903b216a43c421c88cb120a1d843da901c9d9b23ec7b9904f20f2415448290b5a076231c87890b513223a147668764a16b231c85a875f0f6a1a1480b5043918e1cac33f90bd8eca26443af4e9d81ba23ba859cf6b006623c447d80311bf200d47818deb1bda3bec42c906121663a742948eb09d3b3a7447d88f1217a42da74ece9d11f623c4830907311de037c47b863d11f623c442c904b208641dc86788fd05163b1283bc9010d4e1b5c36a89b51df24304742841720ed410e47b88fb10b2)) (q (ReplayFast.packedGroup 6 0xacc48151b19dfe03fa8d7c27111fd46b613a88fea35709ec47f51a99e0e14828d3cefd00d5469677d802ea34705b447951a18f0e24028cfc2bb120546761588902a3370adc4815199856a240a8cbc2b91205465616e8904a3270b94482519185c624128c7c2e1120946367878348a31705a4479518982be23c28c3ceff09b946160d888f6a30706cc47b51818efe24028bfc25311f945f63fe8902a2f71ffc48151798a9e23c28bbc54911e145d62a888f0a2e7152c47851719002240a8b7c6d511f545b678988e0a2d71b6447d516984b623f28b3c25111f9459644a89069e2b3c544725163911e241a8b0c60911f1457e2e188f4a2bb1fdc481515b912e241a8acc893120d455e4488906a2ab035c477515381aa23ba8a8c365120d453e0e488f8a29b072c47c4fe79fce23e28a5c4af11dd452677e8414a28f12ac4775145896223ba8a1c60111f1450678a83a0a27f0bc417a8910a27b23c429488590a9d44ee77f85ab032a137427f88f69e5f270c36c509f9206217c776905ea24700e447d83db11e13e3e7c79123159a3cec5618ac5159e12fc4778aaf15662a7484f8a831e522a12795ca83150a11c44805123a2463cac5578aad1e5e3cac55691232276427c54f8a871f02401c7a08f7d1e4240ec7bd8a19124a286a797ca99153a3cbc84f513b9506028c54251399972375c65d513791f2180c4d58606a26b24043c884651ec944ce11c823b1de544c6480877f138641a2897c8f3021605d4833512d969215f45a55033a066240a895c29b1de53aae06d88ee9eb323cc2ba8f589f7323cc7dc8eab0af23be2894c86b224f21244e28840a07740ec5164f2b9e562ada851d0a31b3144968518d96a2473cac55c4f419e822962803d00714d1448647a84232239447e36b88faa23b23d42f285c6a23735cc6ba91170676241288cc337064a244288bcd7310da35d288acb9d0bd22e7a889c8f50bc613ac2e5511199721dbc65d510f80fa1ea4477507b92021e5483e87810d523bd284cc58903123be47a3cf091ded3b265ed907717b140b65d58bad173a2e7c5c88961171143be63486fb18d539f62e988f69daf23344638905043e0b92801c33311fa21ec1968904a177045417150e191ee06cc88182e31c123b0281ecdf107de23ba763cfd11d8e3be2818c16f11e5433644e889b122540463b5876712253f1638887151f8a241a7fdc3750565411e198812d062d3b1629785351de941de83b8ec503fa18d44794ec58c6e23ba83bc8f903d607cc47b864111dd43c647c81d521713cde0ce819b1de53e26479850520313cd647d8e6d1ce61b4a79cc2810ede23fa792c25711f93cce2a185451de93cc616f89049e7b3bec1e34f858a7e14e477a4f8791f61a8442986dc9e3b23d42e5899f0b8d3c5e47b84fd0bc6175a78dc71b0e2e3bd2793cc6904c631aa7fccff91e4e3c6c78b8f9115ea3c747c38f851e7a3cc47998f2515aa2b0c56b8a831e723cd45428ac508ee295a79aca5d14e23cd45428a83158a2b0c5328a67017e12644774f3594fe29b453e8a93154a3cd455d4f859f0a2a347c48f3b15413e1e7c48f3b1f0e2a9455e8f3d15ad3c9e7918b1e9ff32ccc5988ff916423c9c5914ff99f222bc47cc8fa11e5b3c8c58e4f919f223cb47958abd1ff23e1c5534f2d95a63cac55b8aad155e2b44562894115853cae7fc8aa315423ce484fcf8315113fe67c18f85151d3e0e7c18ff9213e3cac796903b1e6d427e7a08a5a9ff3401c535503ba0763fe44778a2907de28aa81dc8fd20763fe44778a2b07da28a281dc8f31456015c5144ff9945237c451550d397ce3c2c5f44fbb98423c246114e77920230bc35e8c30a1ff240467a87ab19e541266b48e831ad5428e8518d951dda364a851c903214636548248d92a147428c4834f7f9b6a3c4c6db4f539b7a3c546df4f879f0a2a4c7c390071e6629ba7c2cf851ea63d047bf4f53a00e29b2791cb131e4623e42a38b149fc33f8460a8c131ea6088c4824fe191fa304c3418c14a20706bc47b510191e605dc0228fdea00f29948648a66a16b2b0c56284c7098a3be2862c8fb0d521e541e686d49c2f23cc0b38e1702d5430e47d83d70f2a426a886cf051ded439e47d879511f60f5c35186d49d8f199436e50518bca178c7e84dfb909227244214f738b9223d2766cd4905fa352a826c45508ae3bd26f7c6a110a6211a85bc6fb11f542ce479856d1d5639d477c4e859dd617bc82e50658e7223fa841c5c111e93aae47990191d5615b2775c5f30bee3f42860cb9d173e17ec47a4f5d908626b4425504986ee3bb448150ed86d2241a80ec047203941b648388c70fa6223a74fc7cb0f9a3bd2863c54d11e13c7e78f853311f13bbe38e89009ddb22c447a4e7b89723be2855c6810ec93d6e35786b51de937c66f8805311e5438e481831d05320aca760c2eb05da3bda827c0a5014e3bca80bc2af055a3bca849c7010e163be2844c73b11fd3dd61ba829706dd417e3fc8902a0d31e144804ded9a9220846a54ecb90a61a944214e8390b623ea811c103207d40662b588f29bf3240c17681030571442e47c81ed02563f9a6f5c2e512920b7a6f8c05507e223f26fec4c90996244a7b5ce171ded43de87b88fb12021e5422d86a70f521e0a87bd0f71ed600cc6fe80351be237ac77d910b1bf223c448390190a52) (ReplayFast.packedGroup 6 0x3be276cd17b1db2417a94ec4ef23e54a6e33091e09d8f3b1c47d5299885e179488389a523dd4a5e40e881f1df1485e90b828f0546240c94ac8a122ad44ae14c912aa1bb4374483529384264712948c2a9054e3bca947c17502ee3bda6f5cdeb12093bb6776837b12054a36483889f0f92455a945c7cf0fa23bd2944c67b23c14a1e35d9180a50b1e5c47d52838cda23ea940c8ff0f1e42227eec70111f53c4e3c98f130c423f727bdcd4d1ef549fe6928d3ea4fb349469c4f419a2a33a47a0527b997e334a93cd227195d49de64a8caea43b3254654522598de32127d1cc4318b13eee6218c5e9f4b3e947dd50d3a1a63eea7cfcba317713f865d18bbea437486c5c6522996ee2e32918cb7717253e2e7c58b649e473c8c5a05233964e2d02917cf23167548d65938b3aa1ff43fc91a8d3aa1ff43fc91792331a2d43fe87f8d26a45f48bc7a0923119d548be916922f19a948b6915922d198148ae913922b1955489e9139229192d489e7649227190d3b2673b8ec918e139de73b8fe118b539de73b8fa51f3e3e8c6054e779cee31127d2d2231f4a48945e85223a442488c5dd5221a43e48845d2521fa436487c5c7521ba43648745bc521b9f16486c5b34f799e0223f433e86f10d92195a7c5cf931f162d427c9cf231f262cf2791cf9b1e462ca284cc583030e42627ffc5370f8a3bfc28084e71ffd3bf639684191dfa16b421a8f78a4eb1884789879b10c222b4470527391be22da851c28d04cd3dfe146803ca0930d0c0844f838716047a7c8cf911f05401e7c88ab3200e41245654f9b9f223e6c7bf8ab49f8f3f1c851523f9f8e48fa91dd23b247d49c66a38d58a4df35146ac526d9a8e355a935cd451aad49a668e8d32a4cf3474698526599be3c82931ccb71999498665a8ccca4bf32dc665525d996a332a92dcc8d194549666328c7aa4af319c63d525598ce31f2929cf8d189d3d465e28f50a4a32f1c7a8524f97362eba926cb99175d492e5cd8bb0a4932db45c1524796de2e127fccff916b949167fc8b5a9f072acc7cd4f919f223e0c5454f91950e2a7a7d5cdad1f553e3e6d58faa9f3336b46d84fa19b5636c2921d24316893cb69218b429ff3490c7fc8b469f3b3e745955243a4863cb47d08f991f1e3e4457952439f3a2cba920cf9d16593eae6d78faa9e23368478850a39b22428a91fcd8f214544966c69124a47b362c8924fc79ace3f1a91dcd651f8d40ee6b1903aa473358481d4f7b9abe3dea91bcd5d1ef548d669190ffa466344a790ccf11e413df66778f7c9e1b33b478690ff19f53c367868d08a46748c49198ce721fe33da919cf0d1a0948c6668922f997a48b6653922b992648a6641922798da3b2662b8fe19cee31027c6cc111f193e566078f949f2f30347cb4fbb98123e7a73bcfa31cee3eec6038fe1182d3eee7dd8c249cef39dc6194f5197ae3d427d4cbd51f513e9e5e98fa6a1a72f3c7d24fa3a44a3e8c8698bcd1d922f72869d0d317d548965db9223974248865c5921f96ea48765b1921b969a3e2e59c8f939e462c927cdcac9200d3c8e8248f231f363e4c5758ac71f153c8e7918b16a0932ac47bfca8715353e0650d8f809ea728647c04fab9f563d4c7bf8dba9ea73d4c6e14fab9f5641247bf8db8a0933d4c6e04fc79f8e35ec8248d709f8f3f1c6c2503ba07635e48248d6ea0773f1c6c14f7b9ef635dc8248d6c9ef73f1c6c04f219e4243fc67f4f219e1a34327becf7d21fe33f27becf0d1a153d067a090ff19f13d067868d069f1b3e347a08fe1183d3d067dd8c2c9f1b39dc61d4f959f2a3e347f08c1c9f1b3eec6154f959cee30e27cbcf971f2a3f8460d4f959f7630a27cbce77186d3e7e7cf8f971fc230627cbcfbb184d3e7e73b8c349ea33d447cf8ec917c93e7e8698bf29f533ea47cf8ec917c53e7e8698bf09f4f3e9c7cf8ec917c13e7e8698bee9f4b3e947cf8ec917bd3e7e8698bec9f3b3e747cf8f8f15de3e5a7cecf231635401e8038f9d1f2a3e3457650079e462c627c0cf81200e3d047be8f211ef640ea90cc4f511e9485e1528905053a1f1c48152158f7623bc14587b711f9388e71289031dfe24147118e2905660b6c2748f1909b9484e47c813721e1484677f8295020203fa907cefd013a01f4035506f920e0dd4837502392060bb48115037a06e23f27f7cfef11e542464638905119623347fa88f6a04f3bf481350d5832a43527abcf5711e13cbe76c88fb1dba3cbc848520d958a12fc561520b91de37fc6fa80dea41324043c0899b0f11481e47c90b912a20722902c8f50b96262c2e44e37920638cc71b82b6a407241c1b6895f06cd415e82b8e9ca07f40fc48150e58fba4392850d0a111f948061b58906a3ff0d8c48351fd86da241a8fdc2db120947e62ed88f6a3ef175c47b51f58b8e23d28f9c5c511e947c62e588f4a3df176447b51ed8baa23da8f5cf0b0c8d47a62b788f2a3cf15c447951e58aa623c28f1c27311fd478678086569e1f3c3c44451df8ff6240a8eec80d1209476e40a8904a3b3203c48251d79e121a6a8eac80b1209474e4098904a3a31b9c47e51cf9e260e728e6c60311f1472e7828452a3931d0447f51c78e7a23fa8e2cf010419470e39f88fea3831b7447d51bf8db623ea7ebcfd711f946f637888fca3771bac47e51b98f1224028dbc781120146d63c18900a367)))) (q (q (q (ReplayFast.packedGroup 6 0x4a8c688511795ce445c5738ae9260a3d3c47a5305820a23c288bc90324322ba288dd11b11fa445c4828d75260a4eba7c0c8fb1f020f647a95341a68223fc9a288faa7d733949c88ce2a7d336cc7d553e79f3a490a965d2cb11fd4d3647c80a103da4d32987c1d5261e14a447853e5826e4f8e1948316a54b11b41f292a4a7c344b459153df808643dc8d253dd98aa31729edc831105e3be29ecc1410286210a97fc8f901424bfa9ebc8c90fa622629eacef51f0a11b41f28f3ca7a70cf4195884aa7a3196433991e09da73b4c8e953cf8096013c47787ad11f94f36330905ea79739e472f8ef4a79302a48db53c788d611b477a533991fe4ce447d53c59db63b3c3ae531391ee23cc99d850526263e1289ec8f10af214a489e4fed9dea43442818feca78702d405891e2a5c34b8447b4edd809a3b729e0c7c911314efe43991d09dbb00dc8d251479cbe39748a3514ba296399c8a3529f920623ec77c929f0cce3b748e053bd920e232c8ac53bb89720f4c96693b9931212429dbc8fb0dfe213c8e053b591fe4a0c9d9c42521114eb69d6898925394ec630f83d720a94ebe43988f2a53b23d42f1929ca75b23d42f184ef1ee54eae42c9070a7531a0440b53a791e2217c278904aa74b23ec42d911ea74723c41eb88591d8a3ac29d0c21327293b5688f8ed522dd4e7e1ec83d7234a4e7609a88f0a73723cc02788f30672045409f8f4aa73323c42949382a6673bd47c284f726654e5e47c86250c3e40bc09588f09d67457c75991f4a72b087c8e2539390a6240a9c8c7a111f538e671c82851ded39be7398e6f09194216477843921093b4e76991d4a71f3dfc091538d91f2075409b902ea7170f8c1f088f303da23ba98bc8fb1fa24c5c77c538991f63f4477c866723814e1e12e8ef6a70b0e0c1b7538391e215d42758f5712fe4792992c8f903ce4c929c0c5751df14c863ad93210eca3a2c77c537f9aa635548528d351a794df632d91e0a6f734f46a753799692060c5a551cf86f2473a803d3011bd53cee47a91f3133a47d2867c8f71fa241448674f919f223cec803533783aa4cdc47a5377988e31729bacb490b222d2a9b9cd491062352a9b8cb4902f62d2a984d30911f94bae47e86f925d54cce7a193329d7323cc27d91d31d72479a9b7c9051e62259c8c8536d91e213ac2c89174a6d71db42188760a6d33d0c8ab53679116210a99dd33b11e54d969889178a61f076c0ea930e9cd33e847c74f8991e63e242828e68a6c72d242c48b4aa6c32dcc5bd4eb791e623dc27c91e71d6e441a9afc8f311ee13e48fc8eb723cd4ba637c92e8a6bb07b4817535b8fc24d62748d09d1d2242229acc65f23c14d5e19e88f2a6ab076c0ea88f110b23d5a9a9c19103263bca9a8c1e3205d4d3e47e91bb13763ec29a6c8f903aa04ac817533591ea178c99a50f990b243e29a5cc9119314d265a4858316954d1e4828d37214a49ac6a08d5326054d1660190cb18094d0e463838912094d06601928318094c061749300a67f240c3e4885309de40ca99ec1d903a6244299dc50510d63e24734ce6923cd4cbe2f0932ea67319948e08edb21393b9e47b85e31dcd3e1e47d866b1f0d4cde27888f0a66b23d40ed81d51ee613ac4784eb59d6a3dca998d33111dd4cce77a84e1230d4cc60f69152a65f179c489532d993a4cae6588cc6a653331c66d50b39caa394473590b2a64f23e40f69325828240a2991c22123894bb6478931111e24bb447c532191fa19d43b28edb23794c6698c8fbf0ec14c7e0f49074a63b38ec488531b91fa3f4477c867523794c664c9843325bd4c5e333916aa62b3b1442152eba5d623f2989c4371cf944f689e9311933a431a987c8f107aa21642bc90c6a61b34b4985cd411aa54c26340886923794c1e79c8ef6a60b35cc19e8d74a60748ec91c8f11247a3e848758f8ea5ff4bfc47c530185ce244297fc1d5221543560ca88f725aa264c86a52fd8cf619843e591e0a5f7179477c52f98bca472a97bc1e911dd4bd642c852910d62112979c5230a4e3bd2978cb7b17214bbe2ca9176a5db45dc8bc81db1e3e3f9a975d2e513764baa974c8fb07aa4ba2975c8fd07c621cc7d852e990b24b9e88f89b722d54b9647e83e310e646ea971c8fb1fa23be43338f86a5c3179421991eea5bf3efc77c86750ec94ade47d83d3223e4adc739898909294b7620c9148a5b7417c75a9170a5b323e4814894f229d39d61ea911f1cea431a96bc3c91e794b5647b84f90bc647e2969cebb1d5e47e2968c8fb10a619ac967d16f1cde470280ac8ff1f5e3efc2119014a59b0f4c25c8494a5973efc77c866523914ad648188530f7e4ad2964c8ef096e10c48a550d5832a435447b52c7863a411a962c8ff0cd622bc84452c391f60f5c42f916ea5830c8c18b52bf8f3a0f5c212861f091d4af6294854121e223c295dc8f903a607847f3509f920619ac278909ea1ab13e486a52b991ee141421c88d31cf93bb64598eed11fd4ade7398e6f09213a3e8af8e8f1ee54ad64819297253d4a6694c88f6a567400c19891d09dcf13f48fc4ee39dc63b9c42252b190ca4abe427884aa55b400c19491d0a55710bc25b84b4a5530f3479e52a782663bca952c3cf1e794a8e3f2890705561f64482528191fe107445788ff0cd64a02950cef91fa219dc8de529f920645c48bd866709de) (ReplayFast.packedGroup 6 0x508aa13c3e5284d53e6482881d0cf24762a60ce490e1e19fca6054f78af247a2a7ac8ad22d953ce33c933b1df1538646994e1120953c67a194e8a9df41dc81754ed89c2178c8f854eba332467c90c8e8322e54e160ca9384a9d3228ca73c59d28cd5396a6f8ef4a9c70a7c1508ef2a10723d4841915ea9c3235c46592030522241aa43c41d290d537e7258e470b323fb2a6ec0ab015a3bcaa6dce9f1eb953669329266a9af1a9c47d50b79bda2412a5fd4bf216e24427c5cf931f1640249b88b34a993532488888fea07b40f41f688f2a9ab23bc755892921f9534e66194d1a866335c78654cf969206145a554cd91de01446ec53818af24e02a65c5b10b5e3bd2a64ccb9050a32eaa63cac5158603b4a0788eea65332c49948f7ca98b1ac4a4954c3a14a416c48250b798d242dc63554c19d3e198c8f054bf98d631a412f94bd91fa43bc47d53e998d225a463550b7a16e098447e527ba4f63d02938cd2b1a864fcc9388d1f247649fc7888d5527d152ee4808729230152e6488832702f23f7a9f4d23927d1425e3549096a96f014447951bb91fa1eb41f591baa8e723cc0a09472a96b11d423990d0a967150c3eb8840a9631e443c554af8d423a0c4254fcd91fa1a047e6514391f2450c4cb9160a95b47bc4d091f69ddb3bb447a54ab920a0bb4087936ea953522477a86b923014b762cd843725b93d864348f60a94f118420c859b290d529609881351de5528e43594a19f0a2102841c9af2105527e98080f701f63b02a4ec8f107ae18a48b9549b91ee2e1c88a949997222e9aa05c8f107ae502a986d23928624c32a4bcd532471524ea498900a92b381c9475455920211a4a2a4f5f92023d7c4cc9024a92746e44cc9180a767228c9d95491a76623faa47cf430d724782a46d1fb1c624642889c8f50c3e444aa45c90309da417a8f3c8f30aea13e48f3508ba11623daa44c7230e4e3bd2a43c727086e452289fc0e501ce44fc7db502d975a40b45c38b90a90b453449b9028a90706540cb9162a9034a5c8e9547f92021c94a3ec7a92261436686c88eea8f702b48d253ff92021c649ff504f9de6413c8d24f3d87d2149c1e58f3ca8f3240438c94778f2246da847c59d211d414e5ce941d173d387670e9052a433486427988f0a8bf0bbc18089051dee20aca2f5475a86234b2a39c3311e9551c617c8821120951be47f821528c951b68a9893522a951ae864875aa8d31e943ad546791962262941d28311f5519647f91ab125a46b287ac05121e9518e48291db13464762a30c04720ad517e7818ef8a8bb19fc8f050378f4a40daa2dc7cf2535516602888eea34723cc8d189272061515e480846528ab1e548db529b8d464a6aa29c86b28a31a9c9d550ab8f4a42aa9e6c9031dea4a2c9e6544fa50a1e3c8f1544d9dea3f5433f944b8d464782a24d07723f1511e0fa8f4aa88b1f044638898a31323c490c91889c0f3d547039152a433041490c8902a88723bc755905700f6011c7604edba3824b3c76d544191f619ac42991c125a23b6e76d8ef8a87f241c9a1872522b14fb69f6819711ed4b0618c92c0a87b2d245a5818703123bda73dc4b71cf550ee480869f28731e548da543781ca039c48850ff91e213c442a9172a20b241c1ba9104a07b015c81e88fca11f241c464908e9c3b1a0c11188fc9c3f387c70e8fdea60b0f4c23e847925f23be29a3c8f908ca44da7ced117166e23cc4788b2326e23e7459f8b52a237446c9a35303a2364c0a9f5d3eb260a3e049a0911721fd49969f592649e834c149f58f409ef7446c7bd5237a23648da786d3eb1e19490688b9240a1a74d048694f97a6823e5a7cad3411f29494e9a092529e5b445c7965435a22e3e72791cf81222e3c8a921d1172485489e7c09341222e489c6544e77a22e4d047c08e769f4b3e049a091171f49486e88b8f812435487e88b8f81243d48ae7c09341222e48aa764cf81222e4d047648c84a45f3e0488b922ea447445c7c09222a4433e0488b922117713e2e88b8f811f153e4e88b8f811f253e6e88b8f811f353e4688b8f811f2149269229248a48f49149235279a22e4d047c09278a477446c91d4fc7a2363f1a91fd11b247d40ee88d903aa473446c91c5269a60a49a2933d30524cd3df69f58f7c9e434fac6708f20a8674c1468c5431a60a346a865c79f22d94a0e94190cb11fd50be4818ef71d8208548cc542d827a04fc779542b920a50a608a9182a84f115c29f8f3ca84b23fc77a94190cbe4222a11c4570a7e4aa2a10c14902963bcaa0fd02d16e22deaa0ec5f90bea3be2a0dc5e51e394d6633e9358a38f471c4db91c2a8331c7c3908ef4a82f462c4a99066a7671e449d9541590d62412a09c5b311ed504647b88c90a0a47e2a07cac5097e2b0aa06c8f10796502e30f9172a81323e40f480a1229d501e7c091171f2640247c5912d166d50163c88463236d500e3d2878aa8031aa49ffc78f236d4ff62ce85a511ee065c0f3900ea7f7315463c93f998ba4fde61e8c46a7eb31d461e8fa2a7e7446c6a1937f24e248fc91c93f19e224fa691e90eb27d14fbe8f689af1cf94fb62cf88f4a68b216498a4ee98bca10bc8fb4ee59dca3ba48e94f5390420bec4824ff986620d0435393e790a6212a9d7c7a51201491688b9245275e2cd47a793e71ff14ebe7968ff89e9f4dc459053059a1e)) (q (ReplayFast.packedGroup 6 0x56a669e8cc32b514c36663930cab9f51d46a055cd8d5a1acc77a502190b24082953c13b254d572e3c88744ab933e7c86955c788c61e5435491b49e7b118c3598f3cab8b3cac89688f1287a531c7c555c3973a06d45cf5499836e2dc45cf8b7b293142f60f4813703aa02841cb81ce9dbf241433c94631dbe42f2ae0c75f139a1d72794cef5291247827cdcf9b1e572a0c5428f2b1e5223baaa7cb7d172256129f6d3ed2a9e23e2adfd43318c1419647f879d084a4192adec375052e44144ae91fca8971c8ca25530daa124c32addc6a50d563bd2adcc5a10b463bd27cdcf9b1f22503c55755b791fe1e3c84e52a58d524a92adad52d0bfa4532ad9c6c30d8e123aad8d045137e474a95cc8f70c724ae2a8dd4052a3556be1f492a89c33240c77b82151c314aa623192a8a26f23e43099136ab5b3e9c5d38bbcab5717ac8d44e1b9c363bdaad4d4d11a515676ace9162ab4f1e44ad351ab8a0a205a9d9d3b311fd551e88e95469c1f478c70791aaab4f10943a25211822648427d3d2431f4d434e92190d29f53490c7d45251a48649427a8d2431ea139de9218e769d93490c76455a592060dd4148919e9fa73f4c47a55a3920a2324aa155a1919616748b1559f91fe228c844559d9362456aacdc8691095566670e91bcaa1b23d4212950cab2f23e40f39028aac324043ca90792ac246daacac8f70c72141421793eea94321cca5054678e4a519aac9c1ab034e3d2a9c5c8fd1fae4e2c95055918f3a0f5c2474ff1920e1c647f8558f91de0144998558d8e4a458aac5c7cd29f54d865d5902d222a4d82a24d02f205651227a9c8fb1fa23b1c1ea92e6a8e351c47a98ef6a9ef23cc1f194f6a6bf3f041c191dca83b507447a4eb791ee3adc4c9935eab132d242ca8b4aab0f19d43b48e98ab0b2ea45b89228ab071acc1f491d0ab0334d41608d36aaff353c6a88ded1a4249f28bad3c728fd4d5e6a48d4b105a4d5a793cc6918d63c9c9c351e5a3ca25fc8ba557da366486690c88f4aaf7395472c92caaaf324043c790a8aaef15dc2bd8fc2aaeb3c2477c5573814223ba8c2d52d22bd43ce47788f700f607a48798e119c224612ab8d32711dd42a648087a5215155be47c8143206955b603d94d4aad7559444c556992021a9c3c79208a2d323f48b489291e49559e4278867109955962d485ad1de9558e634909318d555862318f42a7ff240435393feaabf4bdc96c555d8b3a4f5aaacd5591209556e48086b12049556619c8ff49ffb23cc0f381411ff9490e5e5952d179149a693492432aae2cfa921d24316ad555e5a48b4b166e256459a53579a92517c6a55535aa6a4d5c47e88691209457648184f10cd645744e8905eaaab3a047518ef4a007400c19491d2a29710e48a55553843647127fac90507063fd2aa8c6a70f7e21ac429884c9dbb04ec76e51df9206477c4dc917aaa9f169c47a554d909626a4420554b91ea228c2ce8f3aaa1b23d4451861f0b525432aa4cb23246623c45a98b5526e22cd491a502b91f240ac817547792023c6ca3b531fa63e23e2aa3ceb31df1551632f8f1b23c1423e7808e4d1e6e4d4c483908f11ed3f4e7e991629be323cc7c290189d5b1dc4756503da07a37c44775543920a141443591d4aa8323ec33092c2a9fb3a34a7e508591de1ed4842524b92021c943d49180a1031ae435d9080a29b23e485c893b22994c5642a9314a49f493c9258b9d173e2e545c48961170d54fea718375240554f6a2a9028aa77240c450905e9d1b1244746848ea8130654a045539920e455c4d9915a9f2f23bc5568f2b1f2150c66348c6b0e1223ea870d0e11209499693294309e433c84a1852679e42499a7d3cfa71f2d3cb67968b56a4d3490c5ac5431a86249a27c6d4311a5d3c367868cbf19b13e567ca93411f1a3142a9bcf95189950ce7ca8c4a9e1b3c34a194f7d99ba3df2a9ad357120a21ac1a088f2aa673ca422e88eeaa63235c1c488f6a6af0cec47e887f26ad54be794847111dd54b631288f4a95352a448052a1a54223f2a83ce9f2a0d4e566ee93949d733ae448250d5a7da4352a8ac79d2a29530672694c0a9db53b447a54e98e2253a27b0cf61120950fe1c1943ea857232c47b88c7268650aa952c52725494cde0ea81db266e45d2774cee911ed3b7604f8edca6b31a749ac5401a8022402a02d405120154ae0ea81db266e45ca9d6d3ad11e94e8614993a0a72f184c9cb539d8c2623e4312861f273a40ba9adc6a526b54bf635292fca57b14ec95e50bb920a0e0c85d55299dda22d2a11c6ab2845537e72794dea8b71cbca2d545f8606517aa42d48511f1471e8e388fea82f505c47952e7a5ce23ea919d2412465409e20d8437204d549e480879108b641a2755c8ef00f63aaaa43c59b290d549683b81e927df4fbc47b55238d761ae477a5155918e456a74ec8ef1d3a24ec8aa552190b23b52a8fc66b10a645baa8ec7a51201546e83c8f42aa3306749de88f4aa2f241c1cb9150aa2b1094a87551387a646faa88d0172389543e33588af0e895436271915eaa1719ac47d550999b63df27f9c9070fc63fcaa83cef51f0a13fc2cc94faa72b4a449ca550592060c7c173919ea77b4ef4483550391f621641eb916ea77b1c44451859d277953c638894f0aa0343443f189050706241aa7fc3d711f553f676a8ef8a9f7139c8c3542387ca) (ReplayFast.packedGroup 6 0x4d0e9a1838322b546fe8df88faaad72e745d3527191a63d82af9c30b2be649c4ab595ed12021e4438c8fc124e2240438c8791060a0c24af6956b061a0c3c185953328f23d9441d88fd22b64f8c46389049f833fcc7e0951b22ad3fce480871911f24fb496c88f51fe616b42ce952311ee482497b4ec7a5ce0f4c763536988c24da2777cf051df13f0641d9156abdb228c47a556babe655ac47a927112021e44af6830f06161f4c480952729d223bc98f88f6abdb2414194955b11f955ae187830b06120c3418289010f2249c438c95331eca23f49f1890528f21aec35c883b12021c6446388f5114655aaafdd5fb1df150962d485ad284943de87b95eca04f409c7a19466ac1720eca735271a4e2241448395f311f2582c0ca88f711ea4fb47e08eef120223ec187830b2632234c9a093df2a5a53cc480952711de49c44838fc12c160d3caf988f903363bbc47d86a70f3a0c24182830d061654cc9d894dd11fa3c041349047290e23caa79d117205e23cc83b954321aa4b8433f8f8529e54f7e48288f511ee240498c934111a610943ce8309060a0c2ca9a95f527be17942f1911711e61414aa18ed32bee19fc97d8f85262641dc9c68e67091949c67e08eef24e223ea787c5871e1d582e4838fc11dde240447d879d2be60c3c185960b2be243c496c90b920ee23d4a9684252c1e3ae447d8fc11dde49c275cc90512020c3c18595352a4e4c6446988ef21a24c7c99388f30a0a550c9f7867f08663e1475c94f2a4e30ca447e89010d4e1e94a4955f19f823bbc47d93df92021a9ca2a560b920e2404af9830f061623dcb058fc11dde23ec48086a728a9582e98f952711dd4ec6a99922cab5f1a9c29f95ae9f833f0448395f311f24ec447a842511f6582c47b89010d4e1e741848305061a0c3c18595352a4e1c3498c88ef26a2445c47993df0e1a1a9c1848305061e0c2c19488fd25d61e94af853df920a234c9a0850523aa474c7b08e1d0cfe23f48e28f85065e3cdc77d93df009a3bd4a838feb243249c48d9919b06ea0dcc1818301238e4c7477b9491050e54947034fc19f8223eaafcc9052bf23bd27e0c9010d4e1c34a2a560d9ce224129d8d5f311f6582c47b879d120e23e41848305061e0c2c8a8910523fe3bb447a84252762583447d53b1a1e24b6485c952d210648649d888f3084a2404353879d06120c14a93870d1f82470c47792c523360afc48294910a0a5492b07c463079a123a9c5cfd12715583648086a70e1a5152b05c9010d4e241c187830b2a4e1c344779455263d53be2f285e325954c6623092dc9f6323f47d88983237957c619588f3065223f448388f911ea10940ca88f727da1e74af8906f06ea0afca98919f26323ace45793acabe3241c47c88f527da4b14af88eed1d664054a9694ef21a9524621b890511a61d3c3a5954321a2118c3c55189993632b29d8d0b92a5a4c9c0b088ef276241541ec9188a0073bb47da82bf233d521e0ca88f7120a141446989010f2223d41848305290e4d047c29003292246cc90c913b2a4646dab04c7a30eae4cbc8fb5491915e1fc4a48522d92021c343d291a0a22f2404386833111fa1ac43d29492a6a323e40e893509f03138489d51fd920e0dc41be91fc9cd33c448758e68a68320eca0290d0aaff241469a8d3d2afd48f691e90ea9e831e443868f8aa4870dc41b98910a4e33bb445791b29f17116cae2c7a92341549e38687a92a4d5746ae895c49e5757447958f8aabb7576c93855d9abb23cacae892431e824d047c09117245a334a9f9d5db27e5501eae88f2b280d446eaed911aa607576c98153ebaba23cacaec924327d54896aec9224a4b7576492d507fabb241fa791cf2b1e45489eaec8f2b2ba2490c9134fa5aba23cac7d2521b9e56574490d521f9e56574490f522babb257447959243245548be795922ea4473cacae89222a4433cacae892209f273cac7c94f919e563e42804d5d120114926ae89248a48b57449228b6d170949e6aec95d11e56490c93c4f11abb63c42875d5db21d5581eaec8c88ac0b57445b55603aba22da2b00d5d9191557fe9f189049e673ccc42655fd8f3a4b12afdc8fd0cee4a844c18fb0abe757cc3868900abf3434428191d4abef24141e983cd1df2434476955f59e3a47d2af9c9012afa1a9c47d55f1a33e0afc8fe55ef920a234c3df868123b53f6e1848305061a0c3c1859535208e4f8c47989050a0a1efcad84e859d0a3f6c82e55ed807e4692759ceb31f5d57ae8fa92fb8bc64beaabec9010f2211948db51b1820246c2738c8d32a85399e7338e7123d147d68fa92051dda55f29edd21922bd3b260f280e91d5538fe232860ca63b466c98e91b31c7e466a73bd5d12bb23cac73b922527d23b229f8d5db247e4fc2a38d4711e0a4f6aaf4d471232954ee273953aabcf1f4c8944fe1a4523f847d355e590aa2122af1c8530f92210a6f9cdf31bfe3dbaaf0c3d51df1577e47d86a71eb9577633595b6a7d3314c9f48c54abb7576c4828d9b11aa3672aedcd9b2a623672aeccc7f12021ca46405247aba22dac92355d7972e40b2aeacf192a6220249b750f5a1ea23f28dfc49312fa125a75acebb1d6939ce2f481b711ed3cd647d8f351ce627148df55d38a8204bc47951c391fe1c343c891c2aba32d7c9f68b60a83f23dc5c48b95283d3f766348fdd18d5))) (q (q (ReplayFast.packedGroup 6 0x2f047d44f6596a6580a946c84513a621027f9ca99164623c48048f2b269242d2813c90111f248248db88ef2a5e07a47f34fefaa46501284cd0991695410e6399606a6d72404a9793fe9eb348d4804547792021184a3b4fe3993232b2763c79d1d8d4d669598d4a9dbf13f440f84ef0bc646a2a0cd00916f94ebe8049228a86331a463594310e0a244ab05d12521d54da6639960719313cf6634825d18d5552e9fa96069eb72d245a5943d1e0a57b2a60d4751b125302a86cbbd1f4d3fb68048b7d172153066a08d5327e348e49f855eb920e55947f8537d8f7e4f9a911d22321a54c2e935947526164c0a959c30106063bda6f7c7bf1bdd3b1e7e88ec6a1030f4c88f4e858cd6227c74854719a9251c46a554fb8a0653eaa7fc66b10a653fa775ceeb1d093ebe48284fd105a47728f3c4eb240942ce451955cab0f50dca6a54f7915a22a448951f5987a39da801c98b202953fe2778802a0c33e8c912504d8cbe51728b6c62122d957ce2cc859b1de93ae63b691c6a8db51b44775479a8f23ae423289009ce72e747398b9e9d733ae419588f3065223f447a842528f254cc18595f311e20c3c826890720c20c24182953512021e448df870d0d621e9447b94ff20064fb48fa94f72b0e4bea801c90311e614a447a95352052400c83b90832166479c90c8ffb1f5d53de479852911fa53dc4d090b29d7323d448295f311e24134483830b061e51e4a998eb911e640d447b94df084a4184840833111fa0c2418286811202116c23084632a461c343d288ef1dea43449599309264e4df473593ed2bd53ae675c870d12013ae618283092be64134a3c88f1120e4184a7f8529120a23e447a84252a6a3ae49f6819523ea4f6c47b88d30a0a43fc97d94c1106a550c33f890108c2118c7f64eb9a8f254cc185830f209a241c47a902920ee240423191bf1d7223da87fc9050cf243faa7fd4ff11e94136a3c904d08ca2402826d04d065623cc19488fd11f223d445195f311e25434a3c9533061e0c2c3888f5b11de552c47b931f03d240a49f689011e7a4da2aa5c7112be623c4826832b11e614a419488f51146187c21294792a660c24182830f061654d484090832a964ef42f2960b1196486427593af236641dc1a890289eb70cac47984571eb54136185830f28f254cc47a8905209a1c4448087d311f2228caae88f7263e07a47f893ed2051413648287d32be623c4a86947911de115c82694191dbe24149ac88fa9dbf57cc478950d28f223bc22b904d08aa24143e9953511fa0cc44798529120a3b7c33f84a1094a3f8a76fc8f3120a1c444638edf1eb24dac3b684a320863fbc77a4fb9a1d63dec892518789fe461a956c8f107ae21647584f5b865223f477e83eb0f6a3bd47ad867b25593d667ac88f31df20f7c7dc53dba33e466c77693daa1ff20ac8ee5479a8f22402a7fc8f10a5253fc87f5081a10223d2972c8292aed420645784f1210551e638694790f2246daa3cc6a711f55306478857907a2431aaf9d5f312062404a60889f28f2420423192e5204d51e648094c10e321e44af98903061e0c2c47b94792a6611948df8ff3251951e6185830f1202530438c95f3120651e435c86bb11ea55941868309060a1e447b288fd113e4f8ca228904a103240438c879106120c14186830f061651e47b2908111fa4f5caff54c192021c34af989031202530423084631d3e4b7447e86b12b7223d49449507222e23ca8c2c8f52a0e3bd4479859909ce461488554c192024b7447e86b10f2248b296ed5b911ea57cc481890106120c14186830f0616411c9f188f3120a4b7423084632a0e1ae4a6052ddabe6240cadc88f5061e0c2c184830d060a4f8c48287bf208e23cc480879111a64b74aa1867f2a0e1aec8db55b992021c34185830f1202241cadc88f7237e1e44abe88fd226a4b7ca6551bf88ca116ca65d31f11dd55f6af98903061e0c2c184830d060a4f8c482904711e623dcadc89071202549c477931f0a76554447d55b992021c34a9989010f2256e447e86b1245956e6adc953312021e44af9890306120c14186830f061654d482393e311e6241428287bf2afa23e4a6591bf014223d4890861b0c463f6c83451bf9202549c477512191ea22bc21289050f2244848df848f1cda551c94b8669208a3b44ad354cbab7254cc480879111ea16642cd9523236d55f6af9890306160c2418683052b72411c479953312021e44abe862d0a761aec35c9069299638fc30b860f1fb70c3c1858309061a0c149f189051fb61e8c3d390e8ab732404386953312021e44adc93b111ee54cc48389010f2257cc4818309060a0c34187830b27c62414ada95f5120255f435388faabeb23e40ca80a1229a54b447a8425115e46fcafa848f1d2639b495a88faab7323f4358922cab6b56d4480957d0d761ae4adc88f4ab6b4fb4af98903061e0c2c184830d060a4f8c48293b111ee54cc48389010f2223e4ada90bd11ea109445791bf091e39b447d95151d2a4ad29d8c9012a4e23ba96fc9010d621eb48d053af91fa4ebc47e90b325bd53ce7368492a5cb167447a50b391e642cc9725271a4e22412ac5c53909fe562a738c6811ce14a263319288abfb1094afe53df8f3a19ac8b75341a9b249aa734cfc7224a39a29facc55189231749fa551b8f723c527e0d2c91df157b62c185891df1) (ReplayFast.packedGroup 6 0x2e049278bb5187a3e648dc87a518aa4854477957d2a5e23cc66791111ab6529c73494f508c653c469b95d1070607a4a558b7116f62e5c81693d72866318492a93cb11f2482447781e9084a2abc8dc8901071e257c72188f120123fcc5a48b4b26924d8c0ea858b0b0a3efc8138fc3026a04c44548e3b23854f2e9188ba72a1a311c9fd8c5d2c02496c8218c691e4e090470355d1964650d493492451702493c5da8c3d1f3231546678d5b11e22e1c5ca8bab27ae50cc630925516e22deca4d950d188e4fec62e960124b6410ca488fdd1e7a57447d1528d92021e3c353957d11e64b449f388af10a619ac946958b0f9645bc73293cb253a3efca8750c1973a2e7c86085f11f85572e480957d08c6118435388a32b72572ca47534192021a9c9f3928d0f9657dc7c2525b92064294690939524b6497c9a05555a94a3f9a9e0c8cb278157b65a495ed1695496e8528d8924763c447d5923d2472354c6a094752a12331c6528cb0a4a713bc8d455cba92610943a395ca9f2b3be47df91caaa8b1a8c7279544a91f3924726948eabef3914afb4f519ea23e52928d25124a53e667a892529e233c447cc4fa19e223e82b00d60124b54e56b008c9eac0b580464e4f2d9e5a5812934d2692c093ea65e18fa8ac072d54b0154eb9d2a53aa763cec711f550964d89424aa7f54fc483508f9c92423a9ead52327a94cceab293329d0b3a1447f4f8b9f1624028dfd52f237d42f60ca90bcab7b56f4483557b9cb655eaac1d58311f95026a0488f89bb7376c9ca4f35aa5a0772a7dc7c529f5562e2cc958a9e833d044805527aa4e2402afed5fd11fd4aa635492a8ab6356c448255c7ab8e2402736ce6d1e694f3e9e78900a6b71c7c9ad4f71a4323dc2a80ce4b1c8e5402732ce652aa95896a9a89052c4a23ecb1694b51201586eb0d90d2a61b32c49865623a1a2588aa5ac6a7296a11d423994b32c4558b6abe88faa337466c481546191de038ca3052d787ba4b5a98cc04701e63d52aa4c8ef155a503c93c51c584324712b04cfb71ea9520e482850324e1491e9ac8d52a44348848695359a6b235229f8cd531b124fc2aa7d1031c12460a738ce7112093b2676488eea1d343a4aa74fd3994a32b2b12c90511e223e4b12812b11f63f4c0ea9247290623e40f381d502564bfc7f396091201520e48388c70fa623e4ab4936b11de520c809524791ee491c9de88f4ac1323bca979608a48f23c47e988fb2c4a4bfc47789010f1e1a9c904560992021e3c834c7a920d13f4e47d89051fa623e4b12960903ce2ed4591943524d2491cb028a991f365524b018b81249e3d4447d88f102564dc448291112a6a356c98c8b89283e2f047d48f952c5a54cc7f3952d11ea2dc44808ccf2c2239a4a6294f5084a1a9c2308463155e2cdc7ac88fd18aa3fbca4993e7233a588caa7892b209a212c90a87a30f4e348474d9555177a37648978ca5109e381c8af91f11f4e3c9c45188a92a6e495c6c489131bfa31842f88ac527f62e747d2960123ea4fd461e925b2c0e489c92e8c9f193649eca6c8cb1195a331c66195092bb558b6abe88fa9fa7241c46387d312024ffc23084631fa5576ea6894752bb54c6647c81e70f3a04ac48295352afa54cc7f3952d11ea2404a7a842526321a9c231962d2372212c8ce9623209a1e8c3d3884f1d3655549979204ac5b4c64b0790d0a8ef23dc281859923ed582648288fb12021a9c7f795352c1223ea7f7c7d712023fbca029476ac13241448086a7209a23dc46994932afa449c42594050f4e1184aaa8857109e588cafc85032c1223d2b15c7a5261158a6230962788c63bd2731ce631de9531648087a52989561e7c28fe7086e5492801d0032af538ee4778903120e0dd47d68e95201638ec1bf81ad2b0d5826b0488f6ac4b23ec47989052a6a39a2b11d5bb209a3bd2a7ac79d10ae53d2a8acfbf2a29588680492309fdf1f5c7f790d0ac3f23e40f4819525b158763d286b12925586e5b89220a9eb188ca7a56198f1e1a9c8dc50db8d4e1ea486d4e6992021a9cabe9405233a11847c290d1209948de91c92371cd1585e91c9124ac2b4bec8fb5543920a234c33f87d52a85468623191a0ac2723dc46984390c7214149f75611aa4e2402996d601265a54227cecf9d2c054b16aa49602a92331d4b03531da0ee458288dd4752235490e9809242a1d343a45d3534d91e62cdc9b88e76a197215c31190ca9f2f3e5c7cd934d153146ee7e891baa487490c74a5499a0123c24a4c943ca1d72b140798ac2a24b3f1c91b8f11224a3e648758faaabe34b640f688f29ccf1aec35c95069d2b3a5448155f79c9651daa43c12b11e53a568cf894323314ad6776837521113a4e97d85d10b9e3b4aafad0d1224d56d64c78f16a7633c1c79350e9a22a2e22886c3e921a13e7e7cf90d2a0b735246a5905b06060c0488652df97122e9cac292df20a5569e180919e9da32e745cf9053036e06d47a34fdb8d624a32890cf8d1a813dde81e8f76a99707440e755d1a1a63d6c7cfd3af1f3d46764808791108246dca02846121a153ee2cc94faa337466c4b8919c9fe72a645918ff320123c24ae852dfa6c64022a79d4f3091d3d6659188f111e62cdc9b88f58a26b3174821557d92021e3c35391b6a22f03e4a4f52899e0e3bdaadccf4325bb3e1489355ffa5460a449f38902a7af)) (q (ReplayFast.packedGroup 6 0x59968188df51e953d367a68844a3eb47d4b31c94d2315598647c8f3729ba4c9aa88d5111de5390e0378e42acbf3bcca16804f02e5597648087272989596e6a98d4128ea54247e98cc8acb321a4358954ca1273944729909311f5450e90a87252925504e83b81ed03ea23e4a099142acaf214c7ae5655826e14f447c51bb91fa1a7c8dd50fda1fa3d54864921511961c943ad5653997632e430c86212ca1482e70b8fdf24163bdab28c7730ef2244a74ec7bf1d3945a6330945c9c6b1e549dd542b9f6e44fca1555d990d61f4ca285227a44e49ecaec8f7ba2223242b1bc9052c6e3bda93ed27d1ef53b6e47f88fb0f1e240c44f885f2bba3a1476d546ba8d643f27b5ccc529a13ad675a88f4a8af240435394569c07380c7b54fa79f4e519471a8e2f22d1593e479928f1dee04348d1564da07a4742a26c725289958d68999634a76723fc38c93b29d6b240475a879511f53ad64808725072e240475a91b711f2169441f91cc9d6b0e5c47c84651201585e4508725288955fe69a8d2b1a7a55fc6aa96169d1f3a3c75a8ef8ac7358e44834e0b91f619ac86fc8fb10a6437a706d01b1e9b27544214f5391f61a7c7a95641ac821bf47a64e138256574c4798e9d90d621229b0cb7b283e2e5c9b0543992021a9ca1c555591f20754aaa5619ac322402702ce051d3a384c70691ac9c0b381470591aca13723f43d286b10d024742af2cf1f2bc941a622d9068a72723ec94182132726426ab25c8f10a4a4e0ab24c3d710be15528a4c5a32291481642a8842aad71e74ab555138df2544a910cb892441474e61e91d2a6f310b48a4528191fe1c6c940543d96922d2ca1e88f1225a23cc9bc9204ac8f43242539152a0db241c392906ca1b71e5439290daac8b492c47751cf8642473ab21c8f5114247ca8aed15d1205590699786ff1e99542e47d885f2a1558fe718917eac7b03847db963ba70e08748bf56398706402ab1bcec1285708748c951678f3a0f5c24655918836564298ece77231143d61eb90c69c5b23bc7aa8e2d1f6d4e1e1319386ac473eccb114e2d9c5a43d2998d33126393d5e7ab936d1fbd38b67169166a3eb41dc8fa51a5813e46928adc90722ae456c9f6942aac6b3b747795633a6ea562477c4e759cea23eab18c57922f1522e45190149db723ec335889f2a163b6c1e7928b29154576457915ca81b503477a515d9206217c8ae562f9f3e5872819c90310be13943e89032a40b05fc77b55db82fa244298ed31d22a5581e4828d37214a4dea9fad0971db5472680a8fbf239147d678c85631e9548960868172a7bb08fc1268c6927b95616ac292249d773abc75d91ec9e4b38743408f24a20723dc1c18115220550a647b8383285138ce7ea945cac1323bc70b9608aadb23bc070956ca51b4c049464fa59f4a2412715ce2b1c6645fa7d2c10d05da4dba7d3ce2b1c6645a28f8c8fb07ae2164add916e9e67214c3df8f32a1d32dc45bd90e911e9473630984652399457e5d38fa8a33b4a8c4205045a3b6269482253b7a8664eda7f7d3ed25b141964e59064a96731dcb0054b5ab92445447a521b91ea486ca5a50d3a1de30faa5ad1152b913c2ea188f0b297d542ea85916ea11b24143e9908cac5b1f9c8b7510d8d624434a504e8991e623dc48285051f1239f673e8e8923f1523e21991f69c7702849c651d391fa314c8779060a11b23dc48288c911e6141484694111f123a2674491d2a04f3c9c78295629f5723ec3ce83cd2135526e5bd949a9d8f23ec3508ec69f2b10847ca52d38c5a14ec71f4f158f4e234431d8f14ab4b0bbcad24ed39096211429f8f42a3a7474c76992d31df13c467888faa9c7f184c71f509d988e5724b0e520f83323cfc9074eb988463ae2748ce911db642727beccc31ef93fcea9b8c60a65b31dc9965009998a3df29d8d3b12ac5390e0cc920ea05b23dc27c85e320594e2e9c588fca79723f47e8931b07c64d3a883c993220d37f65628dfd158555ae210876d0e89417e273905ea1d348c48744f8f8a0a3b4a7d0cfa11f1d4d1e47c85a50c264d1a96fd2df2ad540b6883899325a95746a4d950ca1e715fc2c08912a4b7108c21991caa2a325cc8a855cb9f2248d29dbcc6127f731dcb024e69994a4872affd611155d421647783eb0c724212b12c30b2c49526661e961c9e7b2cd44798b2311e2410cb0e8fdd1e7a5262921d24312054d066598cc6a51b38746f553dda7ba410aa8dc8d12a3558767dd9043292243bcac2cc551f4552667ad921f2b9144966a79124ac4b23ecb12890108ca55f27dec1991f7956de3c795b72393262c8e44fbd91ee07d47de52df971223dc96f94992b09589648096252c3a23f284cd099169158964808bb52a6a5894591943524d2491419c88f3166a2cfc47d878f0d4e48248dc8aaf0f4a3e4462a92352c062e049278c3d1f3223d49468b89283e4f5c9a0943316e231845bd92551722240c47b8383187a23e4480878f0d4e46e43d28c552a6a57fc904957d2a5e0ce44798ccf12be2ed48888d5b1cd253d469b94ab27f61a9c3c792df174e19949db90c0a7f754346238c5d27f62404abe846308c2572c32f95b8a7f74fecb00925b208631a4793824121e556a6ad48d4ea51b5894a9a88f9067223ec48086a72bfe23d49468903222a2c8ca1a9269248a2cd459f878f24122abc7c892352c06) (q (ReplayFast.packedGroup 6 0x4d82704c8f30256382286bc8530cc2435a8b1d53106aa458aacbd42d2b2d3fd647b890505463fd2a65c1e3299541e63ca90789c6339f475f92ceaa7754ec4814f298cfe3ca2b3dd67b260d560e47e868110f2560a7fac8f3120a42ec7fa8e3128515946b288cb89cbb23f472e95cca8d31a04a345257920a08741759676a4ab495492b93e918c14c8e6ed9323120a1efcb0652359f3648d2b6bd28323654b1696289012dae3e4455788fb0f5250e2840c8fb0bc6414484052c5a58a526c8748f59271223dc3168e3f12014e2696290e91eb2526c9f6819511ea14ec8e689009c7f14ec9f68e3f11e950ee23287a5287542068409388a88f23cc08a9446a30f240c333881d22e14b7e96f950caa27544c37c83d3230d526e47c8bb529365432a58c70d296152560b194949fc32cfc7b24fa9a7ae3ea4a4d8bb2a2e345c448150e991ea2dc4874950d1fc206545d956d79f22116c5575147a5460a8ca314de39bce37a46f1890306ea47fa9c2c2912709477646387111131476648291d913aa4772a90c8fb07ae5482a7ec8fb0d4e23c447d885929f94f5672488ef0c724f543d49146adab19c432e8f28a45b1e449164fdb90e63f6ab69d6a511f55b465ca8baaa1eb216487a56cf891612d2b52c9012a665a944e69438ad9b1a9cb5656cb8d4e595ab64c8fd18a643bc89a56c7920e0654b5c5579920254bc3869578a9fb23ec3ca83d7255a39d4a7e56c5a22e593ab61cb49169616142c589129ddf56247775683859a5a0a8d5c86b23555b06353937cad7f4a3c8184f338d4e3cca704c10b02ea40c2881c04902ee05caa14c8f7022a5994a1491031c125a5a8aad155120d46f64808795215145ce8b988f0ad03587464c54b78a0a52dcb404e6b9cd646f2b5ecef925f610cc2ef56bb920a207c3df91d8a2ef23c41eb9176ad73241c1c19108a38b083c8e256b782f616444784eb79dea425c75b56b5997209fc65d56b39642055c591565fa51e597a9efd3df11f55ac6add8842ad5f3c64818517d91fa31547939258a2e345c44cf917cad5b46d44e691b6ad571a9c4298f4cad535224a62568bad16241ab28d651197540163ce9004ad4f441447f56a592021a9ca2a56a392021ca4a6250ad8302244287dc9050cfa43ec85654379faa45528b9c3d722e5547e1e6951ea1c323dc08a90e0a27f44fc17982f7286d57367228e472b9a1e948e84ffba50648643f78ffb12054ace48183752566569c81f81031ded569e48182152b4d461e4dc911e9f1f3e3c48255e38d4e578a979d2f3230d570eae48e739ce6570ab50cc992762410aac6c907232254c4ac6569f92060a449809196aa170f3ca8555fb91e20f5c9d355c3a22a414c47b8f032b863bdaaf0c8f12bc24d9295cd3ed032a4ae292dd2fb1f7e496c77c504d8faa4132867d07703da4ceab49d69312014a6647e92991dce433cafd503191e640c44959066ad375a74762969b0d763d32b4ec7d50d72212ab4dcec521a22122777d3751dde50f2822d0451209526e0ca88f516e2526ab45c7c92d154d96478852927024d92b4cd1391e064c1ab4bce1b021a3bdab4ac7a52d271c34b0c502fa0ee18b48174f89a5c23f4275bd48922d1422e47b88f3211610cc46985051d6e3e2477c92972d2319e440b568f91ee234c7444fe191ee2e1c88a8fe0ad1b241c79b9104ad1722848b251a780da01e48d35689a04659cab43c86510de4cbab42d531139e41ba8d8c9071e6e4542823d133208d44ae779912b2361438e481821321c546be69a88051a6d3ce610a8f39235d4c0e4838375052258e2b2dc90507060a44a55503591f250b481a5263993232cc93194d924d6596c981568385a23d2a8aac8c722aa26c48b14eb1aa5a075475856819e321414a39567fa9a247e67348cc4a28f10e48a350edaa5e17fc8075151920e454487651ff92060a44b39c9031dee3b04b3951ed83ea01440b94f2b92060c7481153cfa07a4f3c8e8566991f659a48e05407a80e3cac4784e8baa6a0ca4aa65531aa6223544824e979d2e3a2c8f64f959cb2394472b8f94a1b323bc22d87a921b140de81b88fc9c6754b430990b89e5b3cb45a49269286a2c8c590895716953d9e47d83d91ecd58f6b1e88fca393472447f520b8182482a73ace7511e139367268e32a7831c949e054ff915e53fab36ce4f2cd9505614b92a30522505481051698f8645a2a89d51311f541a683489009c2704dc70951cda39a23e275cceb911fd4b4e2cb92d2a09b1c3c82655ddabba23fa884c907221247fa8b2c90722ca273c8ab54ada95a23da721c26b1c85441e47b910723f1591e83b96469dbb08ec76e50cb913a432aa8dc63f2a3555167249544a60f4c1c65c5155a2aa241a714cde31bbe50f2957c863255d38967128e2923f5446e4818d21223556deadb88feacfb21642948844a6f3105c9bc5499a93223eab3dcf072271386e81896651c3559e69418e94acef24148c9894b231d59b64788ec510b259b2731cea11cc559d62ca90c6ace7085474a5671a506478a983ccbb29924c1a8a2c8ef1cf63be42189144a23b447447a511791e607b4880549fa93e445c07a8ec0acdf23c4b36c4e32815482e07080c701960324062920aacd723ec7e886a121024b8aaa9c20f2aa559a64be916aa23b107c88e519984264662b33c8690f7e5532b2cc7d32cb1) (ReplayFast.packedGroup 6 0x513a7eed0432a963f74ba1575790a63a7c421575592021a9c82257539f4a58daba8cb7126c15d26ba49138a78322849e0574f9fe64fe2ba6cc472e355d2e16982d71e953bbe7779418a15b32e465d967b050609fc856573ba8325ceaba4c58f2ca15d1e55784a915595d16a638f26ae8742d490d571badee5c6aba0c4eb23c9498e6489262ae7f21944288844a2e745cc478505f8f4a524a8b9c4f122e53c6e48188af0e363c6c74f905eac9313c4b24572da94e5cb2b9ec19d033644ca768d0eb1da1467e48194e3233d4a1694291b8a0af23ec3ca88532cd555beab788f6a8071c94a014df59bea37fc82b5557966a23ccae6922f2aad4836ae6920cac0b1c4444c520d966a23cc5568a99281e48bc90652999c0e4a62b88d7111a5142a6b9a90a8a7f34fe4b02573b97225c5ab9cd21923c944f61ea913c9c2323bc47b807b1c215cde1c0837d122152d6482832929695cd63948900a917522c47f573390d2426ab98d5cd11e65064aab94c728795cbeb058b7326c13d466238f50a03340f480c572d9dea522433f929a9c233844a6a572b9202116ca3f4e87891a3a1ca564f7f898a107c246564b91e21844b254f359e6a3dfc0ef572989fa20b440b54038f2a500ab93cc491f755c961778e94a6434c8447e5723920a46544b9918eae430ce4b87516d90be22ac3c9916ca6bb23e4050935ca97b41843bd93b0a3eb48a49d794c721314a8677692a0a52b4a54483514f91f2403c4aa914eacab3c7c0a388f12caa23ca8f7d1ef295a47d48fb520d91de2ab49069556aac7558c47d4f279e4e52f2b8fd4b327d25802874cf9b21d22c8ab8ed5cb275d573659a95ccae374fecb0293e9a7d23172902d20512055c6647d9097200a3bd27c5c7951f15555ea0c93e12465580e1cb8297062d45ce478885f22e557a640395e89f373e6c7b296032aae48d2b6dd6db11e55c5e5b888f52b5a543488a8b89275d5c560d381ab20cd4c863d29320aceb0f54b3a5713ab9250f49d75711a9a25a64661570f91e601440f68e16ae1b23bc556940f245d5c2e7b28f4f1f2141ae8359154ae134ebc7a79228acef24141949676a033014480c550baa1623eaa39c8f303da51cab83c901212e4112b82cfd118a95c0e710941eae03241c1cb96c6adff187cafd56fda46a4eba8e0c66b0f1e4702b7dc72728d1460648087a50e4e46029e5c8fd0f4a4f2aad5c81f0b1a56aa88fc8fb07ae1e5488f515f9722457aac6c905022a42ecac656f992021c64b0c53bf8d624efa7c8cf911eca580caab95caab9b5bbc59f960321d22c8cae555fd91fe19ac45790652bf9492692495ccadeb48c4710924f283e5bd2a15d42b120942062f29080a1c343844824f23adde3c8ab02cc792c094e5663c9394ac0331e4b00525598ee4e52a9bd53724a95bdea9b8c62a86750cc92a4f51a866318aa86cba92a193cb67968b7eacdb3cb45c052459e5a4912934d26916fd38869348b80a46349a49225407a80e48c2914d407245148cea038b7c9f373e6c91952419f3649027c8cf9124654e0672b9380adab5b5477a568fad1e2412b4bd69711e5565eacb88f8adc35294b70508da11a23caa1bd437120d4bceaf992f2a92b0594a4a4f399e7223fa9e7c04f279d389e7138e210586467a955c45b255542ce38c90b2a14f429c479522da45a240283cd0791201401680288faad2b5a5448050eda7da43b271dce3b11f139367248e4cab3b567448351cb8866472a86bd0d711f55b8eb7188f2ad5b5ab4480504d8d4a4132725ce4b2cd95076729941ca89f1ea4a44878aa2d31a8c3919168a8071a7ca014fb59f6a40529c0d38109d61552ae6d24f2b994e260ea93889f2f3e5c5da944f17023d449eb8b7126c15bd69eb8f50ab9b57347a856f38a525bc642c86a710855bbe7c89240ac1723dc5c391152da1513e9228b81249d3ceeb318904a96b24141479256a53337dc77b55b5ab6a4a629bec86926f9487e90f94b49dd73bac79d51d3a3a623ea88dcd2124be5364994911aa08b24043ca84652d5947968f288f0a3eb23cc83b8f1923e94a9e18e92a7062d48867db946aa64339ac990546b9eaa4854a3554b5a96a48827a3d4c721d63d1c85a55a792060dd46f195a7208945ae47d916b223e4a0ca27512ba54e44aa8ccd199120549f693e960aaadb23bc05081e92ad95bb647780a128c1598e4798339022a5b9c0fa80512cc53936727906b1c99474686392191d0646cab5cd6b9120d47e6648927723f139ae73591d0a79723f434f93caa397108c2f2876d2395380647d83d31cda1232a40d48112093a4696d8e909f673eccab54df79bee380482b4fa3aa5e119481452f39dea138c9795491a08652449f48fa2add70a248a0c33722814236482886b21194bb61ea92ecadd3240435388faadcf23cc0288339288d5b96a9d95baaab3241410f95589c73375c7818e38a54322848a84fd791fa3f447eb887907c64a827cbd2691e5a50d49208b351f2e2c82853c051214d5b8e0968de91bca3784195964eadc34d4c9088ef2a7734ee424a56dfaa5a18448a7541d9cb65072a39c8f300a251cab6ec8fb0f3a5482b6dd6631e955ae615196b8adb354d47ef559b8d62566a71fd28322dd4aae31c92aaa71304dc8154f599e6e0e5c90952ab87d61eb495550e991e62cd48968fe0ab9b4d849eb542996e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5b2464c8cad253e4024477975f2f4a5d7c5da8aaf11de4bfc5908f912dde388447c8b7126c24f5c47d8c3d16f623fc48282912d8e57447cb943311e221646ad8143199e38dabd2d35d176a2abc97f8b211f225bbc71088f916e24d849eb8c91276e23ec61e8b7b11fe241414896c72ba2311cb648c99194a32b494f88f7222a3e5ca19907f24c22e1c4788859214a34dc6ad84f12f4a14a459b95cb199e5424b899264af4b527447d50099a42499c93593b51f424e0491c8d532b9e3df48048cb91976532490e877b0eea474cac495c9275e572c8cdc3d726ca2cdab1fc85926c9499693291212f3349acbcc5797a2425e5ab88cd37120a354c6aa8d491a964dcc69e82fb2e2145866909160ae27324447f94d31ed632e465d94c9243a0a04b8991d29c6f2c847c896ef1c424d849eb88fb187a2414478926309e2502abc2cd212f0a240a715ce2b1c6e58fc8cd579ba7f6497499594d92a125e4e6908903120a34dc85297929f733264936d3311a92352c181926129b232b494f95092b9e49bc99893b51a963c4441693812d3249b2bcfd6072f3d489694792251ded575688392e105da57529e5c873279548864778f090cf248829b6d36d1f71525e9429496a8df5cdc13e946eae833294ba05497a15e3a62bc5d0611a42498490e94d91ed64582bc2d78526fe48e49c0978b1e213d3e7a78fe0af1b34844818cad253e5424bc695cf1a5249bca6993b519763e843bd9357a7024d5ca4b55dba7023c42856d0ad1e06576abc7d3b52f1d463e9c08fa0a77f15a49df5331a4c232b4a6c929f29815a867c88f4f1e4559d6b3a918aa98349aca8494c0a49b5d34623926118ba536493593b51f424e0491c8d532b9e5424995924d197632b43bd96a09ed323bc028890511fe3a643ad90c91ed24cc4760824d231e0434bcd57a39aa634a4bd0d23f2c0e3e84bcfd03b27014586694978c9ed323bc0718045244e3da483b9160a15f23fc0388285215d5e7676094eaaf373bdc140946ea617497499594d926155e669da97979aa65e3ebc78fa0af2b525c9c05793a8ea5302bc8cd531e225e3e91c9380a61b4c3491e578d9a42240cbc2937f24724e047d0978b9f8e5e269379475214a34d2936d4d3247234a49bf50e1a6a64382869cc5311fa496486994329ddf4fec9fc976f1ddd3ee6b3a8ef8abb732e465d9307050609fcaed5741a4c232b4a6c924d24d6542491d95cf1e22354c91c923cae9323c489c97492e813c366618f0ca7d74fac7dc4f8d9f1a49b2bc3cf8d1a8551d6a3a926caf0b51d46a1529f99663322930ccb124c149366588cc8a46348c49265245a48a4932927d231249d3d96922924ea477361c91d523d9b0e48f29dacd89247548fe6c4923ea703362491e4f3d9e7a5b22a5cd4b911e5468e81891a2a89f116ca274f299e523bd2af4d5312bd141ae83589069cb7396c9c05513aa2623ea9e0c59d2781592630f9648aceb59d44785721ae4223ca9dfd3bf11f94f567228e4727a95a16b9a9684a41b483447755ab89da56aaa03d40724673e6c91950f5a1ea23c288dcd8911ee44545c39231249a3884b05925124b241fc88d93fb2b7e457c5b88b7aa44f23bc071804528d555fe90a8f54aea7241419c9752aecf23dc4699766a9a310dca7251f9992239dc8fc921d29a255fc93d92272d324ed462a4f239e463d9296dd2db253d4dbe482913f067250ac086936eaf0741fc92f5559920a0a9caac5749a2721634ba4577591f630f4bba55fbab9657ec59b5733ae6623f2bc0c41f1e393e2647b88d31dce3e22b75c38103f65baabbfd2150f4a38b297ed48925fa3bd2bb4c051028a08ec8d2564d8ea61d448fb52ef91e20f549774fbd91ee04547de51a3a346419ca9a964ca523241494895591de5375e6eb95c0a2bf23dc5c3911522bd4fce69089031b12326c6598cc72a1251d49f98d2929a25da4661526391fa43bc62995bf296634dc48190a51a42362462396c924aa498c8888ca522355df6a6390eb23fd5dee232853129f93d4e47d88591ea55de635388faaeef49149278b711e594ede61e88fb11fa314c87793b69ea723ec3c78f529ddf3bbcae85775988e5b22748c8fb12064a0447f866b115e1e3c4298e9f1e363a42abacddf208556ae27e95aaab134dd4ac49574a7d35724aa54ecb8f963b2a7c7c86b1f1d495692a93e927295d9656284c715853f765c388f72a96410c7ee921b1cae5d92bb6c0451edd3fce62988fd1fe65db2bb9d2fb23dd50765cf941d173937a66f48de71e4d5dc67288e532ac55dbe72c8e5b2ac5377e6ef8de11e4d5db69fd90d32e9947068e088faaaeb55d4a1e5763a75e5d8abb5ce292cf55da66528cac9f7730f4a4c8fbb27295d9e77396471e2d5d96a6393b0aec757248e9530baa123624985562bac5623f2af7c90510d257bab7dc8d3086e5bea76cd2fb1db13a3e95187c922113b6621991eea3bf477c76c8e8eaa2b1c34a8a571d91e22c849ba971cae2f228c3888744ac435884b8b5681ab925a02bb0d49119315c2e59f970a9dcf23dc4698ee6a82f40f478c8565282d5d7ebaa88faae772e24b9d53b5920a1a0443491db1d5e3d82a1dd43b1201419647f879d250641949da56db85ae0b4cb6d55f590d257d2baed0ff1d295d6e9419668aeb3410c9ca548b91fe1c44a45574384724e82a27c7950d4e) (ReplayFast.packedGroup 6 0x50cb7888faa44f40d4480975f11de4bfc47888f903da028447d86a710b2489c7f38e0d0a6a14bca44973300a255fab99c52f0a6a522429488590d4e23f4b99962b0f4a21a4b3386f9237244c4b4e969b1eee1e4c7328e7f1cf20fd4a349273119e22fca948eeaaaff02dcabf9492a64348749c0927b247234acbc38d529d33234c47e97330d0221a481e8e99016a51aa913d75f11de4bfc47c9035120223c447d88590d4e050c7a64f3991de1a04855946b01623ce47db4e9991fa1a043d288ef11a63a64a359227264203840588f071e723bda99eccb9197609fc141933ca06b40d4869835512021c94baf88f9071e0e4c482829111de02849f8936f299a23ec90a86a729254fc6869890111fa1ac47af50d3aebe23e481a838f0726241414888ff11de07b405090d300a20ce49f892bb1fce3dac134835304d64dbca668287260237ac8c88243022202ec8274f6b91f623fcbaf88f9120a0a441ba8ca519222ed455788ef25fe2c847c896ef1c4207b405093f11fce2dc49b093d724922dec81a895f26065744a9b907f07260e3c95d920306fa30f4ba69261188e52fc47b9115170e54b46678901214a34dc6ad8f6b11de4bfc478885911fe0dd447c81ed014259c47f34f6b98aa31748218c99195a4cc494f8d212a123c8493593b51e224e0491c8d532242534c7b594c9243a533c83095c92bf64eba9f8c8ff2ebe23e4482903512be240447792ff11e204f409f88fb1f5a1a9c42c930327b223dcb13c8fb0d4e23c47258795294e47c4b568ec32c4d434e47e96a311f623fcbaf88f9120a32946488aaf2dde23bc97f8b211f2238845da8b7124924d849eb90d320fe2dec81a895f260657447f9926111fa333c8528d371ab623c480f8b372b9630f447b9115170e32445bd95d1188e5b2464c8cad253e5c4ca8491211e4249bc9f85035aebe23bc47c80a111fe241481a890120123774946813d027e3eb4ab78ddd2ebe23bc47c80a111fe241481a900911f64bfc47890f926ba050c09e813f1f5a24046ee88ff11f61a9c39287a52ebe23bc47c80a1120a40d42ce88cb20120ce497f88f110b20a441ba81ed108a1b9491394972ea63da41ac96dea6bb23bc48296eb06720a4447c81ed01424d7495d94852e1e07641ac9006aadf315461e975f176a2abc47792ff16423e4447c80a116e22dec47f8375120a4e14ae88c4718ba5bbc710936127ae3244ba6890111f63774ab78d21206a1674465872520123e5ca19907f11e221643538143027e4d9c903859d120a0ce414888ff06ea5d7c47c88ef03da02841ac8f371f4a4e84109821f1c4a51946f58f1905d63edca6694d5242a43243b08e3923ed481e9038ca524c223e40a1890511de5bac19c805103da0a448528d371ab64bfc0ec81b903a64cd41b7837d297e410c64c8cad253e499c93596751efa573c6a992372c0e34a466794d2a51b23bc48296eb00a20a4447c81ed01424d7495d948503b20d649b794cd21fa0a1c9464e398bc638e2b3ad52d11e22164b4c9139021a4c3cb3a4ddd91de2414baf88f9014223fc81a90092dd60ce402881ed0522356c6ee8c5523fa377462a88ff2ebe23e4482829106ea32946488aaf11de4bfc5908f912dde028461e96c7206a402447888fb10b224043538d5b028604f409f8fad23623c041098ccf0c3e0f5c3ca94a7274645cca758e7505da44e4813911aa3fb4d7495d94852a5a07640cd8ccf23fa0d5c7d68fa52856533414393011bd6090c05d91a4a3fb30f4baf8bb5155e23bc97f8b211f2223e40508b7116f623fc48282912d8e57446238c5d194a32447cb96ef1c424d849eb943320fe5d349308b872dd640d488a88fb214a34dc86e91fd297e410c64c8cad253e5424790926b276a3e849c092391aa6573c8908d2129a632e4a6494bd299e5724afd93aea97b30f447d9499193232b494f95091e4249ac9da8fa1270248e46a9912129a63dac65d94c9297a48726eec8ef120a5d7c47c80a111fe40d480496eb06720a440f68ddd26ba4aeca4281d91c0a0d5c7d290069c0b5d7c4778ddd11fe4d741ba92ff11e223ec42c96711201401ea1594cd050e09348035671817a59c26eec9010f4a23fcbaf88f9120a0a44b63837511de028481a90090672014497f88f111f62164353813d027e3eb48d8915129c237749d08213043e4fb412394651c0a563c6ec90c92002038c0458ec120925c8c78c810d23ee3bdc7b88f090502466497d875d1f921b943f495e4a06b0dd447c88f71f7a4e141349034a0135d7c47c88ef120223ec80492ff11e223f43d288ff0d4e1c9494281ed10b20dd486190092ebe23e447780a1120223ecab78d2125fe23c447e90f9166e1a9c789885903da050c422973f10de594c6528c9111f630f4baf8bb5155e23bc97f8b211f2223e45b88b7b11fe0dd4482813d027e3eb49c295d1188e5b2464c8b87222a572cb778e2126c24f5c9db8f97286641fc8528d371ab64984656929f24ce49ac7be95cf1aa648dcb038d29199e5c4a861d35d290a0d84b38c0b92ce2430ab29c8f12ca2594cba4859325d9533e47f8375299e51bca1e556fabc64f04ab75009aebe2ed455788ef25fe2c847c896ef1c4223e45b8936127ae32449db8f97187a50cc83f88f111f621645bd89050522429469b88ff1ab65b1c65288f7170e57449309115188e)) (q (ReplayFast.packedGroup 6 0x59ecad45035a06a24043d488fb08b650e2bb1d22f2ec555fe65d932aa5d323ec35092e8af47573ca6997a2a31f48fc8c7579f9aa632b491f94d31f4234a4bcf50759a6e2414652974f265654247908c99195a41d2a8dc86f2a354aeeae78ded2f314606480846b2301481695182912409551e39a95469c1b21643538e0ca06b40d4baf88f9257623bc02881ed0142240438688fb0d4e55fcbaf88ef25fe23c4910890111f61a9c47c88590282050c7a6557faafe3f9a8eec8a30fa655948ee5221aebe23bc97f88f111f6216495d8905067223e49108051206a07b40509559072e0e3c48096932d2a1a9c90a94cd1c0e038c07296092ebe23e4aac838f120a4aec1c988ef014240d447d9693242a533489f92ff12020ce495190bb2c4e23dab04d3d91eba5824b878f6f043a58f48bf91c11c7a240cb9b82912c6d556681a975f11de23ec47c92bb00a207b405089010d4e1c34aac88fb2ebe4aec48086a711de4bfc478885911f24f6405096271f795566abf8fe69f7b241447c88f71f7a0654aac9596a2a30dd47d69150a57723f448090350e1a53128f3c5e323cd41d691394d31a3e44848529798af2f4ed4a699796a06b5d7c47792ff11e223e40f680a1206a3f3c0a083971fce4c9c83a819d11ee240495d836106a259c419880512dd244cc94688c92782240c47d95d928e6429cb8787252efe4a1479c8e2d1f4e482ca6a90fd21923c947f290af1c054a36baf88f9206a0e5c47780a1257607b4b388901028241d447b928d2782240ab38c8ef206a5d7c47c80a103da0e5c99388fb25fe0504478890111fa3f9c95d836106a22164b385429ae2634a295dd0352ebe23e447780a111fe07b47e78397264e0674480814120ea23dc7f3952d25764bfc47894291f2e0cc4028913311a654dc48188fb06ea0a5cbbc92c110b2537c91094b71ca23954781930f28e6429cb8792ef26da1654bbf92190a6a062ca44818f031a4a148518f831e723d2416c942f217e379c84954b7a8525d7c47c9035028223bc0f680a1072e41d447b88ff1f9e3f9c993819d1f2e234c8998051296e24049f6906f0e5209a482780b329aa51ac86486792c2941bebaf88f91f2e488447792ff11e250a481a814103da02841cb907511ee0cc4993819d1f9e44cc47f8fe72a6e240ca6f88fb10b20a5c960837511a60144a5b890127da0764a9692bb20de5cdc8ec829711ee234c47c83971c3a19e433f929325f659848fb8efb29a147668ec8e991eae3cbc47f88ef0142448c1e7904f2912084c9e1946a9e5f3cbc97d948ea127424c132548fa91e3be274cc83d10724752910c8ef01420a1c07394ccaa6f23ec81a975f11f20e5c0a08f9711de4bfc478885501424c9c0f68051285224049f68fe720ea23dc46988f109e223bca5b952d2a6e1c9c21b91f724424c3c97790a6a44317943df88d311de028497d92970cf24884a7c91ab2e4154de8b48ec52a6d3e5e47d94291f2e240c47e8681206a5d7c47c88ef014223fc0f68397264e24043d2814120ea23dc46996fb2ef20dd47f392ff11e2537c43488591d3239acb9a872329123b1477d8e5d1d623cdc98d82130866375ca324f97a85240d47cb88eeaa6f217ca9594fb079e3ada7cbc8fd2ebe23e405081ed072e24040a0907511ee5bec7f392ff11e2537c47d885511fa21a434091691d6e3b1472e952aa85340d448282a31a6e3244557975f11de4bfc5908f912dde388447c8141072e50a405093271f523e5ca4d953720fe07b483a88f7222a23fc7e7819d12022e1c7f38b7111e22ed4b64975f11de4bfc81a88f901420e5c99381ed1f9e067448296590282240447d86a72266014447888550656502c29a85290a5e5c3ca44977f2925502ebaf88ef25fe23ec47884f128155b264818d21214a329466788fb187a5d34623926129b249acb6491332dd64b0499e932b2a12573c6a9923f1e224e0481d96071a52534c6568c99016e02ec72594a70f2a47c4a66976925064f74a8856c991e223ec42c8905214a34dc6488b21155e5b2464c8cad253e5424ae78d53247e3c449c0903b2c0e34a4a699713197232ecae5877b0eea466aa88cfad2a21596647d975f11de4bfc47e903511f202840f683971202050483a88f72cb23f9a81ad0352cce2404b9990351206599cbaf890111f2050cb5588faae6723ecbaf88ef25fe23c448188550f7e23e4050959b11fa07b4b998fe6a523548c98a5667acce241408a975f11de4bfc47890351206215447c81ed01424a447f38dfb00a25b9c19c81730a524cda6fdd75f11de4bfc94888f9014224040f68fe711e240d448188fd0d621e946fd85350a5e5224a4953378afa4cda6fdc8552a5637ec3e683cb2d514a46b3388ef11fe390cbaf88f925fe23c481a890310aa13c40a1813d027e50b49488f0111fa37ec3e6965d28195cce353975f11de4bfc47c80a1016e5ccc90a94ccaccf5d7c47792ff11f202840f688f1206a240c42a84f12cce23ecbaf88ef25fe23dc47890351206215427889010d4e529c3ca949d2a823b12b33cfe70286502c47d565991e221542788e4b294e527429a92fcae67392ca4995c72911489e6528d37195a4a7ca8495cf24de5c44bc7503591f623bc81a975f25fe23c448092272e661a9cb2c87252ebe23bc47c81ed01423f9c47e80512afd5cce3e9975f11f2) (ReplayFast.packedGroup 6 0x2abc914511f91f61a9c42c911eac7723f4703963aace759cc947964f021a574ca09918aac7758ec77b515b91f255849ec953ca62b436c48054c1994a3484481930729814d2e690926129b234d49a5550d988e317469a8d212e9e410ca6c8ddf2ee259ec9235135988e32648139134a2c724043d490baa69732649a5500591f61a948025103a9b2440a766cd491a963b349ac82ff01de458aa1cc9010d4e50e4706949308c21c8c76254c1a6564d64a604f919f222dec54c8b912b5a5434a0e9164a3f353649234e299a424984a6c8d35195a4a7ca8495cf24de2abc47797451c5243ac8fc57459a42240c9ac9307224944be62a8c3d188e317459b88fb11fa2a647ee912f2e8952e665c8cbb2d6a4c1c1418e17067e52e298cce8302a25b644254fb992024c9c3539454ad2349a49275087a10e5a42ba7cd35120a3484481974f1f7140764778df72039479648086a72de63ba638c9560a48f3484481974f188e4cac62e95092f0a573c694926f29a64ed46568f1119324e0482192391bbe491a83dd0d122514b76482886b12021a9c3ca95432d5a118c23090d125b9391661e8c4718ba5d12723c9011c8e3914231907aa69732b49a593411dd146b69418f3f0e6e46b27eac4631fa946268c49124a3a347448f2518da31a4c6477b565f9a6a348492a9261261653649a55745ae8a52628cac24b048e454aac6c9010e3220ecafb94051e855d168219745243d463647780ed1d555e3678c912a9fab11847ea525791f60f5c2939256ab231184ac8534b9a6a241465c94c922224d2cbc6531da16a4c7287ac5290c3a15dc87a5119a23246328b1c0f112214f8659a88f3153223c4591923527c1577e74195deae1b2a64b865357997232eca6493b50efa4d5c7d053f7a7ee5c7a8fac9010e1a5312bcacd292f0e4ff4bc793b51a6e3e846f69794a577241469a92baa7c34ebc9f091f4a20734a4a8497849fc73f8c8924e699cd23c329e3d0eb243d495e2919718a05756a48c751f595324ebc9a4922923ea396485a5645a1d65d94b3d55239aa637b4b8853fda8ea49bc6f68d36a2cb42d4914562d8fd258b285bd0a5216d492e4808725298946ee95591baa51b10dca564f5f911a5582874d24121d1568648387252b41460e48388cb230540d681a8900a83f59b4a0f5035a06a241c7af89030f922284baf88f9251a079c92581d5025645942d685a927fa43b4a9180a12c893d7e7af928d2ebe23e4815956d11f6240481a90db120d40ae4808f5f249623ec353928d2ebe23e40959035120e40ac95187d30fc21f8c48281150672495c9e3928f23da23ba815c90111f65d7c47c9035120e40ac050952f28fe23ba815c9011ebe492cbaf88f9251a079c0ea812b206a241c9fe902b201e06440c9915503ce04ac48281150672440c3928ec122c656348ca8293043a597a7afc90111fa40d44838725298945ee7c295e6a3071c448ac528da06a241c94688fb12021a9c3929560a51b40d447b96e912015db60bb81ed2ed9492e925903522aa2402925d24b206a241c48188a1251a4a8c8b29035120e460c2d685a92a4624028c1d18311e2492c4818855251a4a8cbaf88f927b2241408a81e7206a241c45084f122f63d7c19c916527da16742d69315290a3924395831129b656748ad93432cca553caf4821d2d2d4c5695193ed0b5a52141889314a307492c81a89071206228494692a311ee16748b2524b920a4a344b78293051e3d7c19c92a311e240d4baf88f91202492c0f381152dd23e7ca989195043a23ec42c86a72de64f649cd966526a6553cb4b9182a497240494692a3206a5ba447b4f5f91fa240435890351ebe241a946d035251a4554480528da06a241c946872512014a36482928d206a241c48188a111e213c43e4885524965d7c47c959d252a54e4a9893ed0b5a16a447b81e7022a460caa789012a464f4ca468e1b0a5241c42ae88fb22f20f3c9e65091ac425dd2b74c90711963e7e7cf8906a51b40d448389010e4a23ec3539561120223ec35388f110b24a3481a9155120a5ba419c89070e4a492cbaf88f92b3a54c446588c31176424470e821f21c214a4a2895670ace15747fb8fb7278e4824a25878d0d9e3f648634fb7920a52ac19c92572ebe23e40f39035120e23bc05080511f6e450c7aa50e1920a04540f3833927365994870528da06a2404483872511ee232cb13959cadd340d448089070e4a531447e54b188c652c2739ccb9197653241408775287a39cab38ce29260d5abe42c95bb1eb93e7e392959ca497492c47d5155920e1c943e99154a61b536464c926b208648ec6ef97711e2259ec986524b920240d4483872511e25d7c47c81430d4e0504ab096f0a78f4f1c925523da47a3c42739ce731f3d3c6e48189012c3219ac4298f1a9dd35424ae7978fa4be534ca6c8d2924de34f46aa978eaf2351d469493b52f0e5e42acacf052b2a3ba494796aea24b573c6a9923924be534ca6c8d291f1a34f48925737ae6e57228a5c7a9229556d6ada88f6ab2f418493b5263a4c624127decd2124be3df49339792ae6f48bc9d74f4f9e9e3e6a71ecd5b247158f6ab29616a177116ca1c513fa04e4da2943c46d250d582639287292605493665c94c924995566ae49498a31f40ec8c74f4d879e54aa963d133258d4886ae7979ea5ff4f1c89855a9a8e2))) (q (q (ReplayFast.packedGroup 6 0x47b4a4992152929465e47c88ef03d22abc6908903176a356c6488c3d11f649044798b371c12598c885805126e204ac7a789051a6a2dc46528e2126c243449248b7b27ae5b64a198b2320fe48d4b108c472e9a547c8cb926d298e4d6290dc90111f61e5435396ad08c2118c8b188ef2d4a333c8098d2128262ed447c8d5b192223d461e8a99248223dc5c3911524623e6490d9413176a30f45c38a99248223d447b911524623e6448088fb0f2a1a9cb56846108c6458c55788ef2d4a333c47f901312060dd46908d5b19225a0481492dd052242946f18ca520f634dcb388b3521d23884b9793d7286641fcb988b230c3e0f5c42c8e5b203e540ca908c55250642d4adf94eb2aae48bc77782ed2ba244d49985029ad02504c5da8c3d170e2a6492088f511ee44549188f9911f6458c55788ef2d4a333c48088ff202623e46ad8c9111e62cdc88581ed26e204ac7a7902916e23884b97839316f64f5cae89433188e5d3483f9445120a3834bc2521b91e22c847259627223e3e6cb5494892d625abcaa68e212e5e3154a498f1f11e654d49eb95bf242a01440f68e171fbe50cca668e0720fe37fc793963b27f634d4a8f94d929815cc66488c3d170e2a6492088f7222a48c47cc90e91c425cbc9eb943320fe2cd469b8d2111f648d4b9895d1188e5d34a8f933129b23264bc9961d2a124cac65c8cbb299259143bd9099243559c647f890306ea2ed447a910b2dae2dc45918d37192230f45c38a99248223dc88a92311f3249a4b0593d7286641fc69088fb1f362decae88c472e9a547c99894d919325e4cb0e95092ce25722b6bc15b02ba5b5ca815671a6565914914544591e604ac47781ed00a23dbc0a89444ad03504c5da8c3d170e2a6492088f511ee44549188f99120223ec3ca86a72d5a11842319163155e5a9466788ff2026240c1ba8d211ab63244ae9968125ba14a429c8f85052242946f18b232d5252246528f9b18aa524c710972f27ae50cc83f96712b7e485447c8ca511ee23bc6908bb5192201440f6855f0ac20ce4ac78e0716e243249128b7b27de377cae888d30e924fec69b8cbb2a3e47e2b38cb35246a5cc4ae88c472e9a3174a8f94d92ce2315461e8c4718ba2a649208f9b1c425cbc9eb974d1a4223ec41990d11d8634dcbc992cf2662542464c932b2ed63f72b38d5df1bf259c44698f290cfe46ac94195a4ace3348454c8d372f264cc4a848c99265659c47ee5681aba6504c5da8c3d170e2a6492088f511ee44549188f99120223ec3ca86a72d5a11842319163155e23bcb528ccf11fe404c47c8d5b192223cc59b910b00a207b49b88f4f16e23884b978b7b27ae5744a198c472e9a41fcb4088ef11e607b402895d312023a948689489120a524c19c8de3242a578ab40d6d92f0b2c8cbc256d982a65b64aa65785992230f447d8a99246a5e149d79680a88b07440eb88ef11e607b4028890306ea0ce46f18f6f2d8a053470382872d3d578e70396c4a0ab3be420f9054ade3548485a56b191e2392c42c96b0a02723d447d90130f92228448091632de21a9c9e095e30e4a5b2c47788f120f223dc7239663120a51147518eb6a02723ec429901312021e5435396ad1086118c2308e9ea02723ec429901311e614fc48087950d4e4a7cb56501391f6214ca098bb511f2356c64888f5187a2a6492081432026240466791630f2a1a9c4778aaf2d5a0144652846308c23a7ca6d8ff9166e511cb878f4f120a34d4710959b22d23adc9278c551d8a392c7cc8b2326e2445c91a8b71260e50649b096211c8a4f5c623974d193250ccadf971f2a3e4cac65695091e424832809d41311f2050c47a88fb11ee404c8b188faa02724043ca86a7294e5ab42318e9f202623c472595412521404e6489413176a30f45c38a99248223d447b911524623e644778901294e23ec35388530f2a5ab423194db166e3d3c710972f27ae50cc83f88f903da014474f8ff91e963c64b8796a52026387c7ef90291c82333c6ad88ff26e2054c88094b9263205ec0a68b7116462dec91a95d1275e311cba695c92a3e526464c8fd32a123c8493888ff1fa6547c66795091e42504c47c88ef2e1e23ec48086a710a6212cb528d5b23163d2c66789011ab60dd41488ca5195a483469b974b2b360b2c80582bd0e525d6ca4992152c75462e68f918b241a5e448d78d4aa4e3241469a92711dbe483462a90272b2d462e6528caca8275d5447d567380a2240c1ba83391bc60a446f99672a32f32946908903187a23eca6c94c124da43ac9accc99243e5872bc2d51f1a423f4c933890319222a64a8497851a5259fc73b94c72c8a43ac9ac9791194a32b2a57c86921a20b1ca579196ac9f49dc906d4d3224249bc9da8f11270248e46a99523216e347a94fc46129b559fe93b967e9fa73f4c94f551f994a4982bc8d25f29a65364bc85189aa1246227bdd24d1ef64c2a926cc3d11f65d34926930aab7723ec3ce87cb0f9a3bd4add951ead4323bca078aad15322decb50920ca59323bc3d492c8af2f542492f8f2124d65e5a6f6c9051a6a37b49bd56f18f9223ec1eb89010f2a5bc435390d720f23b12bc7d0d71de94596821934aae132a64556970d2e115c4e62e8fe3aa12410c7f15559aab23262a0ed41d2e255c765908a992e3a45929abcd35120a348448195092b9e49bc9ab978ea51f) (ReplayFast.packedGroup 6 0x240439294a729ce391c945578d920223ec35388f52db2504c47c88fb2f1a240c8ed88ef072e240447f91050e523ee4134826b28424534a968297221255c43ca91b72a7a118c83b88f71202529ca989627254e2414aa190d110d657cc7c28e88ac4f23dc48094a711f61e54478962707ae14a4a2895212a06216497990c726ca3afc2ac84331d2e5702953c32912060c74953823b226644ac70a82c5207d5e3647d89010d4e23ec47a88ff28265b64ab8978d2dfe23e41cb93ef026e24047d190771202118423188f711f61e54429958b1d3e541ca4496d50cc24a6c86b949322e21d543a387571d764c129f7c8fb12021e54b56578d91f25bfc09b839711ee24043ca9105052e1a9c18e872904d209ac884958b236e524ca9e953108c6118483b8e9f2e5a541c482929b27c61d5c11d978d27dd476e47d89010d4e23ec480879508b65ab2714c8f11d8a53f2ab8c8fb28265b6447c839711e6458cb529570adb35d5447d56b1a9b2326495d8fc19fa654229ddd3bb1f813a1e47b841f0bca3a1a90dc52929f95bfeb7f88f0a2e723ec47883d70c3e45cc86b8ec4a073106481c4f5f92021a9c7af501383da0ce48759224a827504c47c88ff11ea23ec809890306ea24048b196a50f2a1a9c47796ad08c6118490d924b0e4a450c7a196b1120223ec3ca86a72d5a1184231921b1e86458c47791432d4a23fc809890306ea504c47c88f52db207a4b0f835b06aa38a47ae95df23b623d447d921b21962404353872529265b643ca96ad08c2118c7a18e291eba213c86090131206577cb7996a522c623bca09961f06ba23e41c9838f06aa0d6c0f4924b18aa450c66788ff06ea34846ad8a991bc637e4bbe91ed194a469c71195e722f6574c7808e4d2422501c7799283009a3a5494c9581059245fa711cf431a42240c47c8d5b11fe23ec69b94072ba6449ca9a94a51e024e84ab28e231de9476e48292dd118e579c435917b1c22574c726867f201e4a0c36891db23aa54b474a92b309f6517c0238f7f1ea95ac647896b10c3e0f5c42c96f3223e540ca9093452a9a3c7c4798ebf2a6a01440f694cd22b6385c7a58fdf1c0e3dfc1ae8f191bfe4e1c77b963b22fe40347178fcb235a39bc77c51a791de01f48d38f451c313f8eb4c902726563f8aa03cc91176a30f49208b231f3638849278f99155e48ccaeb93d7286641fc85288f911de07a447f88fb201e2dc40e894072b5a311cba68c5d1e7a32647e98cad2a12449465c8cbb2d6a4c1c14193011bea37dc88c8910a3db04ac8f64e29a43623ecb52916311de504cb6c961f06b623e40f489010d4e1c94a49924b18aa1e54b56846108c63d0c8a188f521962abc66788ff2026240c1ba8bb51ab6324461e8a99248223cc59b8e092cc6442c02893710256563c7a789051a6a5b5c7038b71194a388446392af16463c9c9b0924916f6430491a925927ae588483f974d1c8a32647e98e29195a54245c4974502ee5c52b6cc90111f61a9c90d872529261e9c3d1924b18aa1e54b56846108c63d0c47a90cb22c62abc66790131a42240ca098bb51ab6324461e8a99248223dc5c391150b3a232ca73923111363e64b6c8f5d2de64b744278b23214a4cbc8668dfd1f3652b431592331c425cbc219874b205a50448af95d12ac6329465d8d3728665c4ab6cd413176a30f45c38a99248223d447b911524623e6490d89010e4a23ec3ca86a72d5a11842318f4329ce226c465859d29261e9c3d1916311de450c92590cb155e5a9466790131a42240c47c8d5b192223fc4798b37221601440f6937102565334ac78f4f03ae381cb6c92d916e24324710972f2ce62c8c1c98b7b27ae241469a8ecd2ba250cc957974d225e41fc9978dfd193247dc8f7934d1fa63c6419392772a12419c8569124ae27311cba6932b20fe5c4a90dc90111f61e5435396ad08c2118c8b188ef2d4a333c8099413176a23e46ad8c9111ea30f454c9241243607a4ac9921b120223ec3ca86a72d5a11842319163155e5a9466790131a42504c5da8d5b192223d461e8a992482465cba78b3521d238849278f9923c2504c5da8c3d15324904ba790e91c42493c7cc8b352026333c47d91632d4a240435387952d5a118c230921b232e23e4477961f07260e3c0f48aaf11fe240c1ba8d211ab632449818291214a378cb04826904d65a8c6529493294a5b8462a9215201e01347aa8e0716e20744b6b943d26c22dec59193d7246a50ccadf962120fe4fe499890d12bbe5a240789301294659e4a2e53319a6e596c9988e451931478648292dd21a221ac95794a328a65a7433f8b89283e393c3918b2316e2215c8f093e127ae5aa4a4993d121821b24ae4943318aa3e44635954b20c241fcba68c992cfe547c7e99102ab2723c45908e4b0c3e0f5c42c95032a423e6cb5494891dea3b0c7108c5529265ac4b57884b249e485478f88f3166e54d47cc94cd2b1e5b9c02892351c2e3f7c7bf807b2b2632948be8df52c66507c83f93072e764f5c92e950cae9f2a64a099013199e23ec8b196a512021a9c3ca96ad08c6118490d9197155e2ed447c8d5b192223fc61e924102562dc465292692d223e648f6890525ba4344a51945317123d74727872328ba4f4459196a90d923e447cd8c5518d6311c9b08c5d24b24f5c821907f2e9d47b64778901120604546f196090672)) (q (ReplayFast.packedGroup 6 0x53d46ad8aaf2222109461e8a992482459c5918f9b1c42493c7cc963906964194bb8976524b248cc83f95d724ba4f5ca6c95bf2659419661e8a9924823e6c710924f1f321c3447d879d084a55ec64786a725b6241414888ef2cc6596c69094f51ab6444497d906511525e4c4778de9204e50c48c690f30c3618ac8f55793a4b241fc92e94d92f26542499593fb2b7e4f5c5b89360a0cb1c343ce84252af64bec8e19065211240543b58e950cbe43cc27c82ef1dea13848d45639991e24141488d21222230f447d96392ea23bb41b893d7238650ccadf876b20fe3c2cbcd56d19c225b4482990c107a6213c38392e6ada33c9c5c48d2118aa2ed492092311f3245f483f925d29b25e4ca84932b27f656fc9eb96d116e249a2996d32d2f2553fe47d879d084a214ca8792d12b76536c7df87470e92598ca7f8eaf2d754b6e47d879d120622bc335885325a256ecab592daacdf549c47796a52c3d495e47d88f107ae5c6492b966ea58723dc47a92c311f6504c7af94e8a58723ecbaa890111f6504c3ce92c30d4e5ab2961c8f51202504c23184612382504c48088fb11ea23dc961958f0e1a23e41cb953308b623bc99388f308c2118c96c94f52c3241dc8fa964111f623d447b89030f4e1e8c47c839708b623bc09b914d03ae54cc66792d903e241dc5b88e3329961a9c18e870d22224c9c4798aaf08c2118c5da82971a421e7421293e5194a08ec9ed8e0127ee4134b1195f31dfe53b48a891c8a7ef2e1c54c924111ea23dc88a9231187a3e648748e212e5e4f5ca198c552b7e2decae893f724ba53648528d3724d6311c62e8b3511e623eca8192b516464f849008fdd2b920df492a94bf26564184a848c9b24415906482954310d64344af98f852d1d4f6e48188f72506199432f8ef52be613fc88393db265e590497d82ef109e219c7875479826e0c74a3c9602ab1f240447d94130f3a1a9cac784652d59563e47d94132b1e2404353879d2d59563ea09890111f61a9cafb8ccf170e2a6492088f511ee44549188c3d176a3e64a7a8d5b25863484a99845b08c62abc8e0911123ea5a4c62a92150f461e9cac7916725ba2c8c7cd8e212e5e4f5ca1995bf2036555cadf88ef176a23e402881ed0256381c5b88b7b2ba24fdc6238c5d067223bc02895bf1a4234dc652925d29b25e4c9239509191e4cac6f192552aea4892aabcb35246a555cae88c4727ee3174652925d29b25e4ca8491852655563e47788f911ee23ccac7805103da442c8648e071dc623cc09581ed00a2240c14883391ede5b140a8814d1c553b8e48288d321a2588c7719476a30b49547eed0432ede3f7280dd04d1f0a41ea771d2af265d3f7654c8fdd208637a47ad516791f61a9c3ce84250c3e0f5c88f916710b25b742948e6f1dc23b8cb8c901b1cb63d7497d8ea709c621c477c85cd098253da8e0c8fb11e2392c1eb88592e31426672d90b4aaaf2a64874955728322b1456194c7098a4262961c8f7120223eca09879d11ea1a9cb5688fb0cd61e7435392c311e2214c8e092d1218a437c45784252a66119422d8461090611e447795bb230a420caa284ef1d9e496aa09c8f511f623fca0989012ae244dc75a963d282644dc75a957111f6240447a907d268e5bfc09b91bf251558f6481829706ea1c94b958e4711de58f4a99846508c246fc99288f92c3e59540a4814b11e623c47d6861f07ae3c4c7ba93852a6224147ea90e5212e3bd479494930cfe4a0ca3191d125ca53aab1ec9010f2a1a9cb56528b92021e5435396aca0fb3ad448088f320fa54cc2329324a0fb23cc19889010f2a41f4baa88f903ce050448087252516391cb1e8ff4a26f55c4480941311fe23ec89b96d9120656f4134826b2d7211948df942111f15ae648087950d4e5ab2b6cd1372ae2240447d88f52db25bfca0996b911f204dc8df87952d5a1a9c47d56b991fe504cab891372db223ec47a96b9120a3ffc48084650c261e5482297070b461064393903922924de4a7995b322621b043ac87570e964a5c8eb91471df2442443584fb26bd44deb6c88fb1202504c47a839711f2119489b85a10b465c1ab6cd57111f62404a0988f30d4e24043ca90452d5a23e4a998397264955c647d89010d4e23d447d89010f2a55c4b6c88f928264ee409b88f107ae187c47b978d0b3a0e5c8ed890311fe052c0a48fad1eea54c4743963f91f623c41eb95212c7d4ee647a88f72db255c49dc88f11202504c47c83972f1a187c83c8fa320ee118c4659626a0f323ec83c89010f2a41f471453b991f65e3483c88ff23b6240c1ba9413052e348447b88f50b3a55c45c38a99248244549188c3d2db22ed47cc88f9072e24043ca8ccf19223d7c9dc953308b63e8c85c88ef155e41dc0f696d716e22cd487493e1164649a45bd972f2b92457cae89433188e5d3483f94992a3e3264a6c8fd32a12568c47d978d23b6240cb6c8f5f11ea432c47f837528260a5c69088f70b3a55c45da9115170e24043ca8ccf192230f454c90a51e565df465294750e4a4164465902d195a524c62a92e1204e5a64a6987a30f4e4184694921d2f0e4dfc93d927f1a9e40ec7e38f1124fa4fac69b8b49169657b4282886b0b0a421aad1c9052b464234464850510d620dc7188f84a77323ec48087952d5939b647d83d31cda4ee28edc8fb11ea23dcbc6928b9142) (q (ReplayFast.packedGroup 6 0x23bc483846108c61c94a1b89050d4e450c3ca905903d254cc7f48f430626455c9d98f9f203a408ca988e111ded57ae7cf8795120e1094af5971726b54f667469413120223ec9ec8f3b11e2187c48388fb21b64554a7e950f11dd3cee48390db22aa3cec47753d991f2116c231846111de4f6448387252cc65d5a9ecc8f11d1723cc02889070d4e45547a18859120a3a2c9ec9446aeaf50dc4824e8da826240447b8e8d11f53fa64838f432dd13a3648394a70e4a56847238f42a767241c47f93b30cbe57aaac6c9072b1a3fc2ba0c8fb0d4e1e5430f83d70a522164a9097411cb6118c74657418f2a187c1eb96f320723d0a82ac8fb08b638d43ca86a720a94c36652930ca0d7241caf385390a7e41aa986cc91188e5d3462e951f261a5d02b8bc65f0e9a5c5a7e5c8f110b20f5c75493a31f9639247f4545ba826241c48187c92826240447d890322af241c39288a122ae391cace85a90b5a559484b945b0eaa524aaafc8f92a66116caaf55c7883e12dc97c543b9daa3a327e0cfa1275e4e04ae492392932354c64c8fc12b9d3a367468e9da56e3be27c5cf8b12015a7e90c969e9f1f3e3c48256b1aa3e5ac282ac8fb07ae187ca9090549f6b30f447d88ff191e57f4888974d1a424c2ab96c8fb12021e54834845b0e4638a2a7cc90511a623ec33394f9218a140cb964eb7ab163ada96dc70d25b53f1647f829107063f147da51cf83ae473a75bc8531d6e14fc74e541391f6504c47e943b12021e5434f90249f0f23dc21985e5295950ee47d941311fa50eca0988fd11ea23ec7c389010d3e1e94ae394931c9652228e0c8f10c3e23ec1eb879520721094b0791c09f0f3e1c47c941311fa23ecbab83970d4224043d294930e1a1ca4b53575791ea504c47e8f872eae2ed447c88fb1ab61a844808ccf212a1e544778aaf23ea5a94a62965d0f4a23fc39487232b8e0dd477a8ca52492407c4398f8529422c8c8ce95f524062414a8090a51bc659c4b98524991f6504c7c3890111fa47d43d28ca51922333c6ad88f52eae34845da90ef18a62a6492088f3166e4dc47a78b711c422dec9b0924927ae49649db907f287223ecb52941311fa1a8484a88ef11e6442c47c81ed02563e1c48094c52cba47d447f87a52b8e32941ba8729155e1e546678d5b11ea5d5c14890a52606480cb3882d7295e1a040a691a2a873241469a943924da2c8c64c923521215d5e47c88fb2eae0e5c3508e65220a2404394905e9ccb57f447d575791f64df43508853120a240484a879511de57f43d296ad2d4a5314b2e95c72c121c8ca6d94892eae23dc73288f309ce4204885952d1ee63c743f9847d21bd3e1e47a88fb120624043ca8f87282623f447d89010d3e1e548318aaf11de240ca898ccf1a3e2ed447c90ef18a623d454c92412be20e5c6ad937d10a6241469b8e9b03d257dc64887a52d5a5a94a62965d2b8e1c8cbab94db29123a7c7628e652ba623cc59b976d09ce4ac49f38b231f3a3f9c9b8967b10de48d4710952d16e250648ef93612492588445388ab27ae4964bba8ff31bfa41fc64c951f243e3f4ca6c91d32a12593a7c3c8f10c3e0f5c81c9172abef23ec481885312021a7c3ca866b2bee3e1c7d595bb1e361b849f3576d82565db274dc8f92be20e5ca0988fd11ea240447d869f2d46240c429879520c623bca8988f721021e94b5694a72d4a5314a9395c72eae23cca448e9f1d363a8c750910b27ce441ca96886f1e3a477c79f847d083e3bb445388ab22d6437c971905d0fd63af492955f1a82623f447d89010d3e1e5483188ef2be2587ca9996acabe3504c47d88fd11ea23dc48189010d3e1e5483188ef11f25a94af89527ab16529cad792fca6fb1a849be4fb38cd622bc27384ef1f663be2a09c8fb2eaa23eca09879d11ea1094a9388f10c3e2404ac8960f2381543e4828f1f2dcd549ea0988f511f6549c3888e472a1e41348ee550f91f623d4a0984250f3a549c38888a31c8e23e4a8796f91ebe471c961972b11de24049ff84610d4e4dacb0f8eb529fe34846ad94e906aa07a47088b89069a416462a8aaf199e44445da8c3d153249044828d372cb6598c8528f2723ca2c8c7cd97032dea4f5c8be95bf29665df48f68de3194a3e4c59a943d2e76586c62394991f7641849959188a38f471ca1287491131543ea0988f52a4e228c38888fb0f3a1094481866b2a1e55ac480890311f64cfc3539440adcb23ec481866b0f92214cb7292daaa4f2ed447c92c3282623d461e88fb153249048888901199e549c38688ef155e07a4b3783971ab61a9c8fa96932d4a57dca028c55242a4b6ca7f8d2129ea413480d90d111e62cdc7049663268a4dc40288f4f1a6a2c8c6528e0716e238845bd92351e4e49249b0962122fa4f5c6238e452b7e5c7c92a925d24da536464d94c1278e4182a7ac8f528264b0c480870d2a4e23bc47c88fb2cde0e5c35396932bee5014a7f92db242a5a941c7839303d22414b2d829129ea0dd4981826b04de09a474a9505294a5b84a21900f009a0744703924301e247faa7ac8f52826240438688f911f64b0cb3783970d4e57dc96d89050706596ca9388ef2d265014a7f87a70f4648548fa8c552d4a53d46ad838f072607a46679111176a1e742128c3d1532323cabd8ca52da2323c96188ef120a598c69088f528261c3447d86a725b6) (ReplayFast.packedGroup 6 0x3d3ca4d974d2d223e64a19907f1ab64fb4a9992b728e24b7c652930b1a6e1efc76f91871db23be295dd10b02a62c8c91a93af2b92526464c8fd32a124aeab58c9052d62234c3df961d2b924ebc91a922f2de22c8c5628ac32eca395c9d684fd1dce3b7cad5916d099652044538ef11dca244a96fcccf1ab6234c69b8ca526154c568b188fa9de723bc8b188faa78b4f1447d52bb994a32b4a699794a1cf23ec353950310b223d430f83d7120a356c9ec93ed21ce4aec2318d1f28761fcc9d65795af2a4582a2bcbb524a2356c47a88fb120e515c7798b71262a24047c897411a42455448290a526c3324461e8a9924825a447cc926916463e6c9b093d7286641fc47a91551a6e23ec48390db155e333c9258e5518aa4b7c986531591f6241c47790db12013cee1638e949de7241c47c88f511f63bcc47883d70c3e3cec48093150f2a1c9481c88ef1c8e3a2a79dc8f511f6395447b4ef39de623ec47a8f3b12013bce47a88fb11ee395648086a71ca956566a48d4b2b2a530aaacd55919595bc654c9235245e5bc4591559586025652b24cb231d8a5922a2bc8f512064f649f6968aa4a3494447c975511f5494692893d928ae065447b819d11fe23d4779925128ae4f640ca88f7120223d447d8e4b11e2187ca53845b1c523924a274ef391de2404a53938f1e0250849ec819d0336240447a819511ee529c9c78f011de623ec3ca8e4b11e247c49418f49226651cc47888f50c3e4f644af89012ef623ec353879512060dd414b83d703360674899832927c60c6c9d08ef329ba013487b96612c7e14a4782979cacc323cc0f693d90336257cb3094dd28f643dc7f38f671c3e3cd2a39d54328e54e3e47a88fb1c9623c430f96291c514e8613493a09e9323d49ec819511ee4b4c480547391e6013c19894732e1e51ec05690f71e924e3c7b352d391f61e54a539172a4a3515c9ec819b033a44cc0ca88f712be23fc47a93ed11f604dc9288297063a4f9496392c12c0624144799535065e1414b09954311de2404a5386a725a63e147f58901226623ec42993229fd73fac41a968f2c1a56c470e90d925653fae0ca88f7120a584c4778901294e23ec3ca8297033606748998feb21a2118cb564feb832a23dcaa18f85120a1414b0695b11c3a43640cd819d11f63bcca6e8efb009a3bd49cf8feb1ff645ba928d25112014ace83b88ef1de65374026947b21ee4d4481792b303ae0564703903f050e3d8a86cc2692525494648188f527b2515c0ca819d11ee23eca53925121b20a8c80b89051df645a4a8350d9a8ae4f640ca819b033a44cc481925121b223d447b94a711f623fc429932391f61e54ac593231df60134056939f2f1d4c8e7d68ef31e024c8c8629506a1b323d447b94a727b24fb447d88ef087218e486c902d0d4e508cac58e7b2dab3a7cb6a525191ea4f64a2b819511ee529c48181370336067489988fb11e60cc4429925125460a8c1569017120a53e477d804f22d2234c77a977329f623bc0f694dd28f6429c0a7910b10723cca928c8ff28ae32946488c3d153249049ec8b712d2223d40ca92692c1649444798b371e9e3ea4a19907f12be066c0ce9133026e23ec481833110a64dc43ca8d1f11ee44545c394d7208e4f047c9970f222e07b40289307214e49740bd815502a25acc0ab947b258a3eb47798c472e9a47149958ef724ce3c14a63922322c623ea911caaf2446526464c8cad1efa376c76f8ed10f7e461c74e4ddb9a3e240c4828d371bb6573c667928324de5c44967902a9f2723bc8b188fa9da354cc232910aa18b4a0c86253c58cce4f14b34577391ee23d49ec93ed11f6116c71a84392ee5439e47a88fb07ae187c873903929c9515e47d890712021c94a2b8ed127b23e4c48093ed1ffa41b44825457a8ae23e27fec8fb11e20f5c480879511ea187c81c890710b23ff482584eb09c6425ca1d84631e253ff64798ffd262a51627c9d3d91da224047c988fb11fe23d49f6901d037e0e441ca906d1e55407676893d90322064c89989011f264fb49f2906d12093cae483972b11de24043ca90590322064c899895b0e4a4fb448294b506520a3c353968b2ac2450c795959d203a3bdc7558ec91c0e03ac02693011dae4d4a9f2c31d051e4f92768c8f511ee23ec48086a71cab240448387252ac25ba27c9c8f527b2240c9f6968aa737256c9cd93529f231f24b65540f953223bc556940f24515c2659b88f311de503cb8456fda6e25bf2b58cc912d61507654c8cad28394f6647d975527b14b7e5c48a9916463e6c5bd8b9111ee23c4ad692df1f223e4c72a8ed0a83b534cb229699245e50729ecd3d911e9439e47d885f0cc2439a9ecc90111f61e549ec88fd0d3e504c8128906a36f1b24850521ba43623c29ecd3d92826241c480872511f61e5435391b6a7b3504c48093d908c611847468f1391f6241c4788f1307ae187c3ca86a71e864eac87a911f2c7e3e7c433841f20823b842464e8d9d1a23e4480846108c6504c483872528b623ecaaf9437120a595c18e94b5051e455ab2bd45b120211842319413120e1c9422d9437120a429469b8aaf27b22ed461e88fb153249046ad97410d4e432c7f48f431646595c5c48f5d1f3e3e6c690884f118622ecb8196f51bfa4f5c9198f9328662e4496f8c472dee5c7caf58ccf24963154986515788b6))))) (q (q (q (ReplayFast.packedGroup 6 0x4e7cb44c9032d123b047418e3f1d29556e6678903214a0a4447f83751a42494447d86a70f2a4f640ca88f71ab6324447a93ed187a432c39297412ab63d7ca739493258a31547ae95df11361e9c3d18c472e9a31744278df912264cbc315941121aa34dc7f14eb791ea4f6447c9457032a23dca538ef319222ed461e8a9924822dc4b488f9924d2582c9eb943320fe49446ad88ff27da23ec9e0958b2a4e3adcaa08c55258a311cba68c5d2a3e333c9138d1f2daa435427c85e3275a18ec31588ab114e1fb4a18925320861604b289074adab0dd461e8a9924824f645b896911f3223d40ca92692c164f5ca19907f11ee562caa092c52e9a547c47d88530d4e1e545c3819b27da5b5477d83cd08c614fc96b8fad1daa3be4a708f86adab333c47a958b2a822c8c47d952718aa4f04a5386a70f2a445454c95072daa522486b90b520d20f4c557913924524fa483a5227987a311c62e974d1a6e241465288fb1ef653646a48d4b26e6489c17d913eaa8323ec42986a70f2a23d41eb861f0a52550472d962928755a8647a93d9032a23dca5388fb0d4e1e5461e8a9924822dc4b488f9924d2582c9eb943320fe44545c388ef2d4242149ea863908b6436c3d495d118aa43548a592c9188e5d3482a93bb2272558c62e951f1646410ca078c992b923f4c83092771efa3c84b6a8e6922c15b56ac596d4a1334b1442c912d2a4323d49ec88fb15324b14a4d83d70c3e14a4a9090991e453bce6488bb5187a2a6492088f927b2515c5b896911f3223d40ca92692c164f5ca19907f11ee44545c3819b033a49446ad88fb11e62cdc7a7949b188e5d34a8f8ef3120207b402887950d4e529c667938f199e23fc47c93d928ae066c7798901176a23d40ca8a9924822dc4934960b27ae30f464888f3166e3d3ca4d974d188e5a447cc943320fe23dc88a8b8724a2356c47d9371262a3e3469096eb120a34d4a2a8e35155e32949a5961d2b924ebc917964521d65d9482d930aa71f23c459092d3271e187c88f95032a42348478087231d7e5cb4a6c94dd285a2abcb8e95c9293232647e9950928d62abc66788f303da2cdc54c97212b1223cc19c80512ab643f48a18df32c7556268b08ca52cfe32b4a698cb919765324b22877b2b1239daa35c90511a651acaca88f111f61e54353952111ea0f5c30f8f7f2c6634d4482972d155e540c9c78ec31642333c479805103da2cdc6ad8c3d1532556c7e590b12286553462a90b52ac637fc703953524f25c3cba25595994a4d2a71ac90108b623ec9ec88f511fe4944a2b8ef311f2066c4808f8d1ab632445da8c3d153249045b896911f320654934960b27ae50cc83f88f3166e3d3ca4d974d262a5bac482945511ee234c69a8ccf2a3e3484a6c9371025607b46239115170e4fb421c8e351e2e565482a926b16464ed491a8fc0a8ab23e40ca88f711a623cc09594a70d4e01440f693ed06be432c86d87251ebe5154723949322864abc88587a70f46454c703932f26324324a3b91ef23ee513477a95351e323afcad396beadd7348447c88f30256333c3ca805103da5c84bb696eb214a4c1cb6d86a711e623e486d872528aa5112b6dcca5261634dcb6d90dd04d21ca4a6e9069288b51148854f8da62a23cc9b888f90256333c47d88ff27b2515c77989010f2a01440f68c91176a30f454c924116e25a447cc88f5032a49a4b0593d7286641fc59b8f4f29365d34a8f8c4711ee44545c392511ab64fb442993c1216e3e344828d350f7e53e4b1788fb24a2214c47c93d928ae3bcc480819511ee23d47c689050f7e53e469a9315216e4f044799371199e1a9c3ca8c91176a30f454c924116e25a447cc92692c164f5ca19907f166e3d3ca4d974d2a3e311c88a8b871ab64fb4a9992b725f6329488b967b21cd58be885935103ae3294b1794b921cd58be47b8f0325f6445a873d32b2a125e5c79090e7195a2c8c64c92352c5d445e47b890511a623cc09581ed222e05dca9a90311e3247dc21994809f1b4c5485b88f511fe23e49ec94571de62404928819511ee4f041ba88f326e204ac66794a700a207b46488bb5187a2a649208b712d223e64934960b27ae50cc83f8b371e9e526cba6951f188e44545c38d5b2e425db419c8f6f260e05ec652932b2a123c847c688fb10a61a9c3ca88f708721ea4834872929c24f14bb94f8d955e3e34652932b216e23cc0f68b37187a2a6492093d916e25a447cc88f5032a49a4b0593d7286641fc47b9115170e066c0ce88fb015a53747d6953f1e025d2c69b9797195a3264b0e95c9275e592491a4f8da216054c5919235275e5724a4c8c99195a5e5ca698d371f1a3b7c9da8f471f424d34990531591e64dc4667925111f623e49ec945712021a9c3ca8c91176a30f454c924116e25a447cc88f5032a49a4b0593d7286641fc59b8f4f29365d3462388f7222a2e1c6ad93ed1206347c9e09315155e5ac492888f927b2515c0ca8c91176a30f454c924116e25a447cc88f524d2582c9eb943320fe23cc59b8f4f29365d3477989011206347c667951f29b223dc9e09371025601440f68c47222a2e1c6ad97212eda3dbc98392bb11e63bcc02888f903da04ac7b7817b2eda5c84983833911ea4f64a2b890124a2065447b8903278223ec4298d1f199e1a9c3ca8bb5153249045b892692c164f5c61e8c91166e) (ReplayFast.packedGroup 6 0x4ef45b892692c164f5c47d879d0d4e4b6c7a08aaf213230f462396f7170e44549188f9928665c7c9f6929d1a42066c4af95190e1a10944828d37214a45646ad94ef120a2ed447a8a99248223e49ec8ef311ee4ef45b892692c164f5c47d879d24a21a9c96d8f41155e426461e8c472dee2e1c88a92311f3250ccb8f88ef194a4fb494e95192222378ca8193e12b923eeca3388f912be066c48291591ab6429469b8d21199e4c2aa77cc8f29de5c6cb6e88f7294e109445188cb238653c4a58874b29595b76667930aaa07109447d879d0c3e540cb6e9546a7c34f84095805120253d063538f40ac0b228c4659604a59b116c966528fa5564a3a84cd3d9213223ea8acd13327c93fc67f889069cb70f5c30f88590a52396a928c8f91de623d49ec93ed11e649440ca890711461c448ac9531118e24149cd96630672045410f88ef23f63bf414996e4a4a349446ad8bb5187a2a6492088f3166e3d3c710924f1f324dc447c8ef311ea4f649f688fb11ee2e1cb97911527ae50cc90d949b12be311c5b896f72e3e240466786a72c224a7455794672b1a241495f8b23246a4ebcae494991f763294690911124be53644828a992cbe4cac6a48d4b26ae20b4415931cab1b23ec9ec93ed11ea3bcc92888f72436519c479961111de23e4480958d0d4e4a746909111199e2ed454c9241166e3d3c710972f27ae526c61e8c472dee493c7cc94332e3e2dc40cd895f222a2e1c6ad93712e424afc5919235275e5724a4c8fbb24be5baca6c8c8f19324d04a84916129a63294656572191e64944779961111de23e4095921b27b2257cb90958d214a23ec9f688f511ee519c48086a7253a34845579111199e2ed454c9241166e3d3c710972f27ae526c61e8c472dee493c7cc94332e3e2dc488a8b871ab64dc469b8ca526163ed47dd83752efa5cdaa33c90111463d7ca3352bf91ea23ec1eb92bf10b2537c8029628a53b109447d879d115e4a7496895149fe324047f886a71dd1486e47a8ef3277a23daac6c8f511ee3bcc96d8900a4a33bcc47a93d911f249440ca93ed2b1a2402928c8f711e60cc447c812b1de623d49ec93ed24a206740cd9133243623d477988f725b6240290dc31d2c054b6e47d86a7294e4b6a928c9071146460a779c8f51de64f6492881c124364fb429d91cd1201494677993d911f2257c483925111ea4fb4b45890311f6486c8358905214a34845da8d5b16e224048b1974126c223ba835c9070fa641aa90dc8fb2eaa3bcc9ec93ed11f2257c0de921b1caa5b9c482906d1201395677993d911f2257c47a88fb1caa23da90dcef327b223e44af890711f65cac4774f23a16a3c8a779cef32eaa23ea779d2511de6486ca2b8900a437240447888fb11ea187c1eb8e4b0f2a1a9c90d90392a0658a476196aea8af3bcc6488bb5187a2a6492088f927b2515c5b896911f3223d40ca92692c164f5ca19907f11ee49446ad93ed11f6529c6528eb712063484b5089051a6a550c4698f8522f63e1ca728e5321aa530c6678f812b5e4aa462a8569249a43a4a4d54e5a7b24fb447a88f928ae065477988f72d4224144698f8711f64944a53954322f63e14282886b11fe32446ad8bb51d6e240c1ba8ca50d4e30f454c924116e25a447cc92692c164f5ca19907f033a558c66794e51df6118c96b8f3729c63be4109975c9f033e148688f811de95396aa1890521a2539473892c518aa311cba68c5d22c9556e23192d6ad43515c47f8c9124a2356c47c8bb51de65a8475b890306ea329447a93d9032a23dca5388fb0d4e1e5461e8a9924822dc4b488f9924d2582c9eb943320fe44545c3819b033a4fb46f18ccf2ab650f478390d52692178cbbe90770c722abc791949b2e9a3dec43588d31e7654fc78b92b91df604d4026909d21924344bb38c99232a408411e8cad1fa631548098c692a125724bc552b991fe32449288d5b11f22ed4a2b8ef32d423adc69088fb27b223d46678c3d153249045b896911f320654934960b27ae50cc83f951f29b206740cd8ca52ab63cec95c8aaf10d6240c47b94a70d4e1e5488a8b872742529479b94c9298e3bec99590d12a1240848b08b23258a534c9148c472ab13dee83b8903214a0a441ba8d2111f2065447b93ed1a6e5b4c7bd930b18aa32e4a6496b5260e52940238247048a09247b6964701de52b4a9894e12282464c13691cf260150f647c9457176a23d49ec8195153249045b892692c164f5c6488c3d2d223e64a19907f1de6329447f92511ab65a8475b88fb2ab6333c48182911bc60dd469088f7294e1a9c3ca943d1a6e4ae44358aaf1bc254fc92e8efb213a53648688c99204232b496294d32e9a4ca48b0543d91f2515c5da88f527b2065454c924116e249a4b0593d7192230f4b488f99286641fc7798ca511fe49446ad8eb711f6556c6678903214a0a446f183751a421a9c3ca943d187a23ec6f28f052992409c985974d27f64b14adf9705223d50f6a1e969926165d34962885920aa2abca90553f92060a441ba819b033a54fc79b509d90d623d49ec819511ee44545c38b71187a23ec77d8135009a434481092c5202642726f0d4c92d31404e5918a9924524f84a6390129e77240c1488375015a5374a9fcfad2a7e084c79d569991f65a6489c8de107a65a22a52c90305220dd40ce88fb27423cdca52804d21ee)) (q (ReplayFast.packedGroup 6 0x24046678795294e549c94788f32b92442c76891d329ba42a493b8f0129c25e5c8fb8d3710d237bc731909aa69b356c9188bb511ea4f6447c8ed3032a2a649208b7124d2582c9eb93b711f64fb447b941b0c3e4b14bba8c991fa62c8c47e90ef18a630f4b488f9924b256fca59951f222a2e1c4af8aad210a4d344798b3724ee4dc49158f7d1e1a3c848b0937d1a6d415e82b8900a5a73b4c47a93d911f2065447b92d3120159ae47d95fd06ea23e40ca88f711fa4fb41ac836106be232cb3595331f0e521ab35c8fb2196214c47e86a11fa259acbad9669272225f43cc8e0f0fe21fd4a8e91e3262e57bc9848f3f1e064bac760964311e637acb439598a51f2a6494796fca4cf3f4ca84951f24ce49dcb3f9794aa6723dc465941b25c254b483b8fe72a66240439291bcaf33240c9ec88f91da6065447b923111fa23d49f688fb0d42214cbcc88af27be3b1c88e848923955e66481979921022402bccd79911e142068408d5b21f623ec91888fd21de314c5da8c3d1532490447c93d91da62dc4b488f9924b223d40ca92692c164f5cadf94b3120632449db951f0d42347c47b9115170e257c9f687952a4e5e04a89861f22722c8c96296fd2eea333cae48c9929b2474c7e992772cfe5424bca5081a1022402a0dc41f2835420647d923111fa43bc6298bb5187a2a6492088f927b23b4c5b896911f32496447a819524d2582c9eb95bf2966240cafe8c91276e547c68f9799258a5dd464c8fd324ce2c8c87d88530d4223dc88a8b870336257c9f687950f4a415ca9397812a264204782843311e65bf4a9691392b92474c93b8f7d2a363b4488590a929ba333c156967f1a525e1c9fe9523231e37b4b71832b2eda3bdcad495531a6e234c7e6903d23dd546e47a93d927da48c447e88f91da6065447b97810c46186c47d952711e6415c2198e590d421e54a8994a70f4a23bc22d951b2b8e4514756903d07ce1bdc4328e9f25fa3ec4a41874d06565dcabccd23111fa4f6447c8ed3032a23dc47a93ed0c3e2404bc0c8fb10a61a843ca905721025e0287dd231249623f29d1c9051cae394c47d88f107ae21649d188690faa43ea8ddd349237623f28b0d161224242dcbcc56fd91e62cdcb7e505992021e5482c4f4391ee18ac7c44ed3a46223f49258906a80723f443986a10f4a56bca0184611da63d0cadc867b236e512a918d2311de623d48e08900a46323ecbaa88f927b248c477988f5032a23ec9f68ff0a46324045da8c3d170e2a6492088f511ee44549188f9911f24f6477993bd16e249a4b0593d72866066c4af951911f653bc1e997652ee23944729911124a210943ce93ed259a529c70592db0d4e23bc5578d212132311cb7b971f2c0a5874b8d9255209a4afc92f8f851646433c91495c92ab63bd4868913b191e32649a0926720c23bcc47a88f927b223dc9de88fb24a253bc35394a72e3641347c2955b25b6066c4af951922b2406a830d48318aa418493b8ccf26ae356c89994791c024a0ca998e6c9c0323e447a8ef3084a23ec3ce813728f23f9c941952d1c0144ee9ec8ef311ea23dc9de94a72e3623ec92894ef0d4e41347c2955b21a223e477a913b243244545da97650f3a10949668aaf170e2dc454c92bf164648a4ae488ef219e444492092692c164f5c84c8c3d188e5bdc9188f9928665c7c7298e512ee2587492a925f10d6234c28293ed2c0a0f4c7058d2125b6066c4af951906ea5a24afc86812b6231548308c9b2682499c6678ca5195a4d5c6ad813722660a5c18e92c12c06438c963832f25664c4ab44c37524a23e1447788f927b2066c4af88fb07a63c0c47a8ef3084a1e7414896892a7e3cec77d8135009a4e7477a90d126a23f9c7038e6f2276075c1448287274a5a7ab8dca991de62ed45c388f511ee4454a778e531ca25dc4bb288f927b24ef45b888fb0f3a10949668aaf187a49443539099188e58749f69605248249a4b0593d72dee48c47cc94332e3e0f4c7058d2125b6066c4af95192222241469b90a522b2356cb8d88f911ea3bcc47b92db27b24ef44af9519033624148ac8d5b214a34dc5da8a9924822dc4934960b27ae23ec3ce9251084a53bc9668aaf0d4e426461e8c472dee2e1c88a92311f3250ccb8f83d31c163484477977122224fb46f18ca5199e519c98592551f76410cae48c5d25d24f82b8dcc8f2e36497c64c934124ce49ac9da8fa1270248e46a995cf1efa3294656561d987a23ecb0e90432b9231749148c551ea62c8ab02c6a7294e58143f194f10fc258a429f92d6a5d34ba462a54efa9de2402791d3ed15324b14a4d912d22263c8aa77cef30e1a23d447b94a724a223e421288fb0f3a4f649f693bd29de234c8268f87259623d447b94a724a223ec77994ef209a4f6447c93bd0d4e1c343ce8e7d27b24fb447a925111ee53bc4698f871de642cc95f88fb209a444447c8ca5176a2a6492093bd16e249a4b0593d70f3a1a9c96d8f41155e426461e8c472dee2e1c88a92311f3250ccb8f925d11de4a74690819b12be546438694a722b254fc6f18d5b1df642749f08f8124aa57246678fbf2ac653649f990ab2b0939f673e87d721a258a4a004e7da7da23dc4698f8710d61414a538e7d2c1a3e3c7498ef9295a3e043ab91a0a5974b2c7c08463280153be779911127b223d447c9251194a2ed454c924111ee) (ReplayFast.packedGroup 6 0x1e94ac154b3aeb252cc9b494d9192249ac8889260aec35c9cbb05475ab9e51d491d8e3d2479570e6f4976f2b854da6bac93692c023f4c91f5601994a5802733ce67120148fea6c9509247d498699593b52a124984788523fab9e51d491f8e3d2bb54986ae78e3d27015c2eae696ef2e1548fe6a9923e9c7b354c71e53b59ab64ed291dcd5b247552cea599260ac035804930507fa0fe498292ed60124b95066a0c95d6a92352449ca50bba1762402902c2a324094a1e94389009e2b21c478a4e67ab16529c73389010f5218e422d84392d5a52a41f296cf284d5b3648087952d99460e48388a30b3a460aabfc749194a55fa9ecc8fb2eaa23d49ec88f91da6065447b8e590bc6394c47d923111fa43bc6298bb5187a2a649208b712d223e6492c92692c164f5cadf94b327da1a849259113246223f447d8e5927b223e4769819511ee23d49f68f4f275a234c78b8437120256bc7c08e4f2d51444e4788b2107ae187c42c911326ea13ac7cd9399255a479c754841922ee526c4798b371e3e3b14648910727465adcbba8f010cf64edc64c90771ede3cdc7e98041279e012cb3d907310d220e4aa491731ab63ef29d6d3d927da23d491888f91da6065447b8e591e9e43549d68d21120618e455788fd210a492c47d86a1187a314c5da8a9924822dc4934960b27ae56fc4808ccf0f2a4264623977524aa5a540ca88f7120223f43d290d509f2178c9f693bf2c9a5312b4acb352d2a34dc72c8e571ca6530c78388fb246223f48778c53176a30f454c924111f24f647698b712d223e6492c88f5032a49a4b0593d72b7e52cc5c3895f1922547c64c8ca529b23f4ca0e926b2a1234a4890937f2f414eb6315863b09f223f443988fb0d42178c9d688531156229c82e934f2cd2156c3f592529e9f492c91888fd11f61a8447a93d911f23b4c0ca88f71cb2178c729895f27da23cc4808795294e3d3c34084fd11a621a477395b5213650a483b88ef207a240cabc88ff06ea3ebc47c819511ee13f4479812b033606744af93ed1ede5a0ca9f8f3b1df6512486881512e5223e479d903f029a51227d7cfaf1ec24a8c8688e951df60f349c98f369e9f333c925923111fa23ec7a788f527b223e4769819511ee240491888fd0f4a23ec3ca8ccf24961a8472c85e327da4eb49b98d1f0fe6437c8da848308fa3c727a7d69511e6241491888fb11fa43bc6298bb5187a2a6492088f927b23b4c5b896911f3249644af8b371e9e526c47a819524d2582c9eb92631ab60cac72c8e571ca6240ca618d211a6e56fcbba8c4724aa04aca5988f7222a2e1c47f8c911bc6547c64c94d9194a3f4c9358cad2a12573cbcf8d532992463cb62970d2c0d55e648086a1084a55e4916904d272e53b4b1453739a6e39649b98c3d2462314c5da88f527b223e47698195153249045b892692c164f5cadf88f3166e3d3ca4d9775188e495447d93ed11ee3acc6488c991fa623f487796911f324964a59951f2a123c8493589051ca644545c3895f2b9e354c8c78d4f1a7a34a4b3f91d3194a572465697092eda56a2a14c81f10d21efc9d4570dae1a50a2925d231249623f272cc8fb246223f472c88f11fa223d472c88f10c3e23ec725923111fa107c48087952c1e5aa27e8cfd1223e2402bcfc9051a6e429493595cf194a5e7a72cd23111fa23ecb4a8e58aa9323d49ec88f91da6065447b9115170e2dc45da88fb246223f48778c53187a2a64aa44e5991f648c447e8e591fa24b4c69086a12f3243bc6298bb5187a2a6492088f927b23b4c5b896911f32496447a819524d2582c9eb95bf2966257c47f8c9106ea4edca8f8901199e492c3ca962b223e53644828d37258a42941488de124d65dd46528c99195a4cac7be97a29cb348c447e88fb2d2a396485a8e51227223d420f92d32f3223ec91888fd21de314c5da8c3d1532490447c93d91da62dc4b488f9924b20654934960b27ae23dc4af93ed192248bc6ad91631202333c9b88f872556234c5578f2324c54dc65da88f9032a49045b892692c164f5c9db8d2111fa23ec35090ef18a630f4b488f9924b256fca5988f7222a2e1c4af93ed11e62cdc9b88f4f29365dd49318c9910d258ac7c4909b24ce5d1cbb15163a462492c47e522f91f648c447e90ef18a62ed461e8a99248223e49ec8ed316e25a447cc925911ea0654934960b27ae56fca598c91276e547c47b84330bca107c72c8e511a4244544af93ed2496240466794d9245e458c47d522f91de2abc9178f231f0e5dd44698c99120a34dc7e98ca5214a49aca849220a45f23e40ca8b8711ee2dc44af8bb511fa4fb492088f3166e4dc47a7949b2eea32647e9950903da48bc9d795c923a659fc694978726fe5e248c7960711a621a484d91f7207a505c8f781770656416c69a937aa5a74f6447c8ed3032a23dc91888fd11ea4fb447d885325a6415c3358ec71f5622bc2128e511cb217947d991f2a0af48c447e905727b223d49188ed32f3259ac5da88f9032a2a649208b7124d2582c9eb8c91276e23ecafe8375216e23f48778c53187a5a447cc92592b7e52cc47b9115170e066c4af93ed1ca239642f28433283644e485a952d0c3e2c8c962977519323f4c9a688f527b24fb447c8ed3032a23dca0d952d246223ec47e86a12a3624043ca952711e63b44b56551baa3624029a6cd5b269a))) (q (q (ReplayFast.packedGroup 6 0x560e92288f711a6241c47d8901206a23cc353886b2b06491481a88f311f6240447b89072a564c0c70992dd206a23cc47d8901248a241ca9593031c260754b0988ef014223dc1ba96c0ab0723f4ac1962b0f4a414471d88f7206a23cca2996fb21a138ee4788e3b206e10dc2cd94aca06f23f43d29583206e21ac353910d21a21c8c7bc969c9c7740d4479961311de028447b83971c7643547f7938aad830a44480886b2d821a9c4698505294e5b34231907b21a214e4ac38f290cfe4a0cb9288169c27075481a88f310d6584c47780a111ee234c2828375072e4f9476e8e3b063a484c86a8e132a863d6483b93ed033a561c109933b2d7a43fc8cf530391f6240481a88f711e6491447894df28a61f54b145245920e54ac4829245032a4c0cb5188fb1202241492289072a560654981826b04d25b4cb04955503d223bc3d490baac1354ac48392452cb640d447d8901032a2414b0497010d4e0e0c14888f32da623c442c8529108a54d4ae687a921755736ab6963728c24854a4956a3ad4623f297fc9010f524bfa922d52b120a429481a88f31a6e2ed461e88fb199e240459a88f7170e44549228f992b9a23f462990ef2372496464892eb203e21cc5919435237659b4b9793d72b7e4da481a88f72b9a23ec47e89012a4e23ca9b4cd2126d24ddcad68b7125e14bae48383971202573447e87a511f61a7c47b952b120a40d447996d325d621cc94988fb1202573447e903511e6549c47b52939a424a4c9aa90f103aa43549f6902f26364b84b4294c4a527241c1cb829106ea052c0a4830725263eb48d88e272405573647d89012b9a1ea485d55cda06a2ed447b9115170e2abcae6925b2b5a2dc4978525ba06a2cd4557925b1646572c61e8bb511ee44545c392451f325c2cae6972f27ae50ccac589051a6e54ac8528ca52e86348447d8ccf1ea24ddcb938c5523723244ba6907f29b249ac9da8f11270238f4ae7950926562dc47394f51976a40d459a8aaf2e165734b9793d7187a3d4492d8b232b9623dc88a8b87248a3e64a19958b120a241c69b952b214a3294ba18d211bd2378c4798ccf2966377cbb8976f2cf63d6c92e94d924d64ed478893811c7a573ca84932b2b862dc49d7525ba06a2abcae68bb511ee44545c3925b2b5a2dc4978525b976a40d459a8aaf2e165734b9793d7187a23ecba188f3203e3154adf88f7222a2e1c9228f992866562c4828d372a5642946528d21199e24049bb94b31bbe5dc4bb7967b24ba536493593b51e224e0471e95cf2a124cac9fc8c910e1a55f472d847b24b537a647d89011bd21ea485d4de991f623cc478901f18aa30f459a8b21286a44b47f0966d2e5e4f5cadf88f7222a2e1c9228f992866216489e8ccf12022abc84b95cb2b5a4ddca598de91bbe59ec92e94d924d64ed478893811c7a573ca84932b1dde3244386957d08c6118492b558bae8623dc81a88f311f62404b65958b0f9658a2ba1d52b120a241cb6983972e864f9489c903511e65bfc47d51399a424d5647b903511e65b4c48388f1072e23ec48086a710b244f4294935522723cb43d490ba9e5b2ed481a8b3511e654ac4838b711e5a582c9eb8c3d11ee44545c38b21286a23c48968fe125e256b47a892451f3250cc1cb8ca5199e240455795cb275e5724b9394912c024caca6c95092f3e5d84648870d294e501492b53e5872e4f94b9e9212a6ab40d44799355217154ae483903511e6240447d89032a563f6c1cb8e67032a554648095510a7214fc95e9489014251f6a97947d11dd3f6e43596c09ccf54ac481890711f624041cb8e13206a23cca95890311f6240447887bf28a554ae481890711f6240481a88f3120a5b4ca9588fd0d3e399cb8096cb203e3f6c3e588f10a823e140ea8fe723024bda733c8fb2a5623f4480903511e6240ca9388f6a37324043d2869f0f1e1c348dc552ba06a23cc482890311f62404a9597012d961f2c3e69628aa5740d4479890311f6240447b952b2d96562c3e59628aa5723dca95903511e6399c481552b91de241c47b903511e65b4c48188fb2b1654ac76e8f591e0258a2a95c8fb120640d4b7f88f2ac532404b1496cca54b217c9528527079e23bca959408ae03241c1519700a17340bc85c4e1390a607543df8e1311ee40d4479886b0f7e1414b09916911a623bc050914d2b0e40bc9f6908a9d0b23ec47f878f1d0a19ac45795dd0fa254ea96ac8f7206a23cc27c92d5266a18e4ab9564ba17a592a86ad03511e6075409b9213205e4352819c8fb250240cab18c3d52c61577647d88ff250257743c7866b27e9592e81a88f32c9602840f48195263e5b7cb2a9382ab875d64ae19490abff57fcae54f8b9f165732ac3c5412b0d400e9b190032bd93fbeb0988ef11ee234c28284331f0e54947f7513da27a23c28ddcb3511e657347f091bb155d42e686a90b89faf23f434f87a51fad4cd62f1933528914e161ba8fad27093e2e7c58aaea527241c14b814b02920c547d692932d1958fe47d86a70f2a58faba1c907029605247d697432d193f5e7c388fd11ee141443c86811fae4ea485088271e86417284bd5cd166a23cc4788b21225a572c7f6503391f623fc38c9033212e3b6aae2c901014254bcae288eea74f240c27893a710be0f548ef5635843e58d27b2d66d1ec95c2eb85966c9f2b17bc7ca558391fa) (ReplayFast.packedGroup 6 0x23c4b0f835d2c4a4a0c108959f241e55527afc8fb1ebe23caa74c905072e453c47f94a7114623ec8dc88fd12021c343c788f70b3a232ca74813727ca4b5448188531d0953a68a788ff294e23dca748901206a4ce4479531191e20f542bc93112c614ce647888f71196167447d88ff0e1a228c75c878f0d4e1f8441a9339227a4d94af092fb079e4a349995033a066240aa53c90511f6453c47f91b911fa24043868bb50f1e40d447994a703aa382c35396931d224f2490492150f4e0a444779281070655b4b7681e92812596ca558ec11dee3f9ca9a89671e62150478c884510b2213c42b962525060844adb95552022443ca36903d20323af48f45281a06a23cc480914f11f623fc386957d1d224a046908c3d166a1a9c7c58f651f3259b448290a51a6e44446478ccf11ee2e1cb97911527ae50ccaff8c3d166a23ec47f89010e1a1a9c7c58f651f3259b4b9793d7286646e462a95bf11ee1e3c4828e9105225a4c3d387a32afa333c479852910b2542c7ae88451a42219cae28e811d4e5c62ae2c8ff120a429469b9111191e23ccae293fb1cb65dc447b88ff21de405431594f6abff2c8caff8ecb26923fb4ad6974d2f06536493593b51e224e0471e95cf2a1232949954ecb966a23fc59195ff12021c343538f8b1eca3e64b36972f27ae50cc47b9115170e1e3cabe9111191e333c76588ff11e63fb49b19003084a11ec7df843325f13b2ead68ecaa94f241447d914f11fe46e447e89010e1a2ed43c7903511e623c4a5386a72d2614a442c9205241248544229535240250d41c19754a86b2414480914f11e248048528c3d206a2cd4590943511e644b47f08f651f3259b447f95ff28324f5ca1988fb0d4e1e3c3869209155e34dc8888c8f199e23dc5c39115212e56b4ba697832a163484a6c926b276a3c449c08e3d2b9e5424652932aa50323ec35388ff0f1e4a04b6588532c5a397ca6d571991f6118c1eb97189d9734dcba6978329b249ac9da8f11270238f4ae79509194a4caaae2d78329b249ac9da8f11270238f4ae79509194a4caa705c8fb229e23fc8dc88fd12021c343c793e51d23240c48088fb11fe1e3c353957d1d22397c70553e592024f9435395c4aeab55b4baa550b8a5223ec35388ff0f1e4a04a858ecb2a0d480647d86a711fe1e3c481950b1d21529e48288f1294e3f1490054a791f6453c47f903511e623c4480870d11ee2164a53925708c655f27e2c195072e23c48a788ff12021c3447d878f206a23cc3538859227a48247e2964b11dd480647d914f11fe24040ca8397120a0e0c1519201206a23cc481909f25024a9474f514f91f6453c48086a720895d56b7694aaa29f24048a79155229e2404baa872511f640d447996172bce1a9caec87d30a7223c47ae952f225223bc8ba92090d9a3932a97d61711f640d44798f5f2ea9585ebaa88fb12020e5cb0b952f120223ecbaa914f11e240d4aec88f2aa5f4e2485e952f28fe23bab0bd755229e240447d88f70b3a585c48188c70e4a40d447995d90fa6557478a88f1113a384c7eb514f976a5d5447d914f2dd2453c9e0903511f65d5448288f3219a5cac72156e9ae5640d447d8c3d2eaa34dc482890111e63e4448190a52dd22cd439286a71f163d947cc8d21199e2abcb7790592196500cb669561292611ec62a956d2b425bcc7ae959d0f461e9cb818b23109e22ec3ac874927ae572c7e196c3194a32eca1995bf2e764ddc92e94d928ea5424abf93f92eb232447ca93b0add3240439286a711ee5584b744e4392023e4448183750522075435388ef014207a472194092aaa0e4c1c782131d2a527ca0191432885433681a88f311f65d548a78f5f920223dc78a88cb0b3a1a9c39290cb1ebe5b34242949308f63d7444c87a3109e4334997862b23d6441c2ac8557224d4f0681a88fb12025d5439286a711e623c4ab096f2a95752acb1b514fa29e5d54b9588faa29f453c09b81d52782241448097550e4a23ec47780a103d24e24807839507224fb40c98191242e5a2c3538fcf11de07a405089052c6a59dca4f914328853f3e82c88fcad174f04477914f03aa07a409b80a1201e4fb485e968b1205453ebaa88fb2e5623c49e088ef03d2028448289012eaa1c9447d86a7229e07a405088f1206a23cc1cb81950706390c7e7931f2dbe052ca1093851f5a3c0448192a11d1e4a94ab293a6a29f453ca30975520b223eaa30d4612a6255847cf5461920a0a3c48086a711de028447e83292ada52acb1b914328c1453e42c903511e614a448188a12d1613c49f685a90b5a453c7a693cca7834f04baa88f70b3a40d447988cb1f0e2414480872511f658fc9e5947f0f524a1ca97846b21aa3fa29e5c8f7120240d4479975511f61a9c39288cb0b3a3e1c47780a121aa5584b74563fa06a2404baa88f711e616744658f872c7d435681a88f3072e4f9486a93cb11f94f0647b975512024f044815631ac6223c2877d0ef11fa23dcbb8976eaeab23ecbaa9582aedf5dbc813956325f65752ac1d583248a54ac48388fb120240d447986a7282a23c4a8b912911de1ea485d512983aa02840f48e431fce55542a08f0122521f5cb145517920e06541ba8397052e42f4a8b938911de54bc3d494baa82b24043538907032a0dd497a941528a60e5ca8b87d50fae1ca4134826b25fe508447781e92909)) (q (ReplayFast.packedGroup 4 0x457414b9275032a0e5c480870d0f1e40d447986a72aa25a4c29488592792482498888ef03d2592c98f96df202a47241838eed11524a0c8d995772e7146e61cb911111f6453c47f91b911fa2404386903511e623dcb09850511a623bc05094df03aa382c09b8edd271a484c8179525211e21acabe54dfa29e444447f88fb11e223dca6f904d2c5155f621b89010e1a5a4cabe8df10eae3984afc511191f6453c47f91b918aa23f4480870d22222ed46478c3d199e40d459a88f3120a34dca5389072306228c47b97771d723e647c8914f11fe529c8c188f7120e40cc0ea813711f6453c47f91b911fa241419488a312021c34b7c956927fe3a4490a88ef2ada0a3cb7681e9295643b4a1f5033a29e23fca53918311f6240448388f7237223f44789033296a23c48a788ff230623dc48388fb237223f4480870d0f1e40d447996f92ad2216490a956d227a5bb4944948a9f233e4435396f92ad23a446908f8b2ada4294a0f93b127ae4964adf93fb2f065364a3a95092afe55847cf54a7920a23ec8a788ff237223f4480870d0f1e40d447994a726d6241447d914f11fe46e447e89010e1a1e3ca7493e51d2153a6a74914f120a529c48088f11f8a40ca9b5c6a726d65be4ab48e91242a23bc1488f5f070655b4b2d96ed03d258dc77b95352cfa) (q (ReplayFast.packedGroup 2 0x23cc8dc86a710d6413497a93c9241223c447781d52b0e07a47f3854110821f5cb145587920223ec8a788ff0f1e1c348dc86a7241223bc81a88f322224bd447881d52792413443588f70a0a234cac388410fae58a28dcc397229e23fc480870d11f646e48ae90bd28fa4e228aed1b9229e23fc47d911111e2) (ReplayFast.packedGroup 1 0x47a93d922225d7c47c5111a22223ec48086a720894446480911122aa444447d914f11fe2404386878f206a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080000800000000000002000000000000000044010000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080000800000000000002000000000000000044010000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080000800000000000002000000000000000044010000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 76, 86, 90, 157, 215, 235, 250] 0x400080000800000000000002000000000000000044010000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
