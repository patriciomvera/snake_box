import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x13e8cc)) (leaf 0x1e234466891)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xc658523e))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x17a6ed2a4)) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x14ce92522)) (leaf 0x1d6394718a3)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xee1cc33863)) (.fork (leaf 0x1ca33462845) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1418d2)) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1922a444809) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x108e0a264)))) (.fork (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x161ebc296)) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1822844f891) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb5d64234)) (.fork (leaf 0x1d633c6588b) (leaf 0x122e3e272))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 37 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 57 6 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(prev h 44 6 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 98 [102, 114, 34] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 50 6 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 1 5 (by decide))⟩,⟨(up h 101 [103, 117, 69] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1376674cc)) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021e43a839) (leaf 0xcdd94242))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x188f0a2ac)) (leaf 0x4e01c)) (.fork (leaf 0x1e62d459893) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1576a7290)) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1b627c4d88b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x1b232462889) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x145683286)) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x12223c46889) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2d45683d) (leaf 0x10de14426)))) (.fork (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x16c6d129c)) (leaf 0x1f63d479873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x11d88a)) (.fork (leaf 0x3b86f0d019e3286308e) (leaf 0x12a64d276))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 38 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 61 7 (by decide))⟩,(filled h 13 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 47 6 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(up h 100 [98, 108, 68] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 42 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 53 6 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 4 1 (by decide))⟩,⟨(low h 103 [104, 101, 99, 111, 119, 71] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x134e6227c)) (leaf 0x1b635469853)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xc9d8c240))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1816fb2a8)) (leaf 0x1f63cc758db)) (.fork (leaf 0x1822c456891) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x14785e)) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ae33c638c3) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x141e7c284)) (leaf 0x1c23646b859)) (.fork (leaf 0x19a2b44888d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x15222414809)) (.fork (leaf 0x1822e45a8a9) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x165ec4298)) (leaf 0x1da3945686d)) (.fork (leaf 0x16a2b4548a5) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xb9d6c236)) (.fork (leaf 0x3b0680cd1943104604c) (leaf 0x126645274))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 37 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 59 6 (by decide))⟩,(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 99 [97, 103, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 41 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 51 7 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 2 6 (by decide))⟩,⟨(low h 102 [101, 104, 98, 118, 70, 38] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x13a66d4d8)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x14624c41803) (leaf 0xd1d9c244))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x2b7)) (leaf 0x6a054)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x105603262)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x14a8e4)) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1d6334658c3) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x148e8a512)) (leaf 0x1be35c6785f)) (.fork (leaf 0x13625449883) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1722dc1c837)) (.fork (leaf 0x1aa334628c3) (leaf 0x110e1a432)))) (.fork (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1736df2a0)) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0xc2d7e23c)) (.fork (leaf 0x1a233c64851) (leaf 0x13d84a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(prev h 39 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(start h 3 (by decide))⟩,(filled h 41 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 101 [102, 97, 117] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(prev h 43 5 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 98 [97, 102, 106] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(inc h 55 6 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 5 3 (by decide))⟩,⟨(up h 104 [103, 100, 40] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x133e6027c)) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1d439865) (leaf 0xc7d8830e))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x17def42a6)) (leaf 0x112a23)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1468dc)) (leaf 0x1e63ac71863)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x2023fc4087f)) (.fork (leaf 0x1131c5) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x13f677282)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15626c45883) (leaf 0x124818))) (.fork (.fork (leaf 0xd216424809) (leaf 0x14620c11803)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x109e0c416)))) (.fork (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x14c868)) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1c62cc51883) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xb7d68236)) (.fork (leaf 0x1ba3446684d) (leaf 0x124e42274))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 37 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 58 6 (by decide))⟩,(conC h 8 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(bitC h 33 1 3 (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 40 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 2 2 (by decide))⟩,⟨(up h 102 [104, 110, 38] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1386694d0)) (leaf 0x1ba35462895)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x122814))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x18c7112ae)) (leaf 0x5a034)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x103e00260)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x15a6ad292)) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17e27c4d897) (leaf 0x129822))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1d239c728e3)) (.fork (leaf 0x3a06c0d019231862048) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x144858)) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16224446889) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x18e31461883) (leaf 0x10fe18268)))) (.fork (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x16fed829e)) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1d22a452889) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xc0d7a2f2)) (.fork (leaf 0x1a233c66891) (leaf 0x12c651278))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(prev h 38 7 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 62 7 (by decide))⟩,(filled h 25 (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 48 5 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(low h 100 [99, 98, 104, 108, 116, 36] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 97 [98, 99, 65] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 54 6 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 4 6 (by decide))⟩,⟨(up h 104 [103, 102, 72] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x13666527e)) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1dc39867) (leaf 0xcbd9031e))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1857032aa)) (leaf 0x5)) (.fork (leaf 0x16e2d4598a3) (leaf 0x130830)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1546a128e)) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1722644a889) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1ba354668c5)) (.fork (leaf 0x19231c62889) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x142e7e284)) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x13e2444788b) (leaf 0x12589a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1f22e45a839) (leaf 0x10ce12422)))) (.fork (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1696cb29a)) (leaf 0x1de3ac738cf)) (.fork (leaf 0x16a2b452825) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xbcd722e2)) (.fork (leaf 0x3b86f0d019e3284704e) (leaf 0x128649276))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 38 3 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 60 7 (by decide))⟩,(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 46 7 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 100 [99, 98, 68] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 41 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 52 7 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 3 5 (by decide))⟩,⟨(low h 103 [104, 101, 111, 119, 71, 39] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x13b66f4dc)) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x15224444809) (leaf 0x123816))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x2bf)) (leaf 0x2102202402803004)) (.fork (leaf 0x16e2cc53837) (leaf 0x106e06262)))) (.fork (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x15eeb6294)) (leaf 0x1f63ac718ab)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11a804)) (.fork (leaf 0x1b633c658c3) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x14585a)) (leaf 0x1d639c728e3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca334648c5) (leaf 0x111e1c436)))) (.fork (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1776e72a2)) (leaf 0x1ea3545a875)) (.fork (leaf 0x1d62b45588b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xee1cc29833) (leaf 0xc4581300)) (.fork (leaf 0x1c2344668c9) (leaf 0x13065927a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 39 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(start h 7 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(inc h 49 7 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 101 [103, 97, 109] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 98 [100, 102, 114] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 56 7 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(prev h 5 6 (by decide))⟩,⟨(up h 104 [102, 100, 112] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x13365f27c)) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xc758723e))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x153876)) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x12f82e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x14d693524)) (leaf 0x1d639c718c3)) (.fork (leaf 0x114195) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023e440879)) (.fork (leaf 0x388350660c818a30842044) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x13e675282)) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x13623445883) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd212422809) (leaf 0x11620c05803)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x10960b414)))) (.fork (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1626bd296)) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14227c48821) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xb6d66234)) (.fork (leaf 0x1d636c6588b) (leaf 0x13a844))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 37 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 44 7 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 98 [97, 100, 102, 106, 66, 34] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 40 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 50 7 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 1 7 (by decide))⟩,⟨(up h 101 [109, 117, 69] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x137e684ce)) (leaf 0x1b235462895)) (.fork (leaf 0x1f61ec3983b) (leaf 0xced96242))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0x1578fe)) (leaf 0x5602c)) (.fork (leaf 0x1722d4598a5) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x149862)) (leaf 0x1d239c728c9)) (.fork (leaf 0x14227c4d897) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1b234464889) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x145e84506)) (leaf 0x1ba3546685d)) (.fork (leaf 0x1a224447889) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xde19c17827)) (.fork (leaf 0x202304588a1) (leaf 0x134838)))) (.fork (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x14f86e)) (leaf 0x1f63cc59873)) (.fork (leaf 0x1622a452889) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xbfd782ee)) (.fork (leaf 0x1c2344678cd) (leaf 0x13c8c8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 38 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(pinD h 62 1 (by decide))⟩,(filled h 21 (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 100 [104, 108, 68] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(prev h 42 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 96 [88, 80, 128] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(prev h 4 4 (by decide))⟩,⟨(up h 104 [103, 102, 112] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x13f84e)) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21dc39867) (leaf 0xcad8e240))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x15587a)) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1e22c456891) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x15369f28e)) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b22644b889) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1ce35c678c7) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x14267d284)) (leaf 0x1f23646b859)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xba1340e80d)) (.fork (leaf 0x1722d454839) (leaf 0x10c611266)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x14d86a)) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x12c828))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xbbd702de)) (.fork (leaf 0x1de33c6384f) (leaf 0x13b846))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 46 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 99 [103, 107, 115] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 41 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 3 3 (by decide))⟩,⟨(up h 103 [99, 119, 39] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x13ae6e4da)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x18628c41803) (leaf 0xd259d338))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2bb)) (leaf 0x72064)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x105e04406)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x15e6b5294)) (leaf 0x1f63bc758e3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1b63346588b) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x14968b514)) (leaf 0x2023846c8a1)) (.fork (leaf 0x13625c49883) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xda19426845)) (.fork (leaf 0x1ca354628c3) (leaf 0x11161b434)))) (.fork (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1518f2)) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d62ec568ab) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xc357f2fc)) (.fork (leaf 0x1e234467891) (leaf 0x12f65727a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(prev h 39 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(start h 5 (by decide))⟩,(filled h 49 (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 49 6 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 101 [102, 109, 69] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(prev h 43 6 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 98 [97, 106, 114] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 5 4 (by decide))⟩,⟨(up h 104 [103, 120, 72] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x13466127c)) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ea1d439865) (leaf 0x120810))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x154878)) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1e22c4568a9) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x15069928c)) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ae27c4b893) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ae33c648c7) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1428d4)) (leaf 0x1b235c6a899)) (.fork (leaf 0x15a2444688b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12222408809)) (.fork (leaf 0x1822e45b8a9) (leaf 0x10a60d418)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1656c3298)) (leaf 0x1da394668ad)) (.fork (leaf 0x15a2a4528a3) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xb8d6a236)) (.fork (leaf 0x3b06e0cd1943104604c) (leaf 0x125643484))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 37 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 45 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 99 [100, 103, 107] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 51 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 2 4 (by decide))⟩,⟨(low h 102 [101, 98, 110, 118, 70, 38] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1408d0)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x14622c41803) (leaf 0xd0d9a244))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x2b3)) (leaf 0x6604c)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x131832)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x15b6af292)) (leaf 0x1d239464869)) (.fork (leaf 0x13e26c4781f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1d633c668cb) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x148689288)) (leaf 0x1be36c6789f)) (.fork (leaf 0x16228448889) (leaf 0x12689c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xee1cc1b833)) (.fork (leaf 0x388690ca18c31061842) (leaf 0x110619430)))) (.fork (.fork (.fork (.fork (leaf 0x10b139) (leaf 0x150870)) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d22c454889) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x11e80c)) (.fork (leaf 0x1c2344678c9) (leaf 0x12d653278))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(start h 1 (by decide))⟩,(filled h 37 (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 48 7 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 101 [102, 103, 117] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 43 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 97 [98, 99, 101, 105, 113, 33] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 27 0 5 (by decide)),(pinD h 55 0 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 5 0 (by decide))⟩,⟨(up h 104 [103, 100, 112] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x136e664ca)) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x121892))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x1568fc)) (leaf 0x7)) (.fork (leaf 0x1762d459833) (leaf 0x101dfc260)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1488e0)) (leaf 0x1ee39c71867)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1be35c678c7)) (.fork (leaf 0x1b232463889) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x143856)) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19e27c4788b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822f45a8ad) (leaf 0x10d613424)))) (.fork (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x14e86c)) (leaf 0x2023c4688b1)) (.fork (leaf 0x16e2a4538a3) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xbdd742e6)) (.fork (leaf 0x378680cf1943184704e) (leaf 0x12964b276))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 38 4 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(pinD h 61 1 (by decide))⟩,(forced h 2 0 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 100 [99, 108, 68] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 3 7 (by decide))⟩,⟨(low h 103 [104, 101, 99, 111, 71, 39] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x13be704de)) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x15226444809) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x2402803004003004)) (.fork (leaf 0x1ee2dc59837) (leaf 0x132834)))) (.fork (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x14b8e6)) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1c22844f899) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xb4d62234)) (.fork (leaf 0x1d636c678cb) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x14c691520)) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12781e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x20238440861)) (.fork (leaf 0x1ca354668c5) (leaf 0x11361f26a)))) (.fork (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x152874)) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1622b45288d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11f80e)) (.fork (leaf 0x1a233464851) (leaf 0x13165b27a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(prev h 39 7 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 1 3 (by decide))⟩,⟨(up h 101 [103, 109, 117] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(prev h 44 5 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 98 [102, 106, 114] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 6 0 (by decide))⟩,⟨(up h 104 [102, 100, 40] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x132e5e27c)) (leaf 0x1a233448851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xc6d8623e))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x17aeee2a4)) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x14d69328a)) (leaf 0x1e63ac738e3)) (.fork (leaf 0x111195) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023c440871)) (.fork (leaf 0x1ca35462845) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x13de74282)) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x11e23445883) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822e45b8b5) (leaf 0x10960b264)))) (.fork (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x161ebc576)) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1c22844f891) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb6565234)) (.fork (leaf 0x1d636c658c3) (leaf 0x12363f272))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 37 3 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 57 7 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 44 7 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 98 [106, 114, 34] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 40 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 50 6 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 1 6 (by decide))⟩,⟨(up h 101 [97, 109, 117] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x137e6827e)) (leaf 0x1ba3646a855)) (.fork (leaf 0xf61cc3583b) (leaf 0xce595242))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0x15787e)) (leaf 0x4f01e)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x102dfe260)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x157ea8290)) (leaf 0x1de39c63867)) (.fork (leaf 0x1b627c4d81b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1d232462889) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x145e84286)) (leaf 0x1ba36c6685d)) (.fork (leaf 0x16224447889) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x15a29416825)) (.fork (leaf 0x17e2ec4f83f) (leaf 0x10e615428)))) (.fork (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x16ced229c)) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1622a453889) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0xbf57723a)) (.fork (leaf 0x1a233c668c9) (leaf 0x13c848))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 38 6 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 62 0 (by decide))⟩,(filled h 14 (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(inc h 47 7 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 100 [98, 116, 68] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(inc h 42 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 95 [93, 79, 31] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 53 7 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 4 3 (by decide))⟩,⟨(up h 104 [103, 102, 100] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x134e624c2)) (leaf 0x1b635c698c3)) (.fork (leaf 0x10c175) (leaf 0xca58d240))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x181efc2a8)) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1822c456831) (leaf 0xffdf825e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1478de)) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ae27c4b817) (leaf 0x128820))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ce35c638c3) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x141e7c4f6)) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2b44680d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x19222424809)) (.fork (leaf 0x1822e45a839) (leaf 0x1338b6)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x165ec4586)) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xba56d236)) (.fork (leaf 0x3b06e0d019a3286204c) (leaf 0x126e46274))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 37 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 59 7 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 99 [97, 107, 115] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(prev h 41 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 51 7 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 2 7 (by decide))⟩,⟨(low h 102 [101, 104, 98, 110, 118, 38] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x13ae6e280)) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x18624c41803) (leaf 0xd1d9c336))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x2b9)) (leaf 0x6d05a)) (.fork (leaf 0x1ee2e45b837) (leaf 0x105e04262)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x15deb4294)) (leaf 0x1f63b47586b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0xeadce252))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xb255d2b8)) (.fork (leaf 0x1d636c668cb) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x14968b288)) (leaf 0x1be35c4f85f)) (.fork (leaf 0x16625449883) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x20230440841)) (.fork (leaf 0x1ca334628c3) (leaf 0x11161b268)))) (.fork (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x173ee02a0)) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0xc357f23c)) (.fork (leaf 0x1c234467891) (leaf 0x13d8ca))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 39 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(start h 4 (by decide))⟩,(filled h 44 (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 49 5 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 101 [102, 109, 117] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(inc h 43 6 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 98 [97, 102, 114] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 55 7 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 5 4 (by decide))⟩,⟨(up h 104 [103, 112, 72] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x133e604be)) (leaf 0x1ae35469853)) (.fork (leaf 0xea1cc32855) (leaf 0xc8589310))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x17e6f52a6)) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822c4568a9) (leaf 0xfedf625e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x14fe9828c)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16e27c4b893) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1da3345688d)) (.fork (leaf 0x1ce324638c3) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x142854)) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x124898))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x18620c21803)) (.fork (leaf 0x1722dc5a839) (leaf 0x10a60d264)))) (.fork (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x14c8e8)) (leaf 0x1da3ac6686d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xb8569236)) (.fork (leaf 0x19a3144684d) (leaf 0x125643274))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 37 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 58 7 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 45 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 99 [100, 97, 115] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 2 3 (by decide))⟩,⟨(up h 102 [98, 70, 38] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x140850)) (leaf 0x1aa3144a855)) (.fork (leaf 0x12622c41803) (leaf 0x122894))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x18ff1862e)) (leaf 0x5d03a)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x103e003fe)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x15aeae292)) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1da3ac728e3)) (.fork (leaf 0x1b633c668cb) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1448d8)) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1a224446889) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1a631461883) (leaf 0x110619268)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1706d929e)) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1722c454889) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0xc157b2f4)) (.fork (leaf 0x1a233c66851) (leaf 0x12ce52278))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 63 7 (by decide))⟩,(filled h 28 (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 48 6 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(up h 101 [102, 103, 109] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 97 [98, 105, 65] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(inc h 54 7 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 4 7 (by decide))⟩,⟨(up h 104 [103, 102, 40] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x136e6627e)) (leaf 0x1aa34c4a855)) (.fork (leaf 0xee1cc33837) (leaf 0x121812))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x15687c)) (leaf 0x85)) (.fork (leaf 0x16e2d459893) (leaf 0x1308b0)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x148860)) (leaf 0x1de3a473867)) (.fork (leaf 0x1b22644a889) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1a232463889) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x142e7e4fa)) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19e27c4888f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x13e25c0f817)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x10d613266)))) (.fork (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1696cb594)) (leaf 0x114a27)) (.fork (leaf 0x1ca2d452825) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xbd5732e4)) (.fork (leaf 0x3b8680cf1943184704e) (leaf 0x128e4a276))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 38 4 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 61 0 (by decide))⟩,(forced h 1 1 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 100 [99, 104, 68] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 41 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 52 7 (by decide))⟩,(conC h 9 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 3 6 (by decide))⟩,⟨(low h 103 [104, 101, 99, 119, 71, 39] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x13be70280)) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19224444809) (leaf 0x123896))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x63e)) (leaf 0x610a212422843084)) (.fork (leaf 0x16e2cc4b837) (leaf 0x107607262)))) (.fork (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x15eeb656a)) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1822844f899) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xb4561234)) (.fork (leaf 0x1d633c658c3) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x14c69128a)) (leaf 0x1ce394718c3)) (.fork (leaf 0x1aa2d44a893) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ca354648c5) (leaf 0x1358ba)))) (.fork (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1776e75cc)) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1d62ec5582b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xc4d82302)) (.fork (leaf 0x1e2344668c9) (leaf 0x130e5a27a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 39 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(finish h)⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(prev h 49 7 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 101 [103, 97, 117] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 44 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 98 [100, 106, 114] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 56 7 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 5 7 (by decide))⟩,⟨(up h 104 [102, 100, 120] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x13365f4bc)) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21d439865) (leaf 0xc758730c))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1538f6)) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x12f8ae)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x14685c)) (leaf 0x1d639c718a3)) (.fork (leaf 0x1ae27c4c897) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x2023f44087d)) (.fork (leaf 0x1111c5) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x13ee76282)) (leaf 0x1c23646b8d5)) (.fork (leaf 0x13623c45883) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xd214424809) (leaf 0x12620c09803)) (.fork (leaf 0x1722dc5a899) (leaf 0x109e0c264)))) (.fork (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1626bd578)) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1662ac51883) (leaf 0x12b826))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x11b806)) (.fork (leaf 0x1d636c6584b) (leaf 0x13a8c4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 37 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(bitC h 33 1 2 (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 40 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 50 7 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(up h 101 [109, 117, 37] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x13866927e)) (leaf 0x1ea3646a895)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xcf597242))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x18bf102ae)) (leaf 0x5702e)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1498e2)) (leaf 0x1d239c728a9)) (.fork (leaf 0x13e26c4b88f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1d234464889) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x146685286)) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x14224446889) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xee19c1b827)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x1348b8)))) (.fork (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x14f8ee)) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1722a452889) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0xc05792f0)) (.fork (leaf 0x1e2344678cd) (leaf 0x12be50278))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 38 7 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 62 6 (by decide))⟩,(filled h 22 (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 100 [104, 116, 68] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 42 7 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 4 5 (by decide))⟩,⟨(up h 104 [103, 102, 120] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x13f8ce)) (leaf 0x1b635c69893)) (.fork (leaf 0xf21dc39837) (leaf 0xcb58f240))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x184f022aa)) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1622b448831) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x153ea028e)) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1422644a889) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ae33c63847) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x14267d4f8)) (leaf 0x1b235c4c859)) (.fork (leaf 0x11218d) (leaf 0x12581a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722d44c839) (leaf 0x10ce12266)))) (.fork (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x168eca29a)) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xbc5712e0)) (.fork (leaf 0x3b86f0cf1943184704e) (leaf 0x13b8c6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 60 6 (by decide))⟩,(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 46 6 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 99 [103, 107, 35] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(prev h 41 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 52 6 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 3 4 (by decide))⟩,⟨(low h 103 [101, 99, 111, 119, 71, 39] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x13b66f280)) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x13224444809) (leaf 0xd2d9e33a))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0x2bd)) (leaf 0x79072)) (.fork (leaf 0x17e2dc59837) (leaf 0x106605262)))) (.fork (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x15e6b5568)) (leaf 0x1f63ac718cb)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12a824))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb355f2bc)) (.fork (leaf 0x1d63346588b) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x149e8c288)) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16626c49883) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xc214426811) (leaf 0xde19c27847)) (.fork (leaf 0x1aa334648c5) (leaf 0x111e1c268)))) (.fork (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x176ee62a2)) (leaf 0x1ea3945a875)) (.fork (leaf 0x1762b45582b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xea1cc29833) (leaf 0xc3d802fe)) (.fork (leaf 0x1a233c48851) (leaf 0x12fe5827a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 39 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(start h 6 (by decide))⟩,(filled h 56 (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(prev h 49 6 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 101 [102, 117, 69] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 43 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 98 [100, 102, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 56 6 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(prev h 5 5 (by decide))⟩,⟨(up h 104 [103, 72, 40] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1346614c0)) (leaf 0x1b635469893)) (.fork (leaf 0x1ea1d432855) (leaf 0x120890))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1548f8)) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1622b454831) (leaf 0xff5f725e)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x150e9a28c)) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ce35c648c7) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x14167b284)) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2b44688b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1322240c809)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1656c3584)) (leaf 0x1da3946686d)) (.fork (leaf 0x16a2b4528a3) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xb956b236)) (.fork (leaf 0x3b06e0d019a3284604c) (leaf 0x125e44274))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 37 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 45 7 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 99 [100, 107, 115] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 41 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 51 6 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 2 5 (by decide))⟩,⟨(low h 102 [101, 104, 110, 118, 70, 38] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x13a66d280)) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x18622c41803) (leaf 0xd159b244))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x2b5)) (leaf 0x6704e)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1318b2)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x14a864)) (leaf 0x1d239454869)) (.fork (leaf 0x13e25c4781f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xb155b2b4)) (.fork (leaf 0x1b6334658c3) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x148e8a288)) (leaf 0x1be35c6789f)) (.fork (leaf 0x1a22c448889) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xf61cc1d833)) (.fork (leaf 0x1aa324628c3) (leaf 0x110e1a268)))) (.fork (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1508f0)) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d22e454889) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x11e88c)) (.fork (leaf 0x1e2344678c9) (leaf 0x12de54278))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 39 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(start h 2 (by decide))⟩,(filled h 38 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 101 [102, 97, 109] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(inc h 43 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 98 [97, 100, 106] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 5 1 (by decide))⟩,⟨(up h 104 [103, 100, 120] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x13766727e)) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1ee1dc33837) (leaf 0xcd593242))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1887092ac)) (leaf 0x87)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1025fd260)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x156ea6290)) (leaf 0x1ce38c63867)) (.fork (leaf 0x1b627c4d893) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1d232463889) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x144e82286)) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x19e27c4780f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x10de14266)))) (.fork (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x14e8ec)) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ce2a4538a3) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x11d80a)) (.fork (leaf 0x3b86f0d019e3286304e) (leaf 0x129e4c276))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 38 5 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 61 6 (by decide))⟩,(forced h 2 1 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 47 5 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 100 [99, 116, 68] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 42 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 53 1 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 4 0 (by decide))⟩,⟨(low h 103 [104, 101, 99, 111, 119, 39] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x141852)) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19226444809) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1328b4)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1616bb296)) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x14227c4c821) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb5563234)) (.fork (leaf 0x1b633c6588b) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x14ce9228a)) (leaf 0x1d6394718c3)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12789e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xea1cc32863)) (.fork (leaf 0x1aa33462845) (leaf 0x113e2026a)))) (.fork (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1528f4)) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11f88e)) (.fork (leaf 0x1c234466891) (leaf 0x13e84c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 50 5 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 1 4 (by decide))⟩,⟨(up h 101 [103, 109, 69] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 44 6 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 98 [102, 106, 34] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 6 1 (by decide))⟩,⟨(up h 104 [102, 112, 72] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x2b76243848513d12b6e38f873295b30e4c56bc4430b1e10f256ac4350a612b4e2218591088127461c889d108812b4607a852a959f148c088807c959b23b450188ee9597148c086807c959314ac0858aa2958f0eac22c4ac5822a01f2561c07d0a452b064f6837708692afe2348a8a957b013414985229577212442c4ab99136280444e4ab392122aca55bc523022201e255ac57b04012a9e553891295672a9c4884ab1826a0e0429a49c18a4a0c0c4e08300955f0b4c4f64aad871a110254fc9b9153d2aae46481cd11952aa647e820f11fd2a9e4868a05121d2a962338440954714ac0668a9a95430f941f38542953f276c4f64a9d8882169c21d4a7194e214c254dc0f30a552a660a8814d13cd2a5e023827f0a61275e21c89d7087d2a5605081b695270c2c1888a7e952327cc16782f305952a3e1c98438951b03f42b780f6951711042cf843e9513112c27d843a950f0d741af8542950b0fa41f189ec9507086c0fd4a7f889229fa540c45f08b6150a538ca71086229fe22689ec94fb086c02580d694f714dc0fd895901ad29e603f808113d529de27c84eb040129d6070856701b929ce1ed852e94e314c421689db086129be0c0817f13cd29b6495893a945f28bc3e14a6b945e1f02534ca2f0f7d299e51787bc94cb28bc3dd4a2994521b82531ca290dbd298651486dc94bf28a436d4a5d94521b6250bca170da5296e50b86d094b3285c3674a57942e1b3252aca170d95286e50d86b494a7286c3594a5194361ac2527ca1b0d5d293650d86ac949728643294a4994321942523ca190c9d291650c864c948728943184a1f943e1882520ca1f0c3d28865108612942b28843084a2b8c0628ac50a85f4947f28ac2f84a3d8a360a0251dc51b04a928e62308532946f04cc1c18534946b27fc1ae835306cd28ce16082c30a8528c603c8522945f1edc4fa87b894231adc16c86b894170d0c1a28347069227b41ff84010a852836022804292a314b40aa895102b9286e35489f30d55285e36386c90146149a509c6b70ac61ae2507c6e30dca287605a852694531b544fd86d6944719f4036867e945b28b4347867d0cfe288c5168a2714321a3c51486430ca6199451686910cda19da511c6570abe1962514c67f0cfa18e42ad863a945b28b45148a190caa289c3238a230c6e287c3138a1d141e284c50b8a1b141a282c49c89370b6d282e50585c4941b28342e94a1b9436177250bca170bd5284e50985fa941f283c3054a1d943a1862514ca19144e289450f8a210cd219ac32b86590ca6190c32286390c7618cc31086131452285450885f30bea17bc2f189950bc128a630185fd0bfe01c45144a2d8cda19ea515ca2b0bbe27bc2f04a2b9422178a514c2a70a45286632489f90c95289e5128a230c6928965128a271432285450886050c0e17fc2f985f50bde178c4c985e0944f288430a4a25943e188a511ca231442287430b4a23943e1892510c60d13ee183a50fc61b13e2187250eca0f14321822507ca13141e17e2509ca17142617a250bca1b142e176a50dca1b143a24dc49a85b4943b282c2e14a1b941a174250cca0f142a17da507ca13141e179a509ca171426176250bca17143224d449985b29433282c2e04a17941a173a50aca0f14221792507ca13141e175a509ca13142a24cc49885b0942b282c2df4a13941a1732508ca0f0baa2844509892f125a16b2509ca0b0b75284650685c8941f283c5088931125e16ba508ca0b0b79283e2e58a0d8a3a171a505c5190b71282600485890015281e00485870015281600485850015280e004858300152806004857d001527fe0048573001527f60028553000d27ee0028551000d27e6002854f000d27de002854d000d27d6000854b000527ce0008549000527c60008547000527be0008545000527b628f851b0a7d27ae28e85190a7927a628d851f0a75279e28c851d0a71279626e800a93c711d400549e1874e001a4efc3a5000d27761d1800693b70e8400349d9873e001a4ebc39d000d27561cd800693a70e6400349d186d6000a4e7c369000527361b2800a93970bbc00349c985da001a4e3c2eb000d2716174800693870b9c00349c185ca001a4dfc2e3000d26f6164800293770b1c00149b98536001a4dbc299000d26d614b800693670a5400349b184ee000a4d7c275000526b61398002935709c400149a984de001a4d3c26d000d26961358006934709a400349a184ce001a4cfc265000d267613180069337098400349998492000a4cbc2470005265612280029327090c0014991800e0904002498f800e08fc002498d800e08f4002498b800e08ec0024989800e08e40024987800e08dc0024985800608d40004983800608cc0004981800608c4000497f800608bc000497d800608b4000497b800608ac0004979844200224bbc19d001125d60a4800492e7051c0024971828a00124b7c143000925b60a0800492d704fc0024969824a00024b3c12300012596090800092c7029c0024961814a00124afc05300092576028800492b7013c0024959808200024abc03f0001255601e800092a700e40024951806e00124a7c03500092536002801d000d252e002801b000d25260028019000d251e0028017000d25160028015000d250e0008013000525060008011000524fe000800f000524f6000800d0005) (q (ReplayFast.packedGroup 6 0x29ae3cb8a6a94d31e545344b338f22299a532cbdb14ca2ccc3c78a490f3d2cce59987ac97b71df45ecc76917af1d545eac741166f1cc451fc71d149b1c2452aca0f0de9297634c8b20941f2cb45078a5d14aa1aec34b8a4c941f283c3734b2d8d02290e32d866e948b17bc5224b298bda2912536ca6d1652290c4904b29965224a2536ca6d165a290c48f4b2d9652249a566cacd11d62cb44714acd959a23ca50aca1511d22cb44704a15959a23c2520ca4116562262520cab911452c9e5938b2b112d2c9e55c88a0949f293c5938b250fc12c9e59887ee949f2cbc3fe4a5794ae293c59287de949f2cc43f64a57965e1fea52cca5914ae2c943ee4a5796621faa52ccb2f0ff129865308a59164a1f6a52ccb310fd1298659787f6945f28bc5308a490f4d298659987b494d729ac5308a490f49298659987b294d329a45308a490f45298659987b094cf299c5308a490f41298659987ae94bf297c5308a510d7e296252fca0f0dd52c865908a5f14ae293c35e4b21941e1ba2522ca4516422c9c5208a15147e2cda5e9c2db0a512f46444888717a2221c0c8888897a328e42984bcf88e6148c0cd84710a5d2f364f880550096010a5e5c9f50256068c0934bc98982134c25f4ad18a562b442b580f8978f14a4198858d065d2f161008536978707ec29b4bc1840614da5dfc32d0a512ef6195852897770cc42944bb9861214925dbc1830a612ed64fa836c9407280c26f4a05940a142a5d9c9fd07512ec61eb852e940f281c1134baf80ce14825d6c9f905392eae2198530975310bc2984ba793ea049a5d2c4310a612806500847697470f4c2964ba187be14ba5cfc3dd0a5d2e761ec852e973728040cf4b99830a14c25cbc9fb05e12e5603485209727055429649ef93de007a5c8c1530a592e3e22c8532971b27f40a54b8b940607d25c4c0bf0a4d2e1e4fb803a93e727cc16549ff93fe047a5c2c15b0a592e0e0ab852c9703123c29a4b7f892214d25bec3050a492dee17f852496f30c1c2924b77860214925bac4930a692dce1e6852c96e30f442964b6f865214a25b6c48b0a692dae03b852296d307f429b4b6781f214aa5b2c0fb0a552a36546852a96c70ad42914b6193e209e25afc2b10a452d7615b852296b70acc2914a09941208a25acc1cf03a6150259cc535099a2be44f14a1f8052009c29682530a4929465288a1f0d3a1a7c34a86930cda148404385230cfa1a0c3388b390cae19645a7c2a30a65287e50f867d169e148433686711672195c02d865896af21a456f886a96ab0c5c53f4b5380f6148a59bcb370c01287e50f868695532aa44814b51955224025a7ca1f0d112c9e593862c96432c8431e4b4d879e14b25a5c529068e0cb25a4c82b02d220b25a3c76506961d9a5a2c869089e21aa5a1c9fd13d529263ce8a490f352d063b987750eca1d9c3ad85710ea52cfe41583eb10592cf605081be967714b40ae855502b128ae06f80d7037e25745784af395e6097c2914b1d950a2c744f64a238896111c2a14a198812102c541ca830a6d289e1db8a25849e0f32516c2f305f227a2524ca49145a046c2934a2d86c6148a524c10f0a55292e06a80d313cd286e0c4844f0a61285e4f7824a9453103c20689e8942720ac0b8882c966b2cd45098a29142e294c3628a1b149629245168a25144e286435286930d4e195c3368a230cae1a4c31480610a41288e31886451446196432b86950d2618e431d806b054a148a511c6530c821944333867714461a2a524ca490cc219b433a4a4b8cda292c33b868d145a1a9a509ca0f0ddd2cd63818701166a1bc450986f2966b294c3608a5b14c6288650786ec94a7294c5108a1f0d1a2cd4525867894431a8c50f86870cfa19fc35086950ac21a4a50fcb350cda19d259cca470cb92cd65238a490cc5291e5238b351672287c5108b3714552ce6593862e966b2c8431f4b37966e2cd429185fd04be17fa59bc52f0a4e17fc01985fc966b17f457985fe96671ea44ff87aa96631f8c4fe87e4965f14cc3f883c70fe52cae299889308d62242596cb2d165614d446f84cf11b92cb62968b2d165614d446e84d111bd2cb629288dd03ca237a595c8dd15d6237a554caa911fe2be447e4aa98a6a2aa447f8b0311f92aa655485369487246c503891c9653248c5048924949729243338a4b1642289c3214a4994922ca45938a4296532c843204b278c5214a43158a970a41283e3718a0f0a560bec3724b25964a1f5c09e87d4964b14bc3ea83970fad2c8e16b8328964318e455e863a963f27b44fc89ea93b314d44ec89d309152c761bb83d2963714bc1eb83df04b62c6c4f683ef0a852c6e1f68b1496330cbc2944b1785ae0cba58ac3f313d92c4e26284be962305ec1f5852c961f06840e681ba961b23240e888ca961714d4247859b09212c261938528960f05f40ba89ea960b1d943b383590a512c0e1068af90a692c060ff853695ff11fc24089e895fb0c0c2924a1d943a0bdc2954afb882214ca57cc4f70a512bde1ca844295eb0eec1e089e895e700c42934af18392072c4f54aef80ba017c4f34aed87fa100c4f649e3891a14d24e6c9cd13c6150a575c1e3099614b2574c52b022202a45464ae7838215940dd4ae59096108c4264ae3862a0c442a14aa991fa23fc55484ed0a612b861a7834d0a852b7e22b845313d9) (ReplayFast.packedGroup 6 0x2f966268be494bf2f4c52f4be197a62f82597cbd3189a2ca45974bd597a62ca45ea4a4996522f4c6268a491085283e5948bd3141d2fd65948bd317ae1dfa526cbd31652293252acbd31652295252ecbd31652297252dcbd31652296a51fcbd3165228fc3ae4a51948e2942595cc2d16552b366168acc942b30b450a4c3d987a2fd25f9cc3d17e52c9e5e88b2694832f444428a40990330f44544ab1987a22aa51bca37156214c263fc0af0162279a63ec0a101bd31ee5a0873d0e8d31e61ab835513d92ea65d48599174931de4158b1f10592a5e54b852898eb14ac0598c7382162d925dfc52b021a01645b34c0596522f4c3838a4c980330045c74a1784b2093450b4c4f9692207c3ff880898bf1c6462f83130a492cd6419883516921ffc59b49e1875a12fa510c37513c5291e5e98a4714421c1450889e1166928865108b349423317c3784c3d914a2e144534bd38d6e2f4c35b86b9187a28442944c3d813214925e9c53517a61ae2616cc2d0a4d2ca65948520989b31342988c3d189e14b25e8c52117a2301429649e194be2f825b0c29f05162d825afc5110a65274e0828c4716dd276e4ed89d308812ba6295805915d1265634a80870d2526ae4d5899513d1275614f82a113d1277e4ef89d508752a464f48add05c22a425adc52513d228b416789a2934f26744d38b5a932726544c98b5e947b14d429689ed147a0de44f08ba295d72bac29a49c396de270c5df4ba782762e9a638c16b13d526ce10d8204987714ac0858c3a987310e461c8443136627b2637caab119931b61b78bb498d71c64064871a98d314a41a3827d1779319e294835d06862f1a522c85110c221ba5dec529177a164c5df4a5b8cda296a623c101188e14a2594cb29143e2912632c8331012207a631c719061e1c6a630c8c9095e232a62fc71901821c6a617cc2f0a5d2b5e53f8ad715160e3c14389ec98bb06ec2bb81be935309444d48b7098b71494168830f16f131662268287087d315e39f874698ab0fa45b84c53945a27ca539c1f10a4d2e762978b9d0b3a29ca628c529068a2c62627c7c515621f1a602c887180a2222626c7c5146e1f1a614c1c71851312e3b283550ecd312608180ff0a8127ce16689f298830d0c6204c4785ae149258bc1010a4a041458b8528963314a4082810116320b442924c458d2a1a4c046809313d527164e28b1896d72dac2914c43822607b45044b6b82222daa620c3490a8530fe4318872987b1f1460887c6987702cc54d4b7b9342266c5ad4c318a4a30c42928b7b0a5530e6297838d0886277c5d04c35986a29fc21f4c378a5e2a144f6838d174130d62c88289183d268e5bb89a316f130ce26084c70a8530c62c98afc985f0e5426c8ba09437286c4f54c2d91ca07c44734c2b965628545538b5114c62acc5364ae995d214aa614c1c50a812ba60808ae8984f0d1c4f64c258e8e1d6a5bdcb7b16fa041450e8a8c96e314b412884c9169b2d342cc8b70984709f421b4c21838a079c0df4c1f94fe27b41c68442983b278c4e28b74983714ac54d856916cd26a64d48afc983314941688bc7138e2de450e8ac8982f14b42618ac186fa2dcc4d28ba294e314c45388a7f04fa2b0260ac28d16c1304e29580ff02122d9a57cc4f915f214c24dbcb6f136e2c62608ca37026214c258acb1506aa0d5c6084b1586a60d5c1ac8355162a150a608c3f513d9303e04b80950a8130360d281a313cd2e1624481b10a6d2e0e5c18575170928f629a8b7516fe0de416a89ec93bb2dfc4ee89e2981314c46048a3c963b2c742964c0b894a129c4f64c09808e1482603c1af035a279a57ccaf9041e14d2602c19308ca14c2601c391176930066008461032214c2600c4630a5928de51b837f0a592ffe427885e97fb20bc4214b37900a206a598c80510412cce5998b3097b71dac3bf4a678ed61e12532c7430ead29863a1875c949b29343994bd98dee1c42507ca0f0e152c9637b870a94932cbc5248830965f2cbc592881c965f2cbc5ec8a6114ca1f32597cb2f100d2f665ec8a6717b61e4a5eccbd717b21e025ebcbd517ae1db25eaca3f17aa1d6251fca3f166e1d1251fca4d147e1cd2526ca55149a1c8252aca0f14aa1c32506c9f1128229bc5064a0f94ba283c37c4bdd93e2017402280cb00852c7e0be83f107ee05d458f4aa989b60e22521c509070d2cb62848282964304740764a5b94b61a0c5908b2d0d35297652d8a5d14861a12566cacd15512cae5958bdc97f723144694bf9918e23425fbc8c511a12fd645688ba97e722b445c4bf1910629025f7c86710ed2fb6424885a97d7209c41d4be9905220ea5f3c82910792f965278810945f1e245174be38ec61dda529c7630ef1294639d874e966b2cd43954a47966a1ca252dca5b148e197a52dc65b0ce529b648a8a6c94c7245448c4be197c21c52510cbe10e252cd65f08b350e2d297e52f86fa97c32f845108a6314b6294452986c297c3297c37f4bdf94be1bf2536c91714d92a9e4858aa6955323ec5544bdd91f22aa25a8c8f716a12b3646d8acc965723645664a1591ae2852520c88f14812c9e4468b269573222c55c8b2b11292ae655c889e94932064592cb2f1005293e3e98a4e94af1f4452b4a598f9e2962598c7cb14c12cbe5328b2f16621f2459287d896632cc43f34b2f965e1fd2517c799145d))) (q (ReplayFast.packedGroup 6 0x14bc40b8b49138930b6415882d19b630b2652cd07194a2f5a693c81f1a4134960478c9894d71e1c5354d238e46340a5b0c27b16c134864198d069a3f27ec4dd4b6186362d825c6c165171934761a28b9699172fdc4318c8a9a372b6c3a44cf995b6299259acb351a0d322e6458cf89a3322cc4308cb097671e0c52c4c6598ca341a61bc52f14fe30dc4f68a850b3a0ddc5d94d1785a22f1a68ac4f309e2150a689cb490ffd271659b89c49a230dc46424c9b96ee26ac64d4a07820606545034d0f86320c6c4f44987930e29fc1438abe9a1b11345d44a4995ea2922591c52909ea2c8a685c76501d21d9a636c38b18d9307e2378c1e9a130d4c2a14bfd8a5213d416b8c9a98cb205c297852d10022d2463249ad935a27a2601c37518052cd640b852f1016207c59a4cf18a6a0dec67849f993f227b2616c3f113d93016299840508ce2e3a559c39508de0a44283895296a32d445594ce78a6e081c10b8bc499ef33dc6738c0499f333e461649c5938a2ff2594cce719ee2ca25f6c9c517d92aee4e28aba97ab339c67b8bd4941f339c5074bf599ce33dc5fa4a4d99ce33dc5264a5599ce295252dcce714b52b6e67b8ada947f33dc6738a3e94a333dc5284a4799ee291c39d8750954f33e45534ab399f22aca683c9c51089341667b87389a0733dc39b4d01938a211a524c52f08de09745d84bc18a6e2f042b68b68984f0d146134b2f99ee27146738b2f17fa33ec5244a6794ce296267fc4c514d133f61be8ce099f72054652881699f3241410f8906938b20fc29984191081272e4e589c499ef1cb4558872e98f71d4c3af8c7a99c714dc6718bc299eb32244604cf387720efc4f44ad595022b52678c535094a2dd25edcbdb166533be3b280e70ecd33b667385230cfe265452a4ceb887a169421d4ce993d2324c5da4a5d94ba339e32b8b4f0cb133663a4875b19b12ac60678ab10a553396640882299c715fc5804ce18a62117456a4a698b4212fa583c82b160e20b24e1ca590ede1e0a615c82b185620b25a5cb4b1385296652c8a68966729645994a6b94b229aa517ca59145d2cbe52c8b2e949329645244a9b8a56042c54d4c758a56088c63a4c578142070a5b5c523005e2daa5a0c77316822d1c62b4b1d8a5a2a1458e8251169930ee63c852898eb14ac63a855d1875337e38c83170e3533761c6844915a5312e625852899b720ac1fb882c99b31dc439e8a64995b268c6568b7898e3109c2128b6c99af11a466b4a13905620b45098c7099af14cc4ea89e9076a2e3a66acbb90b162de2563c53308ba2b1a60fcc59183d334e4fe89ec92c3043406e896101ad28062238a00958f14cc2338ac699a314442994ccf94e6136454a4ccd8a5602d45644ccb80922d4a664c31f064227a2576c82b15da20b2527c1ef152930f6080852509ea274a52cc78d198a1e2a5f0cbe10e0e1c3a5ccc53505ae0df45b685a913c526ee15f82c513d926c64d889bb13d125b61c8825d13d125ae4b5896d173125c64ba897117312a5610d8a94991b32345064ab1863a14a24a9c4390b4610ea4a7c94f12a62e224e1c9c313d928a61b88a291769294e53f89ed071e110a502c4ef14092f8e5f18a530eca1d9c3af85710ea52efe0668bbe983330642944a4194822ac25f9ca4117e529a65348a5897c32f843934ab1956230f2626cab1116d2ae655c886d10f9295e52b8c4d149e204a663ca57101d320652b880c95732ae46404b2791022c9a662ccc5020e1482662c52506c214a260ac40504f63052661c101020a311c5bc4cc1820204146238b76944f289c2964b3d84362cf2506c93d1419324657c8210952326145484ba7835a2e9a615c3f1160e0fdc6154b0d9192232c5868c9096cb2d942954ba9975214c25a6cb4d0a592e0e5c1852c9607328c58184e1160132fe608851b0709317e62f871a97b32f4c5ec4cbd878a0f0c4f44cbb83c2077c2a04cb98a6a139c4ee4cb786fa14b265ac87f164d32ce5c2848316d127be01689ee936703344d94b6f835206ac4f34c9b8a52326c5b749d38a520d8416b8c9b13a5327664e8534952326044be831915212d3e5a7852097a32f445f94b1190022022654cca916221502655ccab168a14c2579caf30a4d2d4e2918b530aae2b0a658c86f195f320443d8ab8956f148c0178ab696ab1c6438d8c6316a932b64e489ec995721a40c5886a962320ac588882c995320b4415816d02f2329e2978b3f0a593296415857910592c46588816f0a5d328e112852b0a2e14ca57ccaf90a5132860e5809f18b9327e05580ad13cd327616b84c513c5326e2cb8b08993330a4045809115e1325e3ad876e94bb14843368a5c992b11b4291496f836e25bc0df4c938826105c4f44ba782fe04a40a68ba696cb2d942ae8a9a9923075c2a04c8f8eca31e43b34c8d80aa015c4f34c8b90e6233443f88c1164e322655888b4990f2af421c4a3788ce10e2608cc11146e14b254bca970a4132161c98bb49907037c2ac80da95ef119c57b4b4f80b62d3c2914bd7902a14bc4198835167e200459b4c15853e30525efc52505ae13145bb4af380662bcc2974bf1872e04f42974a5d94b629744ca867c967314d41b98b38985727ec4f64c2d985a30aa5e8cbd117e12ae65e88ab897a72f4c5ef4b33989a2cca52ccc4d14b12ca65e98b2917ae1e1252bcc4d14ad) (q (ReplayFast.packedGroup 6 0x267c5d84bad84fa0d1c2268bac97fb14a413e8bfc9a5b34b46528d209597148c02c8a79159528260cc81eb1411365e1288c309b2b04ec5274d9388f22c4a6c8c4e914c5363e5f08a5d17a53636662835b16cd30ee4c88c3a9a27205c2978be717d6344c6404d8b966a21426c4cb4114d5361e15e8bac9b0b31fc54d4a45995e31945224d07957a2a925f4c39319d1357e6af8868946f0e5451b4a1b8272072450d4be797ce2fa467d8822964b29745924a0589fa28125bacb750a6931ce0668c72936706844d94d7788ce0e4421c4b31966235da693c52f102a2cfc6934d779aee341a6c1c537019a35fa5d0c533169e101456349f999be27e24cfc99f17413606148846913ad35fe29b821b156935f6060830f0a492e060f98a0896eb2dd42ca8b8093b7276c65f4957980e255c69f4d5f9abe21aa6bdccef1a552d0e6778b43191d35e60ee81e903b535265498d489aef33ec6904d75903e348e6908d23105935c66858d709ae7087c27f8ce2996f093c65b4d71991e27dc67789ea9adf14d423c8c9c9adb14cc22e8d329a3b0b4468e4bed984e29fc5f689ec9a2312146884d6b851211342224d6997c229745e9493f80be008449f4a0b8522141c505495f945a2b74534495b92b6257c06c49f998c627e4635494f8a4e07b4050894e943b0bd450e8a9b0a4d2bd626c8af5097d359e4f4839119d132ae5ab89f71955353e292853505ae13146b18a2d1a9d2b0e53f838d080a2b0a6b2c21f0a022ad26b1c53505ae13144ee4baf8a422ebc5ca8a1f1981328610d81a1194134962628cc2928b14ac63f8ac893df252463b4d239a42341c1f8882a9383331408089c098070eec6014a638a6e298c580498d931e26344ca8b330a4528ee2908a1f14752b5656a853099e333c429249a7934e1492533ca670a5135566aa852498a726046294a4d949a348a49fc93f13dd2abe5578524944f16ac5134d3d9a7a1492524c97b1491343668685309a23101c6884cfd99fa14c255ac537156a2f0a5e6c18117992f2e0a68bca945325fc5144cab995621a24a3c947128a31aa4a4c94d129231aa670cce10a612eae5d5852c95632ac410e84e3178526b624c8438937b26f44d64a1b8382159c0de4c1198222eda655c86b1956286a64ccc991a4a02245784c5385ba314a524c52f09b229225e6c04517992f2e09d8bca96472c8c2944aeb89a22baa6b0c86b10d20d741af8d5e96d3328c2888b689abf114422a854299af25fc4bd897d19ae14ca6aec21d0a022f0a64fc27b1779355e6ab89ea9587119c5694c87990e2b0a505c469151d2b565118ad4939726dc4e589ec963b14b41d58b1c988331041fc8a0a983714ac5778c1b01aa327a4f7cc7f13dd2d063a38c7b0ec22d0264fc52b0202327a697c52f08ce0ef41ca8bb099ff287467f4a3f825e061a691ca5d17a61c3c6918749147e34bc2944d5b957a10fa533cbd514cd35663a98bf4988b1ffc6224d39970a068469c4d4d8a5209ec5fe4b2988d22ca2635c7190e36149c6358d4c981b30345734b99973214d2620cc4107f6282a65bc52d099a32da6abcaf102720702678c9a319e12c8e13d8b22990b11ec6424d558a6a14a45fe82d709ea09f458589dd1959354e2758a7095832b0429649a78896269a6a8ccad09292e6627a8b98955f14a41688b79138e2f1a678c53518162dfc6788aae9a9f32b45bf4b998a6a13345cc4d4d818a27aa6a5cc6319be294a5ebcbdb17ae214a4ecc9d91959269e2238a7f04a2269a512c52d076a28926a4c30d1445351e08a8d3e9a8b28446914d43842a02740ea81c2973702145cd49a795c62bf25bdcb7b134e2df2513ca2715fd350650b89e89a7f086c05080d698af086c62b4c7d843631f264bcc971765332e291807f1995317604e81cb18b927ce16f89f29a7b14d44c6899105a632b45b64c8d99023232676c5210cda33b269dc8371a0129665ed8b470a512dce59f8800996f32dc5b94c458a5e205459f89c496530a4421f4d2d8a5e205c5a48d26992b14cc02c8c9494cf299c6968b289a1b09f46864b2790de2c9a5e0ccc710452e3e4388b26979b03445e64c23889a308a64acb4f192a2e3a642c375190929b64e38a7e954f2a9c5364b338d2a26ec3494bed84fa0a245d64a638b022da2601c47f1805295e52d8b24991b208c59bc8371a0931ce29580a918e5336e34a8c0f0d25341e6908d0719b62cdc6478bda97571ffc5988d211a0e2cfc40b8b3694fb034453e4ce188ba33842c68baa928711342204a7d822a29f264fcc9f151925064a08943191928a61d78985145128be5178a5697cb28bc5f24aa7954e298a680cd0117d926c668088569a0b340442a4be197c23412681c7251a05300e2038c02977f2efc2954b61881e2d824ccc999136134d669a8b3296df2dbc5e04d2b8d2a1a4c6958c4497eb2fd45994cd981ae257406f4d2f9a5e3362645c85d19152ca65948a589a7314d4261837d13c53426299845d08d234c25e0c20b14de2f02617c467185d2926297839514912c163b28767160a3422659c4790a6a082c5378cb29a6f2dbc5e04adb95b629824c3c98d130d34a64258d289a6b1cf45fa4d338a6611a44ea8d318a6616845c74d07906a341a697cd2d0edd347e34a86931a3e3112696cb470ea534ae4fe89ba9a5329146574c4d989a23025ebc8010a5a) (ReplayFast.packedGroup 6 0x79c5c54d4594de35146b2841b0856298c61a820b1a7932ae2918059032e021455b4c61996227a2657c5330a2232ba637cc071b0532be5668523195e14ac02c8ac90a2a14ca657c5230a622f34566852b019a14cc05780b114de301c28a8a8297f721845ff8b8e96eb217445e886116ea32d467a8bfb195e31ba5c7c8bd171e33d45fd8b2b154e2d4450a88cd119e23244658c61117e07646554ab9817602f40db4cab916632ac55c4d978a4a14d426282d7198a03bc66089a31b22093c4e98cd506e60de46878c27162d335629a84c505ae32745b68b85090211fc57f89bd1aba324c14789d7139533ae2218ceb179e335256fc52508aa2b7c2288ae31b2d3586105852b14fa26cc0bf89449abf14946af8d61165e0c446cb4d4997ee3522657c8bd119a233c46488cb18c222fc0ec8cae93d322c44f44c77900222c463b8c25187e202465a8d751a312ad6425821b15692fa619f834108712b1656289e6942f32f453f841d142e2b745f44a3f841628fa644c21b13ee2bc459e8ae714e62fc44cf4acd8a2614ca66acabd16d531be5958c6e93d322cc4f44d4996562334637cc6f154d269e29289a705a2352466a4c6f942a2d4268cc8511a3227a6458853513d231bc50a8b51154e2b345558c8896e720542978beb16e63202597c52516ae329c5974ab990de2ae2644cc8917f127a664488c296eb219443a4b2b91ea2caa5a8c8f516a1307660e852c935326a42964b0b96162dd25f4cbe913d12abe5578534984b30942944cf797b233da4c5c98b158524f649e893e989f313c6354bd994ba2f625d9c4d913c126a626489a8950b14b41d68a8513d92dc629180810056321a62ec1ef18b92a165428b7096b32d644284cef938633bc5d94a0f8a5e0eb45428b9c9b2b06b46ca4d4588ce14ca653cb570616329a693c52d0ffe349a557c37b095a2db25cfc52f08de2e7a4dbc9a3136e2abc4f64d2f9a5e14ba504c2190232282253ec0a114f9279e6038d9513cd2dd65ba8b7e973b14bc5ce8b9f17e2333a58ec52d09922c72646c7ff0a5a14bc40a8b3f19192c76296845d1639349e4048d26964303ac5908212971705cc5c54bd397a61c3c6a28a0f1422342a66fcc6319be334a67dcbe719f626c24c7cd211a5a263c4a68d1f14b131ae40a852f178231aa696c80b103e34b24c4c76713121d924a6c94d1296284a4c7c98f13222bb2635cb3716e62d0a6a2cd4514b92e8e5d1852c99a7334c6354cef99de312c6958a0e947b2e9c4b54c2f985e14ba5fac66d164a148467c8bf4972f141c1478b96991723d46454ac1970a11f455a4c1d89ea0df460e845d080a2b046118a3c96632f6c5984c1195b62eca583c753160d28465ec8a111a35342e3ad8d0a9aa714c42048d5296eb2dd457c8c109a6f14dc1058d3698bb31746ab4ca7994e2d5a5dbc531031e01145db4c4f9782313a685c9c31a162eca612c7531849266e1868a02968720246b34c778ea620046728c771686318c5d98808933b26744cd8afc960f346c5834ca7861a357a6b3cd6716852cbe1688cd4984b1cf46128bb31a16270a5dbc531025e082c5db4961819a25824f7ca6517b6200429689c513de2cba682c767064a14a2683ca7f1a0d32be65788b2989f2cdc6278d04960f1d6c5d94c2d843208542a04b8382d22e0a6a9cd530a6134be26c8d2e9af3069c6bc4d3597b6342c69a4c39987214ba6c8caf91b212bb65768c2d0a5a2d242974a1394262c1c6534d019a7633ec6804b43966e341467dccfb103d2b16291804b005e29e402a8ac492d724fc4f3494f8a5a05944a74d03998a35525acc9c318c925d64ba8b5894bb2974681870716492526148894897671cf429489c317662d1c3a98cf892e325c44b581b893270cdc4c98d0e9627338c5e18535170a2c4a64bca1d1b2530e62338c38995f32bc655886e973733e45088a6492e733146238b0892870a1c4a14cb7996e14b263dca6118f52d665ac897317352526237895297470df422e8ba2972f105c51b4ae1888e288c570830b172d2e360968b8c98ef20042968b371a0a31dc40f894919de202468d8c9694b7296c681870714ad29465288b42948f291c5308be3145d256e5238a6117c631ec4ad4d05907234124d8c8391361340641c8d0097cf20dc4d84cc7998e2f9a6b3ccc7104932066408be697671dc45d94be197c21d2a530cbe10e99291e5f08a4699ef33dc5304a6599ee29925ecccf70e91297652e8bd897a729745e94a5b94b62f62605c4cd181536166c2852a9af3053c6bc4cf399e6359a526ca4d14cd35de2098d7698e731cc2954ac393222b0a49fc151127d314e4c28c52975b0a245d64d1187623442524c97d149132162038c849313262461d4c0b85ae302c1be84f509292d0e5f18b42945f28bc39e8d889b1f363c3bd8be50e9a28bc535873d1681256e5358a2e96873624517494794b62f4a685cd0b128e337c5a1494f825a2cea5f2ca470e9a2f8a6b4cd690a2614ca6b4cd690ef62f945238be30e7a1d2a52ccbd514b13116622852c9a47205440f852f1a4634b43ff4c999932149c08b80a1129e256c5784cd599aa149261cc99f1871321e5188bcf190d2e0608c81991701296652c8d589997148c02c810d1995333e667852695b3101c56c4b77943e00945bb4d7b852211a421c4bf597b62fd46258d7a933f)))) (q (q (ReplayFast.packedGroup 6 0x2b844258b37187e32d44f48cb110c2214463289c30cda33da676cacd0a4614ac02c8aaf195e14cc2028a51183a2efc6578acd0a462ba42928b550cfe1bc452d8d8f0ef6251c530852b0e7a2d045358d13102e14d455788b1127a02bc43c80b311aa02d45a48747168a217466280ef15c2212c55d8bef17a2269c4008ce5166e30fc65a89e9196221844288c6519da30424b5ca7d019a2efc609896b020604ec6148c56983b02d40598c1d19d6127c25f4a1b818631226c9caaf0a462b3429580b3016a14cc2d0850f0a1a2ba402c8caf080a294429282d7098a364c2698c5d183b12842518cea98bb1494511835d15262de2528cca314a214b45668aaf0a660ecc291852b00b231745748525099232bc60e8acd0a4614ac02c811115462b342958aaf015e02c450d4c1d8a6a307423f84b70a5a0df427a84c908ba14342878ba3144a289c6208d0f193d286e0d081ef143632845624a51959a14ac557852300b2328c62e8aaf0a4614cc287850d0a2216846518caf159a2ba4295811100b2294446a80b31af212ec25e84b31a062a3262ec52b14fa03346ca8d8494a32d1c6578b4510ba148c5578a0916922b34295877b0cfe2ba43788a5b128e298439e8b4114d6294445e8cab0a4a044402c899518ba14d445784c50cda33dc4e18cc717962b342918ae90a4a317429a84c50a5614cc657811100b2262c4df8acd019a14aa5e5c817178234ec5f78bcb16ca2d9c6c680b5020603fc6a68d5519822c3457f8879049e2f446328be719152f2e56680cd0a5531765578acd18ba2b342958aaf0342148c50481ef1956044402c8b67020603fc6148b3c98bb06842918a090a5624f40f78cab005e044402c8a4b18ba04ec5e5808102ce008c0fc8b8715ce06dc06381c7016e31245464c5d8342148c504852b127a07bc655811100b2292c09d8bcb03f207dc62e8ae7036e01fc0e381c516a631244ae8a8d016e27fc6148cbb140d2b861058a6f14c526fe29282d7159a14ac5b28d8d016a2ff44d1899916f232b461389ed180a0c3418589bf15c22812557cca3155d2ab62248aac9333300c59183191332149416b84f5098a300c64d49b798062c8e29282d709ea2c8c4db4d6b872a119c6b54c61996a21846304aaf959a14ac291805902222abc0598aa2955f2b34291852b00b20444551852f155e1364566852315d2149454585110a652a2e5458acd0a5602d42978aaf09b232bc2918ae90a4a044402c8d6115f614cc6978467019a36344cb8acd0a462ba4292852b00b204446578aaf0a5e13640588d61015e14cc1de8d2f15e630bc0668d8d16ce02d46c988b110f221745a2867f0de2296c6c7877b128e298439e8b4114d62dcc537884b15762fbc5e8839508ce267c57d88d5132a30e429784670a0e262c61a8a37184e0b4419d8bc698731d4c61c86f114b61d1c3ad894714c22d0453588151312270c6358c3f196a27a4658886110a234b45ed866d14c930e661c8d0713fa087c4b08acf15962e1458f806300ca04b425f84c9172127f633f8acd0a462ba43788a5b0a560164088873d0e8e1d4c3ad8aaf0a4a02d429784d9077a364c458885d195e2d146c7877b128e29845a08a6b16e6212c55d8bef17a20e54233899f1a5e2bcc46a8815132a30e4683821f01ae25845678a77016e29e4383871913fa19b46768bd513da343463b49978a5a13246888ac70a1a143c4cb89a7135e257a545c53508f233fc2994d17868a345a4d7c9af15152e465758b909ac3358456680cd0a55358610d8ce2955f2abc2888532955f2b3429585230222016455780b3154526de2928a2d098a26da557caaf0a6a06842978caf159a148c57485250a56044402c8d61159a148c295805902222a045514d6194fa35840668ac9199a2efc60980a104362a0c50c8c7f0162040c66c8a77178a259c4b489650a662a546678c0d15722c3c1de846703da02e40d98af1193232246148a3112ee2e1c59d8a1f099234344e08c3695032b342918a81177d2c4669d8d01167e2c42540cacd0a5602c40578b47195e2d1442e8aaf0a6a2aac45888d5117a19fc2918ae90de2296c6c7877b128e298439e8b4114d62dcc4ca80ef150229bc43c884b15762fbc5e88bf716562a9c5a88a15119a33d465a8c3f18d6270c3368cf6950306845414aaf959a148c295805902222a8c566852315d214942628caf0a560164088852f016a2abc06a8a7d16ce363461e8a8119852abe5668523177e2b3429580b1180e31fc05a852315d214942628caf09ea0b5c0888cc5020603fc07789a3155e2b342918ae90a4a131429580b505ae33144d18cc3198203bc07f8103195e2d1442e8c7f13ea02c460380af09ea235433f86f114b6363c3bd894714c2016439e8b4114d62dcc40a852f132a2d1c61e8bfd0cda2a5c67b89c31a8a212c55d8c6b17de30fc2998405077a119c4c589b713da0c64687870713f6318c6be8c9b049e29645ea852d1002202c6918c0110a22ebc430807f0102021453c8b27185604dc52089c517fe2e3c61688ae955f351c63e80a10436360c5418049178a259c4bc81bb036a258c5578c9118f22c82540cc030a4a2ff426282d7134613d429983bd131626dc6568c2713da0c64185830d193630142878421140b28145404c4d96ea32c44578c4d15563522616caf115ce086410a8c2d1976) (q (ReplayFast.packedGroup 6 0x14ac08580cd162e14940548ca316c92c5e566852b019a31d4085852f0a662c5c2888a730a6a328c5db4b17959a14ac066810b162e02a46518b64962f2b3429580cd0a6614c458b8535034235fa5dbc52b019a042c2988b6514a202c45378bb71a6d29ce26c847919fe328c5b24d7f994614446bf4b17898a0b5c4268acd0ef62ba433e8947162e1bc452d895b18f629ac5b98abb0a560334085821b014231d446a87530a6614c40c788150a5e21746578ca30a2214342878b651afe294456080b5016206844ab8cff180e29bc4578ad11b1a29cc383804516061cf46608cc31346295c5858971193a358c65389c9184a35c44fc8d1f07962fbc6278cf9187e2f6c5f98d2d0cda21444f78bfa962f328c58b4d1b94b6295c68d8adb138614bc2378815131e207c404880107922e7258bcacd162e1494295810118e52c5e58b85350a6614c44a2897b162e14d44a28acd19aa2a6a4bdcacd0a56017c4bd810b14a125ee0d0820b14de2da266acacd0a5614cc29880af016214445704945959a03342954b17962e2b34295810118e52c5e29985110a622b342958b1700be01746374b17959a33345668531162e05fc0c08944962f2c5c66a8acd15a2331429585330a2232bc148852f0a622ba42378d9114c6274c105897b198a343c5bd83351aed2c5e66a8acd15a2331426282d7134614ac2998caf0a622c5c0bf818112892c5e28882910a5e0ef42378d9114c62c5c1058c27071a358c5c284811aca275c4ef8c9304ba2e7a66acacd019a14aa5bdc9d3098a0b5c6608b7b19aa0f2c51d8257165a290c4e88983082e276a4e8caff181227744dc89d1197d25ee28882910a6214bc237897b12fe0a8412e8b5d136a353c5c28d8295d332bc297846f159a14ac02c811115d22efc1ca84d9179a14cc1de8d2f080a267c15782ad130e2afc5568439151227b42818ca318092f365df8acd15d2149429580590a5e14c429980cd179a31d428883bd0a5e13646518c96980b14941688447159a14ac0668ccd1b1a3014210841f1612271c1a88c3316f1325e29580cd1592251464b80b102fe34dc29a4bbf99462b34295811100b232bc5df8acd0a56016408889b315452efe53e80cd15922efc60980a1043631fc6a38c7d020633640d6806f00e601d46218533133233444b38bc515ce2a544bc896303ce02e4624818d12ea27ac0118b86933314445414b8782ee2e1a4d9ccaf052226cc5668ae90a56016408888bd0a4a14bc23780b3016a23542998405077a2d844c589990a6a22c40d08aab136e36345f083190142086c19e8339066e252462c8d7716522fc44b68d4113aa34cc2258b0f173a27b415c845f0a1e34744f289cc97c314bc4c58b450de2297c39e8be10a4a11bc40a885d0ef6345c60f821f0a02359453b884b18d221e457689ed04b629746c78b4117d629ac55d8bef17a22fdc5958aa716a228544668cf5196a30fc59b8ce5141e200260fc5251a2e2d841de8405052235dc5948c1f0896111c6a0897d059e2d6c633850f186535064ea8d40936f03342954999936614bc299898b077a1014566852b016a32bc148805902222ba4292846f05ae13146018999159a0334295499996ce363408180ff187a2ff44cc89b713462a5c6568c011a1e27b45d7825d13f6316c03f80870102021415c8a79066a25245948bf118e2068461649b3959a14ac02c811115462b342958531016202d40c7805915d2149465789b30a6a131455781ad180e292c022894100de2eba557cacd0a5614cc2888d830a6126ce566852b0222294429880b114de14ac10589b294a314ac05780d316c932be6518acd0a56148c088805915462b342918ae90a4a32bc5288aaf0a6610146c9852d08ba0ecc60b88b10cfe1bc452d8d8f0ef6251c530852b00b2044439e8b4114d61ffc6408b9909921d1c5a2885d016602d405780b111aa1444286850f1996148c5668ceb177d332e3a980cd177e304c6658b530eb63634081884b1352269c55d8ce117de0ddc64789c310122d0c61f8bf3183a2b342918ae90a4a1324657853314a2143c286852b00b204440668d8d134e2efc5cc845d1a2210145d981a10436121c53b8a7117522b1c4d589c0983b205c40f8c1d043e2e0443c8cb51a5234845098ca9013603946414c1d8a46016460e4ceb94a2141c5668aaf0a66148c57485251b2614b4264852b076602d4287850d195e34442028059198a26a44d38ceb156e0e3c0438bed183227041278d0e982f14b427a847906fa305c6118c0a9a5314d45a98d2913d1364e566852b0a4601640888d9315452d4e5e68b6e956f148c0888ab716a62f3c6ad4d939b2614d4566852b015e2abc655852300b207bc50481a112d6364c2918acd0a661684287850d0a222ba45288525168e141c6768a510a0e2b342918ae90a4a2a446c9853503422abc50481ef0a5602d405985330a1e143449e8caf080a32ac017811100b2119c5cb8395146e2bdc6b58b71190e2af42258447089e01fc0418b6b15e205840b1815f171a27ac4fd809d1a86294c65d8ae315ea132459d812b14962d9c50d8b8895eb149457a8c31049a2b72676cced09922efc4588aaf0a462b34295893d015e21e46578b4510ba2d2433f8ae90de2296c6c7877b128e298439e8b4114d6344c40b880119ca34ec5f78bd10a6a02cc46a899501de) (ReplayFast.packedGroup 6 0x14c459f853308d23224566852b016a02a4057856b0a4a314429a8d9105ae13144e98413174e2b3429580a9167e14cc6578c8918a202c405780b508d2365c568805d13cd2e9e2968ba7031e28f45778a0d12aa2b446c68cc113462ddc5ca806f04362b0458589dd1326272a4e9c531167e14cc566852b195e322462885350152149426282d71b2215ac05780b5052211a44e98acd0a5602a459f8533195e322462880b1015e02d42348d9715a201744f349d38a5a2e9c0c78a3d15de27c4506895515a236344e98d251982268c5bb8b9500de2ca410f8ac1161627744f189c913962a7c4dd8319066a2b4c5b189cf13552ca62928535098a2ca46c089b9181232b41428b7f16da2aa423f8cbe98a314c40d0820b16d133166628c5113d92cfe56680cd0a553226657852f159a14ac644852d167e29242998a730a4a04046518c7294e732bc566852b0992042c0668c750a2229cc29a8ca314a2333402f8ba100ba2dbc2984ccd8a56033463a84d9199a32cc4f08487192532ce29580cd18ea042c26c8ac9199a294405889e1090e12146598d6d0a612cfe2978c890a5a0eb4566852b194614cc59f845d080a325462a80a9159131562978533191214b459f845d159a14ac1d68405192a143c2868511194632bc29284c918aa2a942978c89167e149429684c90a661174566852b075a101464a850f0a1a328c657846f16c2300c29a81a119ba2b34066852a99bb2b446628cdd063235b41c88a28954b042c0668c7504362b246668a511b1a34fc05889a7157a2a945f8839115c213d416b8cfd1a7235fa570c53503422b8453b8ccf14e22e9466b8a69137a3062514cad3145212e44d34c558a5a0eb462a4c03880a14b422e83ad09ea300c1be8cb715fe33cc6118d0f18a62c7259fc5330a1e14342888ca30a5e32242968b3f102a2174566877b0a5614c44268a6319462b342958adf020231ca56fcadf19462b34295899b02162d92531c7530216033463a8d7f16ca294446a8b85034206b405a80a9016229bc29a88af18fe2bbc29286f114c6364426189f114fa29746af8d8d0e7a0b5c52f8b391ac61c1c33e895b18f6353c4d18c8f0cda295c5f58a6b131a30945cd8abb191a349c5ed8bef187e21446228bf317f5266e2978c890a5a2b34657853315be14c42888ca308de14ac05a80af016229bc5708d9715a201746374adf959a03342954d5f8a4a1324434886b1abe2b7c26a83e70956266a66ec46f19ba14b42648291075a345c542827d18b2250c1a38bad089a31a415d8d871776087c27e850517e213cc68a8aa115ce13545a681cd05fa280a4f6c9ed13722d2a644cacd0a56042c0668c89162e2b34657898b15d219f43bd89470a5e2acc29580a90de2296c4ad8c7b14d62dcc299810b019a31d42928a73116214d43838a570a2202c40578405130e0ef446a875309b22d1440a885d194614342878b6714de21e44258c4f0a5e0e542378c5f18c6352c27d8b1a989f2aec5838bef189e2f4461f8cb513d232c443088511a5a1cf45fa4b678436338a644cca316c9262e566852b021603344c58c890e7a2d9c3a98ae90cfa2b3429580a90de2296c3a3875b0a661444651877b128e256c63d8a6b16e602c40578b17195e03340858c7511aa086c5a2881510ba21e43368aad12ae2bbc5e18ab512ce2aec54a8bef01721c1c38c8cef17ea26fa556cb17195e2d9c566852b019a042c63e852f08de34fc55e8533080a2ab4651851101521494262887909ea0b5c3a98ae90cfa1bc452d87470eb61dec4a3895b18f629ac5b980b1015e02d410d80a119b231d446a8b45102a21745688d8d134631e46478973138609f45e08b1119be2fbc3838bf51a5a31344258ae1158210ac64e4c89959a2d9c2998511194614ac05486f1016202bc58b8caf0a5e11bc066810b1a7e2af42028aad077a086c0508cd918ea23545a28ae90cfa217429a88b10342338c5708c89178a29ec4258c8f18fe21e44b3896912ca19b45738aab03662bc45a78ba1180225424c5cca316c926fe6968c4c9a3f347c5ec4b67959a14ac6518b670a4a04046394b6799462b342958b670a6614444df898b02162d924c5c52f162e262c29a81a111622d1c5a28ae90cfa251c40a885d159a1dec29580b3015202bc05888d50de22b8452d884b14c2291c43c866d15562bbc38380a104362a0c6738c21178a259c39e8209152a2d040f680b914d6336c38c8b7314b2293455d8d2d189e2fbc4288c3f17a23182555c947159a1dec52d8a4714c2068455588bd195e14ac568873d02062d045358b7315762fbc5e88bf716562a9c5a88a15119a33d465a8c3f18d6270c67b80a10436339c34a86931a3e308460781ed12dd26fe56680cd0a552d9e6518acd0a562d9c4df8acd019a14aa4dfc10b16c92d9e2978b17195e14cc5b0850d0a22143c4c58405077a13146518b47159a14ac057856b01622d9c066852a96cf21e43368b67159a14ac2b580a9077a03c44df4b6796ce2e8402e8c9515de200460387071ad23594425873d15d219f4566852b01521bc452b894714b6298405988d50a5e2c5c6018a2d098a2d1440a885d195e1dec5a0874714d62dcc55d8bef1506259c54a8ccf017212fc38c8aff1822097468d8c4c9acb10146b284231651313645e885d189e30fc65a8a4110a221846264b17959a))) (q (q (ReplayFast.packedGroup 6 0x149451c897d059e257c269850d18b93546292847905ae35425a4cacd0a5603340858caf16922af41488d3e97bb14d44f48cb110c221445ee884a96932b3429580cd02162d9405486f118ea2874657866d14ba21e452f8525016a29445cc852d0a66101423488d5100235a46448b49168a2cfc42e877b146e2afc4eb881717d627c44be898115220b3c3a98c7b14d6339469d8bef1a9e2d3c02c805d1a6219f454c845f083e10745728d6f166e30fc65a8cd114822bac4af84d709a631726a7cb3f159a14ac06689f1090e26040858b650152149450e8533080a32bc4c38d8d1a9e2b3429580cd18ea2cfc0858b65015214944f88a910ea61bc450e8caf14ba1cf43a3875b1b1a2d1442e8c89173214b45a488011ad214cc2028a37102e2fac3bd8a5f18f629ac6728d3b17de121c4be8abf089e21e405a8a5111aa24f456b898913e6270c664880918ca33ec61f8cb51482344426289e9196221845b7885095af2b3429580cd167e042c5b280a90a4a27c454887530de228746578a5d0e7a36345cc88010a66101451b88170ef6297c63d8a6b19ca0b3c55f844708d2275c05a8ad71666268c26284c709822d7a6a7c53509ea353a5b7c84b14de2dbc0c78045147d2d7e50e8b4510ba32245cc852d169220046b4881717d634ec5f7887911622f44566852b019a042c5b280a90de231d43368a5d0e8e1d6c528853311aa24f43bd8b5f0a1e2c144e1880918ca33ec61f8cb513d234a4658867d10c229545cd8bd693e32e6429688011ad232245a48a1d159a14cc2028b3f146e205c5f58caf08d2275c55f852b019a042c5b280a90de231d43368a5d10f2297c29280b514a223545a2885d0ef634cc20f841d15ca10846b78abb17de28e44f88c1516c22a64190875318f629ac6728b37187e32d452089c700b219f45758bd90b260c8c3b3873d0e8e1d6c4e18c6510a2218465889e908f229a44d6849497b321745a288d50a4a1bc443c866d080a28dc23489d715d62afc68886f10a4a2d1442e8ad716662f643ad8a451ae2268a4e3c525168a21743bd8d8d0e7a1d1c3ad8a45161235c45bc89a3138d2bae5758d71129e347c3ad49c7938e2b5a6b8c4c515d627a44a78cb11ae22d644304a4585ae34144f489c3148928e62028d33083e149420e8d6f14722754223844b0a5a14ac50b82d10a1e2f0c02e8aef153204ac5c9835d150e30cc26984a9061a2df45018a1f17052e4e29282d1088e112c6888aeb18662e4c5498bb8978714941688421083e111c2258d8d161234441a88c329773287c5dc4b018a4a087c27f8d7316022f0c29a8af9170a0b5c2628cf09a2314941688b790a1a143c1868c5c97332b34295810b019a328c5b280a90de2297c566852b019a31d429284c9167e28745cc8d1102162d1442e8caf0ef602d405780b10a6611a4202898708ba328c2888d6d0ea621e46998cd71a6234244c084870cda29cc5a78abf14ba205c6c68abd05560a944ad8c7b0e0e1cf45ad867d0d2a29ac6058a6517a6344c4588d351782202c59a8d0119f62fbc61f8bd1196a30645eeca6f17ba2dba6b6c4050a4a34445488d6c98331cf43788a650a56042c29280cd1b1a212c26488d5168a1dec3838d35166a21444308cb113d2139460c8d52935b125c4d64a1d959a14ac6518a1d020231ca50ecacd0a5614c429985111946287402f805d18dd28762928acd0a5614c429985a10a22328c59f810b019a31d410d8a1d1b062b245288b85034202c453785351b222c4c16b84c509362dfa59fcca3195e14cc2348c89159a14ac59f8c51080a35540858d9514a22d9460d8d3f18fa31fc5778525157a27c44ac8ad11b1a311c59f8acd0a5632246aa8d95021629445778ad11a7e2d9463f8959157a31f410d80a118a232bc299846903de06845158ce3152a29dc4fb8bf112a62a74271844914fe31e458c4c478a6a13d462384c5144231645418b851a9e09f41ab8972950714d427a8525098a28845418ab108fa32e45914c598a6a13d44a98c5917e2353c5c28a4e9aab2b342958b3f1aaa042c5b24a218a6a11fc5104d5598a214cc6578405167e11a46448acd0a5602d405480af0ad602c46aa8acd0a5602a429280b10ad602bc05a8c510a6632bc5b08405167e11a464481ef03422da46ca80a10436279c54a8b3d15de29dc5f881cd15a236346bd8ad317d213f42828d5d06660cf4224844712b233145e38bbd01c60b3c2108425197a34cc5da850d096212d45718c31134a26845018a3515a935566aa805d13cd35562928535098a0b5c27a8291159a14ac5688d8d1aaa30f45fe847f090234cc2108429088227645b64d098a4a101468489a7169e36324d3c5250992143428789a696d30684537820b16d1314659f8caf0a6611a4644885d159a1dec2958531109a21e46288531167e2b3429589d3030205fc63f810b16c931463a9810b1b2a31d410d8a5116ca306c69f8c7d11aa2bbc05a80b118fe14943788abd00962b446c68a6f14ba297c33e873d18a2256c63d87470a6a22bc535875b1b220b5c56084c51a4a2f7c4f189dd134633fc5bf8c8f18f2272c4e489c312e61c1c5ab8b33153e331c52b866d15762e6c5f78bdb17a2202c6b38d8b082a2dd44288bab166a0f2c4008b309b1710fc22084e307aa362c5ba49d3959a14ac59f89d302162d924e9ccaf0522) (ReplayFast.packedGroup 4 0x2b342998a1d080a2cfc5a48a0b0a5603340858b65015231d4242898312fe26141c983c319d2149405a8bc908d22b64547841d157a34c415282a90a1a143c5118a93146a29d2500c45b14012d26566852b019a042c59f8b490a0e2afc55e8d3e957f2e6429688011ad22b343bd852b019a042c5b280a90de231d450e8caf14ba297c59f8b490a0e31ec5358c810ea613fc28188790a4a2944299840511aa322449e8b4510ba2afc224844716aa28e426284c7098214d44588b051ae629bc4258abb17de2f4439e8a5d10021d1c3ad89c310122d0c61f8cb513d232c4430885118ca2cc467c8707164928e650e8acd173214cc2028caf167e2afc223852b019a042c5b280a918ea2d2427d85030a4a02d45288c891472260414f8c1504f634cc22f841f083a2b946a88a8709a612745344d51967e141c3a98acd0a5603340858b6501521bc463a8a1d195e297439e87470eb62d1442e8b99100235a43bd8a5f18f629ac6408abb17de14942998405157e111c22484fb09fe140c43c80b5130e11a446a8d5111622f444d182d11a0a29fc4e1899d15c62d0c57e8c3f134232d45ae8a4500b228742238b3f09f6140c2cf8acd0a5603340858b650152149405a8caf0a6611a41de84d9180a29fc4ce8ae307c2269457e49a393462de45368b089473)) (q (ReplayFast.packedGroup 2 0x21743bd8a5116ca02d405485250de2297c43c8a5d169227d41e18485141631b45778d85190a2f243a98c7b1b1a22c4535873d1902260c10f850309fe13ec5808a6f12b2212c06b80dd157602dc5f787070e322f445928b0719f220245a18c3f196a2f746328b310a1a1d9c6478b05162a28cc5004983995e) (ReplayFast.packedGroup 1 0xa5214842938ca30a6e14442994ca3994628745668b990a5a14cc2028caf167e261c234852b019a31d446a810b100235a4644893d168a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800080000800000000040001000000000000080044000000090000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800080000800000000040001000000000000080044000000090000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800080000800000000040001000000000000080044000000090000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 55, 86, 90, 103, 156, 174, 215, 235, 251] 0x800080000800000000040001000000000000080044000000090000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
