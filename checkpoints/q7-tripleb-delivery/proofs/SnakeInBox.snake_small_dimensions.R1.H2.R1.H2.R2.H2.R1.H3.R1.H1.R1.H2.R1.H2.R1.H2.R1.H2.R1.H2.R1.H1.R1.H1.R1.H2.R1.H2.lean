import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xf75e725a)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x14e8ec)) (leaf 0x1ee35c5b877))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x12a64d276)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe21b43582d) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x10e615428)) (leaf 0x1622b454831)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xda19426845))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x145e84286)) (leaf 0x1b235c4c859)) (.fork (leaf 0x15623445883) (leaf 0x12681c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1035ff260)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1887092ac)) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x137e684ce)) (leaf 0x1a233464851)) (.fork (leaf 0x1ea1d432855) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x11ae2e26e)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb0d5a2b2))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x1576a7290)) (leaf 0x1d239454869)) (.fork (leaf 0x1722644b889) (leaf 0xe7dc838e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 20 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(inc h 34 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 26 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 42 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 23 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 61 6 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 38 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 30 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 47 6 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x12f8ae)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x17a6ed2a4)) (leaf 0x5a034))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x132e5e27c)) (leaf 0x1ca33462845)) (.fork (leaf 0x108a0f) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x11462126a)) (leaf 0x1e62ec59893)) (.fork (leaf 0xce19431843) (leaf 0x17a2ec4e89b))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x14ce92522)) (leaf 0x1ce39471863)) (.fork (leaf 0x1a224446889) (leaf 0xe35bf24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x109e0c264)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xf617c2e85b) (leaf 0xba1540e815))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x13e675282)) (leaf 0x1ea3646a895)) (.fork (leaf 0x102a03) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x122e3e272)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xe21a433829) (leaf 0xb8d6a236))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x1616bb296)) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12b826))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 57 6 (by decide))⟩,(filled h 25 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 37 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(inc h 28 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 44 6 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 25 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 40 5 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 32 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 50 5 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xfb5ef25c)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1508f0)) (leaf 0x5))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x13d84a)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1da1b42682d) (leaf 0x11f80e)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x11161b268)) (leaf 0x16e2d459833)) (.fork (leaf 0x1be17c2d81f) (leaf 0x2023e440879))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x14968b288)) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x19a2b44888d) (leaf 0xe05b9370))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x105e04406)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x2b5)) (leaf 0x19222424809))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x13ae6e4da)) (leaf 0x1ae35469853)) (.fork (leaf 0x1021e434839) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x11ee36270)) (leaf 0x17e2ec5589b)) (.fork (leaf 0x398370680ce18823026) (leaf 0xb4d62234))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x14a8e4)) (leaf 0x1f63cc718d3)) (.fork (leaf 0x17627c4d893) (leaf 0x12a824))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 21 4 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 55 1 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 27 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 43 6 (by decide))⟩,(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(prev h 24 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(start h 2 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(prev h 39 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 31 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1005f93f0)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1816fb2a8)) (leaf 0x73066))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x134e624c2)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xea1cc32835) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x11762726c)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xe61ac31843) (leaf 0x17e2ec5b8b3))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x14785e)) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16a2744a815) (leaf 0xe5dc4250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x10c611266)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xfa1742d855) (leaf 0x7a0d416825))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x14267d284)) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x13224444809) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x126645274)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xf21a432829) (leaf 0xbdd742e6))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x1656c3584)) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x12c8a8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(prev h 22 7 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 59 6 (by decide))⟩,(filled h 50 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 37 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 29 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(inc h 26 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 41 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 33 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 51 6 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xf95eb25a)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x14f8ee)) (leaf 0x10ea1b))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x12c651278)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1da1b435865) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x110619268)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xc217c2d81f) (leaf 0xd219c32863))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x144858)) (leaf 0x1ba3546685d)) (.fork (leaf 0x19626c45883) (leaf 0xdf5b736c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x131832)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x18bf102ae)) (leaf 0x18620c21803))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1408d0)) (leaf 0x1a233448851)) (.fork (leaf 0x108177) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x138840)) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0xee19c23827) (leaf 0xb2d5e2ba))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x15a6ad292)) (leaf 0x1da3945686d)) (.fork (leaf 0x13e2744d81b) (leaf 0xe9dcc252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 20 7 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 54 1 (by decide))⟩,(conC h 6 (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 35 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 27 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 48 5 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xff5f725e)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xb615429843) (leaf 0x17def42a6)) (leaf 0x6704e))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x133e604be)) (leaf 0x1ce35c63847)) (.fork (leaf 0x1e61dc3a873) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x115623444)) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0xe61ac33863) (leaf 0x17e2ec578ab))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1468dc)) (leaf 0x1e639c718a3)) (.fork (leaf 0x16a2744a893) (leaf 0xe45c124e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x10ae0e264)) (leaf 0x1de2bc5582f)) (.fork (leaf 0xc21742d855) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1428d4)) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x14622c41803) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x109121) (leaf 0x124e42274)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1d21a433829) (leaf 0xbbd702de))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x1626bd578)) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1be2844f89b) (leaf 0xf15db256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 22 5 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 58 6 (by decide))⟩,(filled h 38 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 37 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(prev h 28 7 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 25 7 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 4 (by decide)),(inc h 33 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 50 7 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xfc5f13e0)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xc214427849) (leaf 0x176ee62a2)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x130e5a27a)) (leaf 0x1c632c61883)) (.fork (leaf 0xde1ac3382f) (leaf 0xc758723e)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x13583a)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1021842e821) (leaf 0x1da3345688d))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x14585a)) (leaf 0x1be35c4f85f)) (.fork (leaf 0x19a2b44680d) (leaf 0x12789e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1328b4)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x2bd)) (leaf 0xda1341680d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x13be704de)) (leaf 0x1e635c69893)) (.fork (leaf 0xf61cc3585b) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1398c2)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xf21a433865) (leaf 0xb6d66234))) (.fork (.fork (.fork (leaf 0x102145) (leaf 0x15eeb6294)) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17a2744d81d) (leaf 0xeddd4254))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 21 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 56 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 36 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(start h 6 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 39 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 0 (by decide)),(inc h 49 7 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1025fd260)) (leaf 0x1131a7)) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1857032aa)) (leaf 0x610a212422843084))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x136e664ca)) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21d432835) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x118e2a26c)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xda1a432845) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0x1546a128e)) (leaf 0x1d239c64869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xe6dc638a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x10d613424)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1ba1742d84d) (leaf 0xf61ac1d82b))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x143856)) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19226444809) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x128649276)) (leaf 0x17a2d44e83d)) (.fork (leaf 0xf61b43582b) (leaf 0xbfd782ee))) (.fork (.fork (.fork (leaf 0x19a1742884d) (leaf 0x168eca29a)) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0xf55e3258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 23 4 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 60 7 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 38 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 29 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 46 7 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 26 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 34 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 52 6 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xf85e925a)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x16ced229c)) (leaf 0x1fe3ec798bb))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x13c8c8)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xda1ac3284d) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1348b8)) (leaf 0x1e22c456891)) (.fork (leaf 0x10615d) (leaf 0xde19c27847))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x146685286)) (leaf 0x1b23544c859)) (.fork (leaf 0x15623c45883) (leaf 0xdedb624c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x103e00260)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x15787e)) (leaf 0x12620c09803))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1386694d0)) (leaf 0x1e234466891)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x11be3026e)) (leaf 0x1722dc54839)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb1d5c2b6))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x149862)) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22844c889) (leaf 0x1298a2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 20 5 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 53 7 (by decide))⟩,(up h 125 [127, 121, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 42 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 23 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 38 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 30 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xfedf625e)) (leaf 0x1131a5)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x153876)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x13365f4bc)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1021c428831) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x114e22442)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xd619431823) (leaf 0x1de39c578a7))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x14d693524)) (leaf 0x1e6394718a3)) (.fork (leaf 0x13625c49883) (leaf 0xe3dc024e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x10a60d264)) (leaf 0x1622bc558a7)) (.fork (leaf 0xf616c2981b) (leaf 0x13e25c0f817))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x13f677282)) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1021fc3d877) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x13a844)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xf21a433829) (leaf 0xb9d6c236))) (.fork (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x161ebc576)) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xf05d9256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 22 4 (by decide))⟩,(bitC h 17 1 3 (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 58 0 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 37 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(prev h 28 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 44 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 25 6 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 40 7 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 50 6 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xfbdf025c)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x173ee02a0)) (leaf 0x7))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x12fe5827a)) (leaf 0x1c631461883)) (.fork (leaf 0xe21bc3582f) (leaf 0xc658523e)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x111e1c268)) (leaf 0x1762dc598a3)) (.fork (leaf 0x10aa13) (leaf 0x2023fc4087f))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x149e8c288)) (leaf 0x1c237c6b89f)) (.fork (leaf 0x15a2744680d) (leaf 0xe0dba372))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x106e06262)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x2b9)) (leaf 0xba1340e80d))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x13b66f4dc)) (leaf 0x1e635469893)) (.fork (leaf 0xfa1ec3585b) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x11fe38270)) (leaf 0x1f62ec5589b)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb5d64234))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x15e6b5294)) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17627c4d81b) (leaf 0xecdd2254))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 21 5 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 55 7 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 36 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 27 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 43 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 24 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(start h 4 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 39 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(inc h 31 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 49 6 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1308b0)) (leaf 0x34c398570a814e28843026)) (.fork (.fork (leaf 0xb215429845) (leaf 0x1558fa)) (leaf 0x79072))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x13666527e)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xea1cc2a835) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x117e2826c)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0x1f63cc5d8b3))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x15369f28e)) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2d44a815) (leaf 0xe65c5388))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x10ce12422)) (leaf 0x1622bc568a9)) (.fork (leaf 0xfa1742d84d) (leaf 0xea1941a825))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x142e7e284)) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19224444809) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x13b846)) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1d21a432849) (leaf 0x11d88a))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x165ec4586)) (leaf 0x1ea3945a875)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0xf45e1258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 60 1 (by decide))⟩,(filled h 56 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 38 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 29 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 46 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 26 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 41 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 51 7 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x12e8ac)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1706d929e)) (leaf 0x2023f47a8dd))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x12d653278)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1da1b43584d) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x110e1a268)) (leaf 0x16e2d459893)) (.fork (leaf 0x1be17c2d84f) (leaf 0xf61cc35863))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x148e8a288)) (leaf 0x1fa3746689d)) (.fork (leaf 0x15a2744888d) (leaf 0xdfdb836e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x105603262)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x18ff1862e)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x13a66d4d8)) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021e43b859) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x11de34270)) (leaf 0x1141b9)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11a804))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x15b6af292)) (leaf 0x1de39c5786f)) (.fork (leaf 0x1762744d88b) (leaf 0xeadce252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 54 7 (by decide))⟩,(up h 126 [128, 122, 110] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 35 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 27 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 43 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 24 3 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 39 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 31 3 (by decide))⟩,(bitC h 27 1 3 (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 48 7 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0xffdf825e)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xb615429813) (leaf 0x154878)) (leaf 0x6d05a))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1346614c0)) (leaf 0x1d232463889)) (.fork (leaf 0x1e61dc39833) (leaf 0xcbd9031e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1368bc)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xd619c31823) (leaf 0x17a2ec5a8b3))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x15069928c)) (leaf 0x1ce38c63867)) (.fork (leaf 0x16a2744c895) (leaf 0x128820))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x133836)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xc21742d81d) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x141e7c284)) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x14624c41803) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x125643484)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1d21c434865) (leaf 0xbcd722e2))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x14c8e8)) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13e26c4b81f) (leaf 0xf25dd256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 22 6 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 59 0 (by decide))⟩,(filled h 44 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 37 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 45 6 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 41 5 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 33 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xfcdf23e2)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x152874)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x13e84c)) (leaf 0x1aa334628c3)) (.fork (leaf 0x1de1bc3584f) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x113e2026a)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1021842c821) (leaf 0x1be35c4f897))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x14c69128a)) (leaf 0x1e639c728e3)) (.fork (leaf 0x14224447889) (leaf 0xe2dbe24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x10960b264)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x63e)) (leaf 0xbe13c0f80f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1418d2)) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x121e3c272)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xd219c32829) (leaf 0xb7d68236))) (.fork (.fork (.fork (leaf 0x105145) (leaf 0x14b866)) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xee5d53a8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 21 7 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 57 0 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(inc h 28 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 44 5 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 25 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(finish h)⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(inc h 32 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 2 (by decide)),(pinD h 50 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x102dfe260)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x15687c)) (leaf 0x640a813024043084))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1376674cc)) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1d42a835) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1378be)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1ea3cc728e3))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x1488e0)) (leaf 0x1e23a472869)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xe75c738c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x10de14426)) (leaf 0x1622bc54831)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1622bc1882f))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x145683286)) (leaf 0x1b235c6a859)) (.fork (leaf 0x11e23445883) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x12964b276)) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc0d7a2f2))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1696cb594)) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12d82a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(inc h 23 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 61 0 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 38 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 26 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 42 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 34 5 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 52 7 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xf7de825a)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x16c6d129c)) (leaf 0x1fa3ec798bb))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x13c848)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xfa1b435865) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x134838)) (leaf 0x1822c456891)) (.fork (leaf 0x10215d) (leaf 0xea1942a845))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x145e84506)) (leaf 0x1b235464859)) (.fork (leaf 0x13623c45883) (leaf 0x12689c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1035ff3fc)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x188f0a2ac)) (leaf 0x11620c05803))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x13866927e)) (leaf 0x1c234466891)) (.fork (leaf 0x1ea1d432835) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x11b62f26e)) (leaf 0x1722dc5a839)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb155b2b4))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0x157ea8290)) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1722844c889) (leaf 0x129822))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 20 4 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 53 6 (by decide))⟩,(up h 125 [126, 121, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(bitC h 45 0 0 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 42 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(prev h 23 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 38 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 30 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 47 7 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xfe5f525e)) (leaf 0x3483905a0a814a28842024)) (.fork (.fork (leaf 0xe214427811) (leaf 0x17aeee2a4)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x13365f27c)) (leaf 0x1ca35462845)) (.fork (leaf 0x1021c436851) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x114e2226a)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xd619431843) (leaf 0x17e2ec4f89b))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x14d69328a)) (leaf 0x1e6394718c3)) (.fork (leaf 0x340580a012223846010) (leaf 0xe35bf37c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x109e0c416)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xf61742d81b) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x13ee76282)) (leaf 0x1ea3646a855)) (.fork (leaf 0x104a07) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x12363f272)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1d21c434867) (leaf 0xb956b236))) (.fork (.fork (.fork (leaf 0x18e19c27847) (leaf 0x161ebc296)) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12b8a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 22 3 (by decide))⟩,(low h 82 [81, 84, 90, 66, 114, 18] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 57 7 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 37 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(inc h 28 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 44 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 25 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 40 6 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 32 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 50 6 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xfb5ef3dc)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1736df2a0)) (leaf 0x85))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x12f65727a)) (leaf 0x2023045e8b9)) (.fork (leaf 0xe21bc35867) (leaf 0x11f88e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x11161b434)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1be17c2781f) (leaf 0x2023f44087d))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x14968b514)) (leaf 0x10e1dd)) (.fork (leaf 0x19a2b44e88d) (leaf 0xe0dba24c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x106605262)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x2b7)) (leaf 0x7a0b40e80d))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x13b66f280)) (leaf 0x1e6354698c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x11f637270)) (leaf 0x1762cc5589b)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb5563234))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x15deb4294)) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17627c4d88b) (leaf 0x12a8a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 21 4 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 55 6 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 36 3 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 27 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 43 6 (by decide))⟩,(bitC h 45 1 0 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 24 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(start h 3 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 39 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 31 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 49 5 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x130830)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x101153) (leaf 0x181efc2a8)) (leaf 0x7506a))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x13f8ce)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ea1d439865) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x11762744c)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xe61ac31823) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1478de)) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa2744a815) (leaf 0xe65c5250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x10ce12266)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xba16c2a81d) (leaf 0x15a29416825))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x14267d4f8)) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x15224444809) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x126e46274)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1d21e434865) (leaf 0x11d80a))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0x165ec4298)) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17e27c4b81f) (leaf 0xf3de0258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 59 7 (by decide))⟩,(filled h 52 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(prev h 29 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 26 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(prev h 41 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 33 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 51 7 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x12e82c)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x16fed829e)) (leaf 0x110a1f))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x12ce52278)) (leaf 0x17e2ec5783f)) (.fork (leaf 0xda1ac2682d) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x110619430)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xbe16c2781f) (leaf 0xda1ac32863))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1448d8)) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1962ac45883) (leaf 0xdfdb824c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1318b2)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x18c7112ae)) (leaf 0x12222408809))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x13a66d280)) (leaf 0x1ae354698c3)) (.fork (leaf 0x10a177) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1388c0)) (leaf 0x1101b9)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb355f2bc))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x15aeae292)) (leaf 0x1da3345686d)) (.fork (leaf 0x1762744d893) (leaf 0xea5cd252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 21 0 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 54 6 (by decide))⟩,(conC h 7 (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 35 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(prev h 27 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 39 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(pinD h 31 1 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 48 6 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xff5f73ec)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x17e6f52a6)) (leaf 0x6a054))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x13466127c)) (leaf 0x1b232463889)) (.fork (leaf 0x1e61ec3a873) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x13683c)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xd619c31843) (leaf 0x1722dc5a8b3))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x14fe9828c)) (leaf 0x1de39c71867)) (.fork (leaf 0x1aa2744a893) (leaf 0xe45c1380))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x10ae0e41a)) (leaf 0x17e2bc5382f)) (.fork (leaf 0xc21742d84d) (leaf 0x13e26c0f81b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x14167b284)) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x18622c41803) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x125643274)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe21a432849) (leaf 0xbc5712e0))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0x14c868)) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13e26c4b88f) (leaf 0xf1ddc256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 22 5 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 58 7 (by decide))⟩,(filled h 41 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 37 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 45 5 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(prev h 25 7 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 41 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 33 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xfcdf225c)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xe214427849) (leaf 0x1776e72a2)) (leaf 0x4f01e))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x13165b27a)) (leaf 0x1c634c61883)) (.fork (leaf 0xde1ac2782f) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x11361f26a)) (leaf 0x1762dc59833)) (.fork (leaf 0x1021842c851) (leaf 0x17a2d44e895))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1458da)) (leaf 0x2023846e8d9)) (.fork (leaf 0x15e27c4780f) (leaf 0xe25bd24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x108e0a264)) (leaf 0x17a2c45682d)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x2bf)) (leaf 0x7e0bc0f80f))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x141852)) (leaf 0x1e635c69853)) (.fork (leaf 0xf61cc2d83b) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x12163b272)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xd219c32849) (leaf 0x11b806))) (.fork (.fork (.fork (leaf 0x103145) (leaf 0x15eeb656a)) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17a2844e81d) (leaf 0xee5d5254))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 21 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 56 7 (by decide))⟩,(filled h 14 (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 36 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 28 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 25 3 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(start h 7 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(inc h 32 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 1 (by decide)),(prev h 49 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1025fd3f8)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xea15429815) (leaf 0x185703604)) (leaf 0x2402803004003004))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x13766727e)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf21d42a835) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x13783e)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (.fork (leaf 0x10210418821) (leaf 0x148860)) (leaf 0x1d239c54869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xe75c7250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x10de14266)) (leaf 0x1622bc56831)) (.fork (leaf 0xba1542681d) (leaf 0x1622b41882d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x144e82286)) (leaf 0x1b235c6a899)) (.fork (leaf 0x1922a444809) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x128e4a276)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xf61ac3182b) (leaf 0xc05792f0))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1696cb29a)) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xf5de4258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 23 4 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 60 7 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 38 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 64] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 26 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 42 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 34 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 52 7 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xf8dea25a)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x14f86e)) (leaf 0x1f63cc5d87b))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x12be50278)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xda1ac3282d) (leaf 0xc357f23c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x10fe18268)) (leaf 0x1622b448831)) (.fork (leaf 0xc217c2d84f) (leaf 0x20238440861))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x146685508)) (leaf 0x1ba3546689d)) (.fork (leaf 0x15626c45883) (leaf 0xdf5b724c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x103e003fe)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1578fe)) (leaf 0x14620c11803))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x140850)) (leaf 0x1e234466851)) (.fork (leaf 0x106a0b) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x11c63126e)) (leaf 0x1722dc4c839)) (.fork (leaf 0xd219c23827) (leaf 0xb255d2b8))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x1498e2)) (leaf 0x1da3946686d)) (.fork (leaf 0x17627c4e89b) (leaf 0xe95cb252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 20 6 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 125 [121, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(inc h 35 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 27 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 42 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 23 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 30 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xfedf63ea)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1538f6)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x133e6027c)) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x11562326a)) (leaf 0x1ea2e45a835)) (.fork (leaf 0x1c61ac32863) (leaf 0x17a2ec568ab))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x14685c)) (leaf 0x1e639c718c3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xe3dc037e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x10a60d418)) (leaf 0x15e2ac5382f)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x4207c0e81b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x142854)) (leaf 0x1b235c69897)) (.fork (leaf 0x12622c41803) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x13a8c4)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1d21e434867) (leaf 0xba56d236))) (.fork (.fork (.fork (leaf 0x104147) (leaf 0x1626bd296)) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14227c4d897) (leaf 0xf0dda256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 22 4 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 58 1 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 37 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 28 7 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 25 6 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 1 (by decide)),(inc h 50 7 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xfbdf03de)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x151872)) (leaf 0x87))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x13065927a)) (leaf 0x1c631c61883)) (.fork (leaf 0xde1ac3384f) (leaf 0xc6d8623e)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x111e1c436)) (leaf 0x1762dc59893)) (.fork (leaf 0x1021842e851) (leaf 0x1ba3344e88d))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x149e8c516)) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19a2744680d) (leaf 0x12781e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x107607262)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x2bb)) (leaf 0x13a2340e80d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x13be70280)) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1ec3585b) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x139842)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xe21a433865) (leaf 0xb6565234))) (.fork (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x15e6b5568)) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1422744d895) (leaf 0xed5d3254))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 21 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 56 0 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 36 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(prev h 27 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 43 7 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 24 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(start h 5 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 39 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 49 6 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x101dfc260)) (leaf 0x10d1a7)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x184f022aa)) (leaf 0x2102202402803004))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x136e6627e)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ea1d439835) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x11862926c)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x107163) (leaf 0x1b235c6a8d3))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0x153ea028e)) (leaf 0x1d239c72869)) (.fork (leaf 0x16e27c4c897) (leaf 0xe6dc6250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x10d613266)) (leaf 0x1622bc56891)) (.fork (leaf 0xba16c2681d) (leaf 0x620bc1682b))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x142e7e4fa)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15226444809) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x13b8c6)) (leaf 0x17a2d45683d)) (.fork (leaf 0x1d21a432829) (leaf 0xbf57723a))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x14d8ea)) (leaf 0x1ea3545a875)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0xf4de2258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 23 3 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 60 6 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 38 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 29 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 46 6 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 26 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(prev h 41 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xfadee25c)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x150870)) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x12de54278)) (leaf 0x17e2dc5789f)) (.fork (leaf 0xda1942682d) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x110e1a432)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xfe17c2d81f) (leaf 0x2023c440871))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x148e8a512)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19a2744888d) (leaf 0xe05b924c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x105e04262)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x2b3)) (leaf 0x15222414809))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x13ae6e280)) (leaf 0x1ae35469893)) (.fork (leaf 0x1021e434859) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x11e635270)) (leaf 0x17e2f45d89b)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xb4561234))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x14a864)) (leaf 0x114a27)) (.fork (leaf 0x1762744d81b) (leaf 0xeb5cf252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 21 3 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 35 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(prev h 27 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 43 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 24 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(start h 1 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 39 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 31 4 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 49 0 (by decide))⟩,(conC h 9 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0xffdf83ee)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1548f8)) (leaf 0x72064))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x134e6227c)) (leaf 0x1b234464889)) (.fork (leaf 0x1e61cc31833) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x116e2626c)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1c61ac33863) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x150e9a28c)) (leaf 0x1ce38c53867)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1288a0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1338b6)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xba16c2a84d) (leaf 0x14227c1081f))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x141e7c4f6)) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x18628c41803) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x125e44274)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xf21a432849) (leaf 0xbd5732e4))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x1656c3298)) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1be27c4d88f) (leaf 0x12c828))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(prev h 22 6 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 59 1 (by decide))⟩,(filled h 49 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 37 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 29 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 45 7 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 41 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 33 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 51 6 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x12f82e)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0xc214427811) (leaf 0x1528f4)) (leaf 0x5702e))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x13e8cc)) (leaf 0x1aa33462845)) (.fork (leaf 0xde19c2782f) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x113e2043e)) (leaf 0x1e62dc59893)) (.fork (leaf 0xd619c32863) (leaf 0x1ee35c5b897))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x14ce9228a)) (leaf 0x1ce394718a3)) (.fork (leaf 0x16224447889) (leaf 0xe2dbe37a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x10960b414)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x109159) (leaf 0x7a0d40e815))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x13de74282)) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1f61ec3585b) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x12263d272)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1d21a433865) (leaf 0xb8569236))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x14b8e6)) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xeedd63aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 57 1 (by decide))⟩,(filled h 22 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 28 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 44 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(prev h 25 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(bitC h 43 0 4 (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 40 4 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 32 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 50 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x102dfe3fa)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1568fc)) (leaf 0x3f07c0f01c030040))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x137e6827e)) (leaf 0x1e2344668c9)) (.fork (leaf 0xea1942a835) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x11a62d26e)) (leaf 0x1722dc5a899)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ee3cc738e3))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x156ea6290)) (leaf 0x1f23a472869)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xe7dc8250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x10e615266)) (leaf 0x1622bc48831)) (.fork (leaf 0x1ba1742a81d) (leaf 0x20230440841))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x145683504)) (leaf 0x1b235c64859)) (.fork (leaf 0x13623445883) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x129e4c276)) (leaf 0x10f1bd)) (.fork (leaf 0xe21b435865) (leaf 0xc157b2f4))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x14e86c)) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12d8aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(prev h 23 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 61 1 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 38 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 30 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 47 5 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 26 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 42 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 34 6 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ff63148bfd0d0a08225fec20d0c512fee24c863497f32d741a94bf78202107c3174bf5877e188a5ccc623077e2e625f9c29f05f92fc603583b50c552fbe31782bd058a2aa416d8b42966b15a459a856e97db188c2fe84ac97d710b45a04be982b2187a5f3c5a70b522d025f2c5f90c692f8e1f0861897c315dc2bd8b4497bf0f9430c4bdd8c3e11cc352846e97b703240658b4297b3152c2a78b4097af0a442bb857297ab08b41148b3e97a7084c10a8b4297a3293452e4b8f971e238a5e7cb8f11c12f365c788de97972e3c46e4bc9971e236a5b3cb670ff52f1e5b387f8978b2d9c3fb4bc396ce1fd25e0cb670fe52d8e5b187ec977f2d8c3f54bbd96c61fa25ddcb630fcd2ee65b187e496d32da43e74bb796d21f325dacb690f952ece5b487c897632da43e34baf970e1efa5d6cb710ecd2eae5b8876497532dc43b14ba796e21d825d2cb7d0e892dde5bb873497472ddc3994b7996f21c9a5b6cb790e492e0638b8b8116da1c225d0cb810e092e7e30b8434973b184c2114b9b8c2a07925ccc61500dd2e5e13c862c972b074c291862e9727030c30d4b9191ea14a447b4b8f91ae2d3446c4b8d8fa210743e94b8b897612f425f84c1168a150c2a286409713055430f4a758c4e07ec53a81fe95f71cf439f83b107661884036862a96d31f0c5a587c496c71f843f18b6596ca10c43114b658c3e041c31184330c612dce3e886730fa52dbe3fe87ff16d704b409d861d089a187a5b3c7ef16a61fc25bac3cf013a18925c2c7af0f5a1e04336878295f31e5c05d8798970f2e1c3d487970f322dec5c38b7f16e21ea457c87570ece1de45c38b7116fa1ea457c87ab0f1e1e443c087830eea1d945c2875496f71dac335876c95f31e643cb874d0cca1d3a5c3cb8715f22dc43b48b7f0eb62dec3a58b770e762dd45b38b6b16de2dcc5b28b6314b629643654b6396c61b625b2cb650dcd2dce5b986f096df2dbc37f4b6b96d61c3a5b3cb670e3d2dd65ba872c95f32dc45bf8b7d16ee2de43be877f0ed61db43b387570eb21d343a787470e6a1c9c57c8b6d16d21c1c38487030dee2bec37a4af98e2e1c4438980bd15f12e1e5b88b7f16fa1e4c3ca87810f062e0c3bc87670eb22e163a2873d0cc61cfa5c1c7830f021dac334876c97032e043798b470de92e065b486f695f30fac30d4b718eba2d443af4b7f96fa2dec3a44b7d96fa2dfc5b88b6d16d21c6438d87130e0e1c2438186f715f21bd25bfcb790e512df65bb873696f72dec5bc8b750e552dee5bb873896f31c845a7872296ef1cbc5a4873096eb2d9c5b8871c96cf2dac5b3870c96d72dbc5b586fc96df2dcc5b786ee96e72dcc5ba8a5914ae1b225bacb630dad2dce5b286e496e32d9c5b6870a96cf2dac5b386fa96d72dbc5b586ec96df2dbc5b88a5714aa1b1a5b8cb630da92dbe5b286e296db2d9c5b486f896cf2dac5b386ea96d72dac5b68a5514a61b125b6cb630da52dae5b286e096d32d9c3748b6916d6294452786c096d72d8c3674b6996ca1b725b3cb6716d2294c52886c296d32d8c3684b678dbe2d9630a86da96c718443664b6180121a540054b5f80121a4c0054b5d80121a440054b5b80121a3c0054b5980121a1c0054b57801219fc0054b55800a19440034b53800a193c0034b51800a19340034b4f800a192c0034b4d800219240014b4b8002191c0014b49800219140014b478002190c0014b458c2e184c31e4b438c2a184431d4b418c26185c31c4b3f8c22185431b4b3d8c1a002a59dc59b00152ce62978006966f14b40034b358a56001a599c51b00052cc628c8002965f145c0014b2d8a2a000a595c51300152ca62238006964f11140034b258886001a591c441000d2c8621f8006963f10f40034b1d8876001a58dc41500052c662098002962f10440014b15878a001a589c3c3000d2c461e08006961f0e940014b0d8742001a585c39f000d2c261ce8006960f0e2c0014b058712000a581c38700052c061c2800295ff0e0c0014afd8702000a57dc37f00052be61be800295ef001c1bd800495eb001c1bc800495e7001c1bb800495e3001c1ba800495df001c1b9800495db001c1b8800495d7000c1b7800095d3000c1b6800095cf000c1b5800095cb000c1b4800095c7000c1b3800095c30d940044adf86a2002256ec34f00112b6e1a6800895b30c940044ad78646002256ac29d00112b4e14d800895a30a640044acf852e0022566c1f700092b2e0fa8004959307cc0024ac783e20012562c1ef00092b0e0f68004958307ac0024abf83d2001255ec1c300012aee0e08000957306fc0004ab7837a000255ac1bb00112ace0dc8008956306dc0044aaf82360012556c11900092aae08b8004955304540024aa782260012552c11100092a8e0878004954304340024a9f8216001254ec10900092a6e0768000953303ac0004a978106001254ac08100092a4e03f8004952301f40024a8f80f60012546c07900092a2e03b8004951301d40024a8780e60012542c05900012a0e02b8000950301540004a7f80a6000253ec051000129ee027800494f301340024a778096001253ac049000929ce023800494e301140024a6f80860012536c041000929ae0028019000d29a60028017000d299e0028015000d29960028013000d298e0028011000d2986002800f000d297e000800d0005) (ReplayFast.packedGroup 6 0x18a2681c5d70c6934062ed863499ff174c31a4cfd89c2189267dc4ab0c4133e62ee863499ef176431a4cf58baa18d2679c0c10c3533c605f861a99df0fec30d4b4996920e9a676c3ff0c3533ae1fa861a99d30ff430d4ce787ee186a672c4e30c49338e1fc861a99bf13743124cab89b21892670c61d08f2170c2314cc7805a00ac31383990c392ed65da8cc70f6e1ee43d787ad170a338466387b7170a1eb43d787b9080e186c3cc879d0f0e32ac3b58b750ed9338630c80d10f2e1e743c38cab16f71dac3b68b77812a18b2663ccc716ee1e643cb8b7b16ee1e5c6708cc719be32ac3c4876f174e32745f88ba316da32a45d087010cae1c0a670cb770f2e331c30c87830f0e337c6554b7b8f021e1c5bd8caa99bf1dac046876c99bb2624627898a99b7189426d86a909bd33660a1861c99af18d42fd84991921335604c8097167d334e2438be099a320cc23d8834999f0a9459f4ccd818a186a665c2fd0c6532a6654871496ef2ddc3d04c1b9836288a664cc1b1441331e5bb87a297e32fc43a04c9d993a1d42662c5350c4d330e31081870cea062a660c947042e252265fc8830986221265ec9890afa262a65dc62d17aa09cc1334cb988fe05ec5a28b55168532de45e8b87117532d625686229967142426c4cb1863a18a2657c62703fe19540fe4cad82ba187a5c0cb870a06141430f861b063e00ec5c44baf820a188c281861e95f318bc0e7833f05792e0e2bc85750c812dc630c80b50caa02c25bfc5d90a9a18aa5bec623077a2fb25c3cb8716fa06d4285861e96fb143430d4b878c4a06cc31185110c352eae145828d0c360ef41fa4c5f8c3e10bc62f4bad84aa15f43154b69841618a25b1c2cf0c612fde07e8bf70c392d9e3118429097a12c25b9c947044e2522653cca716e62d9c5b18bb70fbe2da45d68bab170e2df45bf8b710f7e1eb43e0876b17062be43b6876b0f5e1eb439e873f013e0f5c30c4af98e8a1d6457c876d0ed61ebc3d6874d0e9e02e41f3861a95f31d9c3aa87650ef61e3c57c87a497572eac3ba8baf170a1e2a5d6cbaf170a2eb43c787a7170e1f025b9cca51011329e40e881b194e202c5b9880c994f2edc3ed8bbf178e2de66528806976f2edc5bc8b770f4e329c5d6879096f31ef45bb87a10f2e1e643dd87af0cde1eb25bbcca70f1a1e2c5c18cab97521dc2653cba917561dda5d4cba9194e32ac5bb8b7919522e02655cbf10e85329e64e8752995318a46548ca70c361c4c1cd87109953187c389803f0e21329e3888c5d0e252d5e4648b5711952dbe4818b551209323e3168c8f0c3626c414889b2991f26c42cc89b2974b2e94647862f1402171c4ff4ba58c4e2e94647862f13fe17245004ba58c3a27fc1888a00991f27fc6318a009837306c50f8c871439306e3178c1b143e323c50e4c1b983618d257dca3d16be28fa5b0ca4516c2291a5d6cbab0ef62eb464e8b7f0ead2eae5d58afb17e22e9257dcc9d0ea92fc639e8bf10e7a2bec30c80690e7d2fc6310873f15f62fc430c4ca58ffa32943fe8b6f0c4a114c3ff4ca58c3a1ffc0988632972318a447b88f51722078c3184ca38c4610bc28184b49943040c0b1815c993f220c0cb8884993b1d345fa874e99371eb43d7840f081a2d1264cc623085e140c5ff4a9f8c3e055454f8158992f18d42f6848f0bb532564f582ed13d9324e4f582e313d9324631a85d30d72176a647c333191b321c3174c8b8c522f4c5a1803117f93226230861c96d72dac2298624990f17d42f78621066e18d2642c4051689320e5ed8025015d32062f5859d0bb931fe27a81a70c3931f61f1861898f71874092861d01ea058c0a44c79816202dc27880290c3931de317830705460af263ac2bf18e70b6c16e8b4298e30acc1588b3e98df18a4105820f0cba166430d4c6d8a8215245a24c6b80ce02b2634c9eb0b6e27b2633c5830b0a2d12632c621030a197c0c44c63861218ca630c0f71809317e236861e98bb00f43144c5b890a120c3204c598c3e18a4615831b1842081c0aa8ac1153e2d0a62bc5fd0c45313631284f11899306e50e8a1f183617cc3154c018c4a13c43038c0098ab1894282849909bd314e318831705f9314627884da989f16042bf8b44989b189422583c70a12304a625c33f0485312660685d2988f08243144c459072213a621c5730d3a15b2620c0c70c3530fe312844b09c52c96179863e963b188c30e8b1d164a12d261ec41b082d30ee14f862e96b7283c5ad8a109873149c2d84c3793d627b42dc85bb168930d62eb86b50bb930ce4b28974986326ec5ac89bc985328a46144c2f8c3606c40614c2d896e188a615c629063608225aecb5d146530a65ae8a309847308c3154c079666301a613c1d50a4218ba592cb27164a117258ecb1d0c3930963148317041530562ff8c149847091c34182489843187c18d8be8983b2d6c60e4c1f93d60b7c4f64c1d85fe0b5c1898326983728741a08a1e96bb28b45ae8a2e963f10bc2d84b1d963a2c7c22e4c19862e18c260bcbe70ba5305621784ac981b15646064c1389ba1ad42714c11893e12745a04c0f86ba0d7c31284f11803112c6004c0d8aae2d02605c15f0c3d2e6e5cd8c098a5218c258acb151689301e58b8b40980b0b0434182c2980715c435d856a97e717142e58bf30c5d300624c84e097ff188c24c85fb0959)) (q (ReplayFast.packedGroup 6 0x2cd458a8cee9c2f12fc6bc4e15897e0ee46bc4b2387522d22594cb29164635f2671cced0d3a338a586cd0b161a356a709c623085e0ef42ff8cb49c1313c47044c8d86863232643c5f7190e18aa708c4eb187d383e0478091167d38365ca81d10c55382e2148d7c9c13112c2724e0781ca038c31f4e0588b204ac6554e0399561a9c6b14e018c3a0c2c07d8e01025e3362700c61d061603ec0e48dfd19b131fe63f819f1ac537fe22b8455168137f60948b3e9bf711442278b409bf300746354b4b889e2d2a672c139024a18742758b6b19c937de09c81250c3a2dac6284d858c3a059c0138d84999f0a8c6674c6b8c3206946354df58c5e03ec18781cf15f21a2469b4df381ee34726f8c619034a016c6a24d3f8c4e008469f4def8242049c6554ded8c3a0c3c07d8d210cee33626f5c16302ce2d0a69fc627039e0c3c69f4c87990e0d043174de9834e067c62a4de7803e04f469e4de584fe16243154de38b4616945a04b95972a147c3134de18c4a112c2758cfc9bbf065468b4ddd8c32351c3308d429bb70c1468d4dd992d625fa6ebc96b12f537564a5895e996f32dc49b4ca9924624da5b7c92312792d5e5ab8b6e9b33222444e4ba1974221ca5e5c85d10e52f2642e887897632ec44274ca5994a20aa5e2c8111055365e65288249b3720444124b919722366c4a64b91996e2e4449c4cb7996e365c5e28bc911d932de65b89249b2f365c5e58d991165365e6ca8d97113d36566c98d951115364e5d08d9310e92e865d08ca910bd2e865d88ba110a12ec65dc8bb110752ee66528bb9104d32965e08ca51025320e5328a630c32022c6414bf397e618ca65cc47d02f232e26e9c62508ae14241e984d89ba3173c2124dcf8b9e10e26e6c60b0995372e30485929b930a5412f4dc7852a03a26e2c321056d306e1a381dc95f70d8c0f34ba586c20a0a5d4c36103b12efe5df8ba8993b2efc3ce8c9d174a1ed25e0cbbf17822bec3cf4b5b96b6306a647cc8f1835370e4f489f49b83279c4fa4dbf93d227ca6dec9e713e536ee4e689da9b7327344ec4db793462e8a6dac987132d36ce4c289969b63261c4ca4daf930a26526d6c96512ed36ae4a189569b5325144ac4da7976624ba5c7c8a7171d36964548b8e9b4721fc44a4da19102225a5dbc85710d1329e6538846976b329c4224ba98f3a2f025dfcbbf17521dca5dfc76f0f112f4651a8bd0978f28d451c4d9f9b3e20ba5bccd9f1059329e6cf8ca710612f0e5e188149b3f367c5bc8bc7177e2ed45db87dc9b3f2f0c40c4d9d9786205a5e8ca3717a12d765158b5c9837286c60d4cc9943233225adc9fd16b5323e4fd8b5a96db27e45b64ba3935e2e8a5f8c9ad17e130c64d58c31191e26d2618cc31137d366e49a8b91996e24825d9c8f317652eee4788bba977b23bc5de4b6f91d62f1265bcbc9196e2dbc4748b9111f12dbe5b78906996f24444894b8f91722e3a5e7c8b7179d2f3645a8bcc96af22c45e54bc99b322f245ab88af196e22fa5abcb571199366644d8d97910e36564388d9390b632a64268ba1906e2ec64118bb9994a203a5e0c7b3193932965d28ca517822ee43ea87b1176132966528800974b1e6c57dc76f0f092e9e3818ba696c31c045d34bd197a22d8457d8a4296c32d845254bd197a22e9457d8a40974b2d845244b5b96b628345d28a0496b72d6c50a4b6d96da282c5d28a0296db2d6c5094ba39746323c4dc4ba39862270a5f8cbf1191e26da5f8cc3113812ece5d98bf1172224025f8cb6f121d2ece488891a97772eec5d98b9111fd2ece5b7890c9777244448c4bbd977a2eec5c888fc97772dbc4854bbd9222245a5e2cbc5177a2e4447d4bbd96de24225e2c91112292e3e5c78bc5196e231a5e2cb5711a92f3e5e78bc5196e23125e2cb5711a52f365e68bc5196e230a5e2cb5711a12f2e5e58bc5196e23025e2cb57119d2f0e5e18bc5176a1f645de4bc3994a201264ecc9d17862eec5d987d6993b32944014ba7974e32745f88ba316da2e846544d918842363e5fb86209b1b0e5466386189b170abc31882a70b4218ba6c4ca07196228225cbc9a9172e269a61ec5990c360a4c3144b7f86620d0c19f8b7e96972d2c61e4c618c5e0b746304c81990218d26c3c5fd0c45361630e81450ce2051a602cc050c5d304e60986249b072d440424d8188e6187a6bfc2cb0c6135f625a86229af712c43114d798966188a6bbc4af0c4535d6238861e9ae7090c3154d718b6618c26b7c5b10c6135b62da86309ad702c430c4d6984ce18b26b3c3dd0c3135961ef86189ac7137c3124d6189b618925cfcb65173d357e5a681c49abb2d3c1d14d5b8a76189a6acc5390c4d355e0c286209aab0af43174d53830618826a8c2410c55353e122862a9a9b091c3154d4b849618aa6a4c0ab0c31351e05a86189a8b02b430c4d43815e18626a0c0b30c3134fe0fd86269a7b2d1c00d4d3b82b6187a69cc2c50c5d34de15d862e9a6b0b043174d33857e18ba698c2c30c5d34be16686309a5b0b543184d2b85a618c2694c2d10c61349e5a9811c9a4b055c30f4d2382961872690c1410c39347e0a3861c9a3b052430e4d1b85fa18ca68ccb4b082d345e0c086209a2b061c3104d1388c61872688c45d0c39343e29886269a1b117c30e4d0b8a66189a5afcb5f0c1d342629b86269a0f083c3144d05840e) (q (ReplayFast.packedGroup 6 0x12545a04ed39312096c4c54ed194d2299c3d787ad1c56034c30c8e6f0c353b3e282861a9d9b337c3588d609d93251c76489489d9725244a382210c513b2611286289d8f18942258ec58a0633f2761c6330616346c6f284590c3d3b06312850109d2358a75fc61d1a46196468e4ebd84de18aa75dc62519561a8467e4c8d81a2103430c4c87990e32343104b23891a0eec5914d419a82186275cc62310da32fc43b888c9b6f18643c18db69ccb369c4518dab179e30cc5dd8daf1256399c49f8db912a636f44b18d8912e22d744c08e65132230a44cf8cc917e2387e5b68e871c3d3ade07d86209943328430f4eb58046059c0a64df98c3209cc30c80911bf1305660a86229d67188c1dd849f17d92ebe5d78b809c970c0c7254eb1912621b443b4c818bf23202604cc9d1c6a2d12592c2e70c7d32564f589ed192a2c92647cc8f181136466c8841d0c393abe0438089167d3a8e16f82f50c622d0c2dc8ea29d4b3a1c4ea4b958636376a679ccf10cce33ca706ce0d172a189a628c6251bf631425accb590c812b8e5738ae31d4a1892756c50519693aae01d8c2a9d3f187c74f8ea98c52187c019831b188e29ec6104ea7860e3552752c4eb1bf63582751cb4f16893a865fa8c98995b187c69d865b19593a7e01d8c589d3b2dac68d4e9b844618fa6a9c6210356354a56bcad315ae18fa74cc625170e39cc7014de19bc2189274bcdfb19f937862818de0967301946a64b0d97262a246784d9181fe36443174d5b9ab62c3459c8b449cc7398c3114e958bf633fa749c35d0c493a46419883502f205ec5a14c8588063212553cd53154e3452747c0cd019e18fa746c03f0c513a2e317830515f136ee5498a8f1a2d305e31a85fb182d323e0f186289b6f2efc5e08e590f2d2f0e30f810302c634ea5d3cba71042187c30e880d1c7a2f0c414883c9ccf399c6db4c319cce30c26cecba71b392d5e7178b56977b38bc5de4bbb9c5e2eea6d3ce2f1b4d2de65d38b78994b2e9c5e14e219c422e9c6524d9f974e367a65bce21174e38bc65b4ba1974e38845d04d93974e38846c94b919c422e9c7178b9112bd365e7108ba71b2d36567108ba71b2a22725d8cba71c422ec25dccba71c422ee25e0cba71c422f025dfcba71c422efa5dbcbb5176d36266c48c8e96b736245ad4b6d9b122db26c6cd8d1b7536e66c68db897e3399c5f84ba39cce26945d14e899b1a2722743cd8d1395309e1e583cd16812d7e2c68b5e972b2e54613862a9a8f186406580231a8d3a163178b4318e607346994a7399b229cc68e4e83826604dc59f4cb399661892740c6791a3535066a086531ad539fe2a98555168139f618c81051711393e2f58e4e9cf72b1c5a14ded8c3a00a40d28dec9a8b186413b801f1a8939e64418195110939de3158067067e354273ac635093217f467f4e738932188a738c3b90ad935f631185fb085e35f2737c7af080e1eb25bdc76b0eda2dec1e486189cdb0d743164e6b8c4a12643128c550a0a1a9c26c4e699c422e9c5dc8c45176233444104d438c32350c32f8d409bcb18cc18581251a3531ae30c802904f631aa5cbc9330c52254c4aa8e31998224ec663c91d124d391e6c68e6713a218bc4998629125224ec4aa896312e226044c8899f17e2272c4ea8e4713a62724618899d131a25f44b689611b87253c4a88cc1123a32a2723cd8913ca391c6e18b5b16da2d865ae8cc918523992653cd770d5632d2731c17f092218825c6c0670c412ed65d38bb5171a207c5fb8e63194d2e365bc8ca697ef38f44054d8d8c6627146c589c6974f1f445d387d10fa636345fb8b8d0c41363607f861c974f18bc6c887d29b1336243194e219c422e9c6c68b609c4318747108ba7198e18641cb8b609c43189c5b0802f174d38be717862b1c4238c43134e679352269c7338b971bca189a733cd5d0c31399651d8bd09cc72f0c6cf4e6195122a1c6b54bfd98da2ff272fccd11019397618b8d7e9cb703ec66c4df382c637ca72cc7af01a21eb259bcb371ad9385670a86229caf00dc72ac01d1a792c262a48bfc99df33bc5848cea9acb1a6c6b24e178c460edc70b4e538b8e318e631862e9adf072c6afc1e11abd35766ae858f04fa189a6aec58b0c55316e62d8d5c966f2cdc6b74d818c3e11d42138d809ca32ab45a14e4f8b3a340a6accd591ab5393610e8b429c970bfc31f4e498bfa0ef42b44e4793de27c460f89dd13c1391641981751069327644184c511092e1666888211b352efe5df8b851939331e5b08cc7174d390e493893a9c8320cc24088349c7f27ac2e089ec94e335ac5388d449c7b20cc0b5883497ef1f4c5fb87d096c718c45b186851a5538ee4e989e0985b18ac5ca861103ad2c2e30f8c5f085e2c2a593c85910c135d630f8623084e35d45938c2c9c73187c31184271afa2c9c6ba4e3797b6310271ac883098e2212633c98918ce262a719c0fb1a612c866bc8b21196938c64728c2711cd37964d38de5135138be4728b9511cd386616c8e189c5b17f41de8b7d164235e2585cb0b1ae9389625d8e249ab31a646ac4e0b8c4612f47054e2b8f5e1eb406f80e1168538a668c8b409c4f186c0d88cf09c4b13043204e2393022642710c8e51c1a239a70fc9d513c627ba70ec3bd0c35386e5d68b429c330b5c31f4b1590c221da688c4871a212cd630d83bd0ade) (ReplayFast.packedGroup 6 0x35a27ccc7af01b21eb27cbc4891df33c3c77c4f9596a639327c9cb551e253e4664d8cb69f1f38bc4f14f8d992a06bc5864f8b901a187430f88211c7a3dea7c4cf8701163b3a7c3cc59012632aa7c2c1931a4d3e0e4518bce9f0312242768d629eff20f47a74cb9997220d27bec94f1ea53dee6cd8c449ecb3d944f64d159aae19c468a4f79988a218a6eacc4517953cde79b8dd49eef24a449d4f75979636627b9c97d1ee3253c7a9896c9edf251c10e89489b87370c7a94f6d96f62d546044f4d90c63d327b5cb5519353d364368eb910ee3d327b4c97d1861367e4508d9e9ecf3b846de8ea513c627bc5b68b5a9ecb0bd417b8b429bcf00d40448de69ec706bc5c94cb7996e2e446ea8f6199822472765cecb1ebf32a46ea4c29985218ba679ccf30c3535c631885251ae13d7631284991d8d34662158d189e7b3cf43174d718b7235c2738c57b1ce13c2624b8f089eb7187423b838d1911397e40f8e5f0c3d3c261dd8f089eb302a40538cd89cbf365c72f4f5581463d527abca951685397e6228e5f1e7d370e4998629125224ec6e14c0b9d1a302a7aac0a119b13b7623e847f16892dee4418f41110939965a88b44985317c475b8f48999333246144f49990e17ac6aa4f479e8e3d247324f3f9e7e2dec76e4e479e923d1c7234e699e7e2dec7344dd59e8e37526d6cf471b5930ce7a38c329c432dec7104cb796f63cfc65b4ba196f63cfc5d04d9396f63cfc6c94d9796f6365a6cacb7b1e7e36525d8cb7b1e7e2ec25dccb7b17712efe5bd8bbe988b3cfc6224bb79e7e2eda5dacf3f176a215c4354b5d9e922d72614cf4918513d4e7a389609ea33cfc42a4f4f9e7e214a5b0cf4712c534f60108d3c97233cfc7a38b7b12662e425adcf4916b62d827a6c88f10b22f2a5c6c5eb0bda2e343154f4b831e18fa691caad1552348a7a4ca251dde289a7a3c62d12b63d1c4ad855112b93d1e315822f12b93d1643e8eb09e87186c6398b0d05120a3c70c4eab9d5618a25efcb870336358a5f1cbe30d2e2f7a7a0c19503262d0a79fc8491096398e73186250936188a79ecd390cea34d279dc62d04ee3cca70fc9911c3d3ce675289e29e6b09ec79a4dfd825e37f279bcca91b3336645ab4f35804a0802799c62d0516022c6b44b7796f6186c3cc8e59177136de2b68bf519e13af62ad854d1d7a35a25e0cb7b178236da5bdc76b0eda2dec5bb861a98073bcc49f4e1f9dc2387a719c62f060e38ca5e0cbc1177e39bc3cc4e1d987a0a2c70e8c029c27188c2878e129dfb09ac77e4a6f8c3a008c5378d209e6318bc5a181cd17dd377630c80cb1bb93cbe31284ed19b53cb66cf888d11413cae7958cfe979b03c46aa4a919ae62a446a54d9f9b3e2f325abcd9f16ad2f3e6cf8bce9b4b367c6d24b8f9b3e2e3a65bcd9f196d2e466cf8b909e571abc67c4d3d813200d469e4ddd8c32008c6ee4e659b3e219c6d0887b171e2c9c7324f298c660a7c793c3071a35359e30c85870726359a5cbc941172d38e631780f905ba34c2593c8911d6232fc5934d8b9b1618ca6bac6231aea1a7c71c4f259066121c41a4f23861a394c3134d8f8a1e10bc25c4ea393d627b42dd8ea29c9b251c4a48b731c9936466c88d8e9a5b2d545a24e5d8c62397418b8aa3954634b2790cb25154d397672e86309c532b945748449083610ac7144d078c52341c32e8b6898db251c63689489e3f18a418f803b1a092dc630c80c916e13c762168d189e3715845a44f198c6a156c67f4d9f915a2c944554d8d9b1a367c78b88289b3f367c4204f17906620d4410867d103d3a8e4f58ea313d938a66f18e2899f703ec31084930be20ebc6c884ed19f53c5664385eb1a993c4e204840b16893c4624983590c69395e0978e569e1f0f441e98b409e1b18a401d828b1a093c2e0b481650c7d3c261d58b489e0f15a435b856a94db29b453b8d249e0b20345e2861d107a20fc71e881f1b353c0e1e384e49e033a2462eccbd131930ee31885eb18753a367468c5d0c353bfe6478d049dfb09d431f4efb9106064c4424ef98a0a32aa77bc35d0c6536866d0886d10f52ece31a8cf50d6633e25decc591ac13a1e4a389491982151c3134e679cce3a1a5d1cba31d0d36e65d18db8979b2f345de4b7996f221026c6cd9f10853a1e7438d8c9c5f3a1c4eb4bbb977638bc5d989309deb2eec4964ef3977624aa5f8c9a117e13bc65bb83c90c353bbe3008622964b2c940d3862109f206b430c4b258c3a13dc31081ab09f6186262ccb7707aa186a754cea918b135be1148d6e972b2e543194e9983623a626f9cdf30c39395e0448e569cfb04d473e4e2d9c5a188a708ce110c49376e6ed86329cab00d472a4c9393d627b46498b249d470bdc7514e819d0218ca701ce030c492f166ce8bc4994f329c3114eed8bf233e2775c5f119ed3ba62fe8cf69dcf0aac1568b3e9dcb17ac31a4d039bc6340a771cd1701f61872727c6350a9a17e47274d5f8556357a770c99f17e12dd62a6863496ef2ddc5ba8618999b186c666865b18813b7e7338db89cab02240918e549d9331a43184ecb9d963b2431f4edd97722ec46228e3d103d3b4e7698cbd0c553a36746839b0c3d2dc630c806116e130c64c68e899d1226746184edb8b7a27b276cc83302ee20d2617c61b007630ba76bca91152e3452669c833106a39046694ed5892e)))) (q (q (ReplayFast.packedGroup 6 0x188c2fe84990a9a3f7c2f88e3719ed3f7e3168fd90c6a188c2fe84990a9a0c6c3108fdf0c3600ec1458fcb1c6e0d741ab8e7519ee362c64385eb0c5e2b4434081c914da18bc0e486810c6a17f424c8e3719ee321c73a8d8b0c5a0c6c30d828b00763f2c3108f3b0116376c7e48a81150a33346328bda94db18642788f091d762ef47ae8d61170e0f346788b93161a376c60b8bf51f9218c45408e391ad22f4c7ed8b43191e2d3c5368a7701aa15b45f08b6505920b1c60e857d1af63bf42628bf895a33f6431a86230bfa12642a68fdf1c6e33dc2f5862f0c5a0d541ae831b0c360a2c01d8fcb0c4e2b447ec86350c4617f424c854d1fbe38dc67b8c870c5a0d7418d861b051600ec7e5808b157227dc3168fdf0c36022c48e86271fb218d431185fd093215341ae831b051600ec7e5899b1c1a08f42c48c2d0c5a186c145803b156e3412616cc2d03b62bec58489491ab22e6c11e89671fb218d431185fd0932153471b8cf70bd618bc6438e751b160c6c30d803b0c42307c7e68e031e8e2c144ef8c170b5e3aca7a3c61b1cb218d431185fd0932153467b85eb13a222643cc8bbf1b3a36344368cbd12f2285c75d87831c423f444998f4697372e6c6824ab99e662ae411c8c2d175208cc1188a7f15022a146788ccd170e3c845ed4ad18c3213c42c38ebb177a2e1c6788b93161a2b4452f8ab71572072c5cc82111ad201c45678ba505012b465688d6904722a045628c2c98373e7c6784ac5958a08c2568c6270c32161c11e8ad1185a306c1404f219e4233f27e6cfcb170e140c7e68fcf05f238e2584c61b01160c6c145803b1f963c345cd8b091f8d3f7e310899b0c5a3f6431a86230bfa1264436854d197a25e450b831b0a0a38b475683bd1af23f7c31789d11c6e0d7473a8cf71ada39ac75d88991b162c6c2f385e309ce0f441e98f0f0f062f9c4fb8b2f178218c44ef8f071ce2310c6ce8c1f0b2e0fc455f83e917c2158c5c18d8d12661e5c3d78b4f1e4a259c7438e211e823dfc2648f47099a247c48e8dcf1ba20e446f28b9f1b223382609c4f1078e304a7efc6231fb218d424c85fd0a9a17ac71b8cf69fbb2adc6824fdb96862f4c01982109fb30d643164f27824a3c9a7e4c13d1f913f5e7918d1a9ab335643134fd596ca11ac5c44fd3883634327e8cb8517ee3dfa637c9f716d935de6bb8d7b0d62188a76dcedb13d5306e60d82849d1b3a3401d8cea9a1f2f841c88d0e958b2ea41194abf957e2b146374b85978a3dfc5c28f4e9f9f186c54f8fa89f9b186c7e58fa898cb18bc07c8c65155e34c27e5cabf158a08425b1c63102060b745b14fc9826a2cfa7e3c61b0c463c347558c8f157e15047388b4516a62f6c6668b9317ea34d65c38b209ae3124c2758d6c9c6f30e43164bd799ee1afc67a4d6d9ac21a8c67e4bbd833a2ef26bac6350b3a335a585c4c51a5a3d0261cc35f0c653e2e5e58bc11f152c465df8bc10f323e843c14fad8c4617fc7d64e4f877a35e2594c63316520c6c3144bd9829e2e4a5bbc6190f062dda59bc95316c13ef66cc8cbf177530466088b1916f92e865dd8ba1197e3662594cb290c4618cc7de8625093218d41ac862c9f7b0d743164b298c5a187c3118b290a063ef431885cd166e18cc5ec8c5f06b20d741af86351956335c2aa8aff17cd2f6630f8b29166e115c22a8bd896532ca4312835b0c592ca659b854d0c6932c671a8e7919712d467268b5118d93ef631483170c652cde30f86230c3a18b459b86310c6617fc2178fbd196218d4594850309322ffc60a8ca31d5a393c5fa8b110c3618bc1838c391616317c6ba8d6d168a3a3467d80f716aa14945eb8e370c3130e631884571bfe2f9c61c4d6d8c3e188c318842f0bfe2c2c6ba8d6d168a362c6b88d34965318cc1ae8624966f18cc18b8628985317ac6144e5b834a396a797cc271e5d35b66b68b3716522d125d9cde3176530266048bd1969e2dea5aecb5d17a138de0458e3697e326345f84c9d993a326a7e2cef5127d3e567ca8c6c9a2b34543104f37926618a44948dad127624746608f7c988b31145e58f369d733ae46cf4fc3977e366a7e0c9531ea13efe4bc8dd69c0f1ebc70387ac9f7b18cc1ac862c9f7724746d64f019bb23c027dcc983132136b65b78f53126632a25ddc85910da3652784c3cb1e113d2e4418885193e3d2a65cccb910653b764198edd106938a6575849d1c5136966d28bba971f2e3c5dd4da79b4a369a5e3cb8f1b4d2d765ae8bc696c32d846d64fb796c225ca7a8cb6112e12de65bc8f509b1b36347a84bcf914a2f3a7a7c83f1e9d3d1e5da8f469df33be43124f979f2e189263ccb2518f13e067c086249f6b0d643164fb3851618b27d8cb2509f92e766c582b49f433e843124be397c618625efcc5917bd35be1508d6e9cfb39f430f4b4b892a167c2168b4a9b2336445ce4e1f9302387a7d7c2ef05e22f6a7b1c61b1d1e3d8c31f4c158c46125c1dd850318293eb62168eac9f271ebc3d68f931c553ab631183bd1d593eae4c8897913013ea65ed8b9296af14146774d959b2a2d5a69ec1231a793d967b289ea9ecf3b7c4c88f669f4f25e44be4fa596022d027d1cc451791329e31185ff077a143c2178ca69a3f34743298d1e974f2e9c7a74f059e0a3d3a7a9c9511ea53e861e385051f013e7e5c38cfc9f3b140c75d4f9b84de) (ReplayFast.packedGroup 6 0x18d458b8e370c46335c77b889917c21e6418d8e9b1e4e202c2d485a7184e1e0c30d86191cb20c144cd8d750bf61264145803b18b218847ec8fcb16fe3d345fa83570c3634146794acb86363e7c31a8e370c460d5c3108d751fb23cf474e861b0c3239643c18ef711323a6c793880b0bf61264145803b0f3215347e58ee916fe3d2407c8acb158633cc56e8bf5185e3d3459282771906306c5a14acb9f3e18d431185fb1c6e188424c8e9b16fe186c30c8e590f060c6c793880b1aea00ec3cc8fd904222b2c6798add17ea3d3460d8fda9e9b188c6ba89d110b22efc6ce8d8d10ca21b443d8b85164e3e0c7348f4d1b3e3bd448e8927172e2edc6d08da5128236a45b08979197a36bc76f86350a9a3ba44fb85fb142e32642b6882119a6158c5dd89671c8d2c5e5f08f9f0c6a188c24c861b051600ec62c86211d3638dc7ec831b0c623c9c58b8c591f3e18d431184991d6218c430d828b00763a6c71b8fd906363ba464385eb1cc23e7c31a862318b212647588e371dd217ac64385fd1d3618c430d828b00763f6418d8f23060a0d5c5f784d11e1a323c0ef8cf317ea343a5f7c3571f3e18d43118e371dd217ac64385fd0932186c145803b18b23a6c7ec8bef191e077c56e8cf3185e2fd42678d0e97df186c18d8f0c9cc33a746658f3d1c720b5c16d82d906aa0d5c5ed8cf31ec630bc1368b2509e235ac730805b17de3f2410f8d5f157a084258bc61909e20f2c1e68b171d3a389c617835506ae2a2431a854d1dd22ecc6438f3d17de035406b8e18962f3e7c31a84991d3638dc7918305162e17f46484b178c4e161c1c98b170a3a3d2a58bc3cb09e237ec6138b171a193d2e5988d0a9a1f15b4590855f0aba343a657ccaf1e953ac67cf854d0c692f867cf863517c212643114be197c23a6c18d8eb11d363e7c71b8be106363f5c53a8e709d63376c3134caf8432327a53acf9f0a9a18d2738c6230d4618d45be8e7516363bdc5ca8f0f0a3a39c25f0cf9f0c6a2f8424c862297c338dc09c8b6b1d362f8431383051fb20f1c30c827714ea1884657821316f6226442c8783178236746c68865024a202c5c2886110fa3ac47c1891f1de62edc6d08da5026a04f44cd86a318b23e7c50b86350c4621b461d88770c62277c2a6888d183e2d2477e8d9f197627444b389f71ecd2f867cf863517c212643114be19c6e04e45b58d6d09ce13cc3518f9f0c6a188c2a68e751dd238b45be85fd0bc62c6c77c8b2f188639242ba8be10b2e0fbc1f486410722151462d4f6792f232f47b34b498c4618d461e8e491cea2df45978b1b1df13c6e1ac862c97ff186c5c98d0517b5360e17582ef1d1d2b7606680cf17b62b7e07c8d551a660bc47254cf38c3633cc66681af019e032c5ed80f91aaa34cc56f8e4a9a0b34147554adf85e22b7c56e82ef17b6360c5a14f1d97ce3c7260dc61b16e22c946174e279c4e306a5fcc0f91763064c68b4f9f86b218b2617c61b007630bc7cf8b929a0b2b046824b7396ca2df27eacb871fa9377e0308dde9e07141424c8f029edf30cc6d74b3583be084c1084cef99de2cd274dc62f1c6e3a6c1ac862c9d3718d42f5854d1dd2188a77ec6351cd63bf41e98bb29a1f189c2bd8d0e993f220c4428c9f16f6063c10f8e9a9fa737ec7e94f379efa3cdc7b78b7316f63662706cca5170a3dfc5e08e0d10513c2662688209a2711dc6894fcb991e3c3276ac6231daa3ab2706c821189a1e0a673c635092617c45eb4ce999d21a8c6734d8380c2360a61dc63519ae16a42d38ef71e1e39aa77ec3d11cd52ece31a85eb17653c0e2788f029fbf18646138c509fb33f6431a854d1fbe362c71b8e750c453f7e18d8fdf1d3a3f642258efd0c3600ec71b8c3b0c5e1a0448e8799177e36746c68bb5104220a47e888671b4218d42a68c571dd62164430887d1d62369c15c89eb1e4e202c4e88f2313ee114465e8979142e383431184991cea3ba47e586270b0e0e4c7848d0b166237ea7e5c6190f063f2c72c8bb117ce3d341dd8bcf1de62fe431183bb093215342d785ad17fe15b42688f1a97f327745fc8fb31692158477f856c9f9718c47ec86350a9a0c6c7ef8e371d3a2dac2258efd0c3600ec61d862f0d0224743cc8bbf1b3a36345da882110523f444338da118ae3bac42c886110fa3ac46d382b913d63c9c40589d1142e18643c18e5917623d345e78ef31f9618644ef891d1c6e186c4fb8cbd12f2135c44c8d9f124e2e5c4a08da916c236bc6c34fcb9d323ecc73e8fcb1f9e3f747574bf989ae22646cf8927172e25046c38da916c236ba6c3c99b1dbe36f46c48b5d19922db44f789e31d4a3b844c889811ea2259c11c823d1e6530ee31a85eb0a9a188c774c63509323ba277ecfd90c6a3bf424c86229dfb3f7c5b58fd90c6a153477e8e3718762e546c3862e9dfb3f6431a854d1c6e30ec71b8fd90c5a3f7c2278b6b1c1a0c6c77b8fd71ce130ee6c58c3b192139c631a854d0c4617f42828e751cd633dc7168f0f16622cbc6218e710aba356a6c3c6350a9a17ac6c38cf69af7309c6fb4c1d82e22d0a632ccd51ad13bae31a84931dd52a160b7816d0c7d3dce7448f7313193d9e4938b9712823d446d4898116c236d47b34a81824a3ca279dce0f1ad1320631a854d190130ee67a85f91875343e5fe8d0e94db0ba45a84ad19552345a7efcfd90c6a)) (q (ReplayFast.packedGroup 6 0x13c4616c35d0c493c7e314828b1e3d2b063148a99051600ec5608c2a9573187c40f8cd11f9d3abe67c8f829fbb18cc3468de49cbf397c5e54f7b9ef6386a7c2c16301ea3e126d4cda9126624fa6cdcbc11b3529d6319830b1a353bbe7778a749f9f20a47bf4f339e6618b260dc619183635aa6c3c44b08b23ca430e4eff86be0d746554c5b90f622427b3cf991ed93dd672f8f749e0737ec7814e659e4a3992642cc8517c53bf624c8d00969317ec64b4c3b990e2e346b94eed9dda18d25f1c4ed17c539c650b89df1b693c7e31481e11e3d29d65b28eac9d1f188c28283bd164135260708d4899c7338c30d4bd7990e0cc45eb4be3875a2f8a7b5ced11c823dac7484abd942e2af25f4c61f02ce2fa2674c62309323ab2662cbe71dd938967128cc497c32f843124c0b853e332a629cd8b0b3a314a683c3590c592f4e5348a6b0c522f4c0ef83171a0d3a7e74f8628956b03340718ab5181633a2732ce411cca3a427d7cfaf1d1d343666e8b4f1c353d2e31a8de30bda33d270cc2731b6d2ece1ae862c95130a241348d6898ef18bc0e58c769c4f321c1958d0097df398c5f74eed8bf23bb43578cfe957b25b46da4d0f9d123efe7df898e97df0cbc67f4f1394ce298c5a9861b1e26039a65acb65196930fe2818c3e9a6f3e7c30e4acd958e2b3469b4f3f8c5e0c1c6304db78c322f6c6db8b429cbf2f0472f4e699cd23cfc30e4b8999b635846b1861f170e00ec5c48b6b024e187271ace350c452dfe1988b7f0c692de65bc88331b1a3294406880b0cf620d2730c6190c5618b413985909f4b188c31a85fd06892a46548862a9daf3b5c30c4adf95be188278ecae51e393e767ce86249e6f3cdc3144f059e6618b25c5cb8b0c65342e68586329dc713b47714eb789e23ada540c31915013c9e79386329ae335c43124e09878e3822609cc130c4933d631a8d010d7633d266fccdf0c4930d661a86349be737cc30e4de59bca18ca678cb8719e133a6674861a9d9b3b343124bbd9c6e2ef2585c4c7161535b66b686249c37386c4c44b85970a3c1269fc62704de34fa776ceed0c6931261ac862c95d72b9c57586350bf2312268aca6514c23a42541ca6b14ce3a42728cd311ca2347253eca7d1506345257cc62f01f60c3c57c4e81860a3a0274dce9b0c693dee5a98cdc9cbf397c7bd4bd797ae18d2797c62509263cba58ccb191f493ac613882691e153d5e7ab8d6a9c37262c7698e1a9c8f0d5c3164b9786ba18b27edc4930bda3402728ca731ca12a6654c862897d300cc5f44a9986363c3273dc61b051600ec5864ed78c5609cc02e8ed71a82353454a8e7a9daf18ac139805d1ae52ce6315833b04ae2ce2632c62d0516319266fccdf0d5a32aa54bcc591ad12a4631080651522353455b8a971dae335454c8d169e6709cc7994c2f985e18d260dcceb01a210027e8cfd11e0930be77486bd1ce92b766f186349d072cfc741803902c136d64c18db51dbe36f46c48b5d19922db44f789e31d4a3b847d389929587321c19a8d0098c717246314e73970e06c43128e731d7535fe09584590c493dee40f861f0c3a202c6688f7a95472a8c6bf4c9d974232746cc4cf386b218b2682c59d0c5d3d3665e896895bf2c5c6cc8e791d213d8e4c78e889903314430c4acb8c3e37ac5a18103195936de0318d409be704946f94de5863637927ecc62f060e2f365e6862e9c0b0494702861e9a170c6c7934fd79ca6346a5c5c3191bc93896712853d171534662458d189fa3367430f882110523f4267cc8610c4621f45934fcb8c3a0c1c07d8deb024a347a6f9c3071be5376e0e7824c97ff2f6c6a04d67855a0aac7074f9d9bfe3e725adcb6d16b53aa61af8359192138b631185051c5936564378d949a3f347c30e4bd982a62f6260ec61b0f3239646cb4e458c5e0a7c6398e3297e70c645f94b5b9c6e2d6a748c833106a3a4430e8cd10c3e391460e4cf197ea0fcc6784ee38c422c942788ee29d2b18d424c8e9499b32a745528cac9d6f187459284ed1d6e336274dc49919fd396e72d861c9e8708ac78c4b178f06186430d87991cb22eea7c9cefb1f253896712853f17152f866fd8d709f3f3e7c5f08e370c6a17c42a68ee90c452f863168be1162e3d0c30d803b1c6e3e7c31a8e9916d6112c1458e9b1d5238dc7cf86350c363a6401d8b6b18ae113c2288e7f0d4e0a2c74d831b1ace186c01d8b6b1f3e112c71b86351d320c6c54f828b01162ffa6b3c6191ace0eac6fd8ddb1f9633e26edc51d0b0e0e4c7cf8e9b1c6e0c6c6ed8fd71a162cc473a86229d53189c5ca82a3054a33545868ea89e872f847a18e370c3213c47ec862299f318d42a6861b1b160a8c1528cf919aa15846db4fd99dee3b327a1cb171c6e3e7c31a8be10c363a64145803b0c423d0c18d808b1d363f645ff8acb063638dc7cf8635162e2f8430d8e99051600ec3108f431d360bfc3458c8101162e4c06780cd06aa3f645ff83571ec60ce456f4acb81f2188c31a854d19ae3ba46c58f489e873a6c30d803b1c6e3e7c31a8e990516022c5c980cb019a0d542a68fd9063618c414f8f430c46126477485fd16fe17ac69980f917fd38262848e08962f2f847cf86351c6e188c77b8e6a97c33e7c74d8e3717c2362c14f863119ae188a5f0cbe118b23e7c31a8e370c462c5c66b85a90b4e309c4cd8acb1f3e) (q (ReplayFast.packedGroup 6 0x3a043194ce199c21892734cbc51cd13fee7fd8628978b2f045e24ee9981a3ba2705c6230bfe382a715ce2b0c6538867108f7e9fb730cc6d84ae7823e04146564e2b8c5a188c2448e2b06b20d7431a8cf11e963adc58485fd0c622b945738fdb0632362c672862d06b238ac3118635161218ac617855b1e0a18a2672c61b077a14147d08e2d16fa374c1e98ce51f2e2f848018d79173e33ac6658b0715fa187427784370b2a165c7918b8b1b96189c7308e24961318d42fe8b089c570d7c3164e199c320b847154edb9db63fb45ac8c929a2318741c88d10a0232bb47bd4f3d9c6e33cc79e4f8d9f1a186a6b2c619071e3592807ca831ba92d6e6798a1713ee2d6a70cce2b05ca381a659cdff196532163c18c1c9fc73f8c6cc4e659cca3ae2696cb871b213c961828c0a9f7f18147df4e419c823c946964af38c320f1c5798c8494c329a45338a610c32022c70c500d8f5e103c3d64d65881e3592805caed1ebd3a4e4428e9311052bbe5358a691c992bb65768aef18d92bde57a8af718d940265308a631c9933962828f0f19c93d2e31a84931d6e3d2a5b3c63306320a7c52f4cf18c6a17ec79e4d2d9a5a3a425b7c91d1f762dbc7db4e0b9c1633c45b350078c4612241dc84bf1fa93f9630e880b1c823f92801c35920063bb2802cf5312d92c9e4148b269c17188c2ff8e0a990b2bd46424ea389aa2bac6fd4f8d9f1a3a8a801c4930c693bb671b835d1ac53c7631a8be71e3a3bb2785c06516723c2a800c9691f813ffe7be8fb696bf13b430185e916bd36466c886289ffb31640ce8d609ff73f147a84ff9931209644c54fe1924e3f827b5cf791ed62f12732ce651ef13fde7bc8fa29fc32c447f04db5942e25a44b68db51e9627427fac6331dce2e2a5f1cbe719ad32366468be29e7b18d42ce8fda9a9f353c3154ddb867e376a639c62f18e63cf2798c54d0bbd373e6e789d29ea33f047188f509d1321646e84c5d98ba3a22750cea1188138e671c8f309fe72e0c42c8cf89693249c5a44eb5834a03ec18381251d69321664286189fe324a45b74fbf8a0e3e0258fc5fb163d384631284931c21317662e8fbe95a32abc5684b35863e00ec1458b349aff2dac09f861d1afe187a7f7c61d060e29ca6c2c61d024a0c2c6c24fed93d616fc4f64feb8c6a30346174c6d98da189c66086289c9b39343144eb18c6a155c73a4f179e2e2d82704c3c71bee187c2848e091c0a1872785c62b1e163ac41288d4c9fd32f0455c880c9fcf33447f2cfc31ba93abe40f8eae9fc739946ea4fe19ea23c5e499893a9d030a7c18b8e809aef0d5431f4fd59af23f546bb4f3d8c5e0a7c79e4d0b9b1616746854f4f86ba18ca5e0cbc11efe3d3c78b8d9a99c312246f04d918c360a2c30d86290c3e39ec74f4dd19f462e3c6cf4dcf9d1234344c64b279efe2fdc5df4eed981a3bb27e8cdd517ee2f2a79dcf3b0c5938365df8e0d0f313b3e701861c9a6f18cc6f28d3697132e247678d6299bf3e0c5c24ceb99d62c0466f4b8f90da37526d4cd310d0234ca5dfcbbf1efe3d3c78b8fc29d5f3a1c4148f4f157220347e14ba9978a3de44068cd11752202a5dbcbb71d5d38867438e209ea325547a84fb792aa3eda5b0c95516c13bd677a8da896233bd44a04ef39de636a25a4cef312812f3e4478bce9b3f223c6cf4b7996f221926c6cd8d10c92f266c68866976b36345da4e699cd22f225e5ce6917952f16734886297832f045e24d9d978236725dfcbbf17892ad65588ab49903026c6404cc5998a18d26accc3d1ab12b8e571862498e331c45a44fbd9f7a189252fca5f0c652fb65f6861e9817302c3194fdb9fb618d261dc5eb18752f8e5f186189e573cac31a4acb9596187a6b2cd650c312fbe6c58bee95032a043194ae3879a2b8a783c89910422de4311886d1e0e2c445c78fd1164d2c8e2ac8b229d5f36847578b8e964f2c9c7c14e87977e36725c1c62310da32fc62d4f1d89122ba422784191e392afe6068e74964f219c43d8b26969318d46c58ee7199e18c45a4862e9e0f21b43118bb51b46368465f885910c93f1e6fd8f270c393ef622a8cb2990318940458c591901364e6c98fbc958b0d7471b8eba9b2b33cc3194d4f839a2b346a74ac9959234c27decfbd1b2939466aa8e5098bb376462e4d5595923552673ccf31c6e339a5d2cf9f0c552d5e30d8f0f16ad2e661ab862c94bf0c1c0928cca9f7f25a46ec8fbe9e4318d453fc625078e39aa5d4ce3d0c3d302e18c8c0a960b11646654ca98ab618d27a9cf53126632a27a3cd991a2b34547928f6c9f9b313c70e4d538c46143c2158b7c9d6f18d42ac8c2e973718946268f9f0c3d35661de856a989718ac02f8c4a97db00ec6104acb824a29ac5338a6306322b2a63ecbe70c6935966b28c7c9d2713143114b098c6a15347754b85926618a46d48dab1ec23bca685cd0b0c5d2bee57d880d09e21894316835d0c653c6e0658023016d2bee57d86351e3618ca57dcafb0a9a18ac2ad8b8517821e045df87971e6618a257dcb850c5a32943198afb174e2c2440f88291efe3a4c41a8bc10f020f64284862309320ef45f684651dfd393e2fe8e4e96132f043c0835906be2c241ec8d591736187458484ed0c42049418380fb1d6e02946a98c871dd2188a5cdc62f185e188a6accb090a12398c77f846716f92c261ae862495f7) (ReplayFast.packedGroup 6 0x38dc07d861b00762c343168633060e186c7a78d911582336c6f58d1c963f2af42348b1e950f36ec5438c40959b2b340e68d4a950f2a2c5438d16967330fc30d862916de18bc319831b0c5a025c04c8ccf14bd331e67986329f2318947a7862c987f18c42fd861b0c522dbc31786210c32187461f8f91093218b4766862d051618cc7cf862b039e3e6c71b826f18963d0c1148d8b1f922e52766c4f118b2067404b80990c660c1418d8e37199e3a747664f918c4a3d3c3164c3f987e186430e8f9109e212643c08d9d10b236343cc880b177e33e457e891d1b4e331c4308b6f0c52186c01d89dd13a218bc31989f71f3e25a471b862d13363d3c1458ac111323b1c6158f8310423bcc6198e9f1cf62e4c7488a791eca370a74fc6311d3239cc1e683cb089e2f9c55f4c3f8c52186430e8f9109e2126462c862f033a30fc5b7861b007618843198f9f0c560cfc71b8bdf1f6637dc610862d1d3e0d5c1318265153201946158a911672308c56c8ab315a635da7c8c6251e9e18b2663ccf30c653ca6794863295f318bc31581cf04de2be46258cce95fb36346d04b6f96de18d431683590c65347659284f11a392af624c850315892dbe5b786251c6e18bc314861f0c32188c24c8503180218cc75d861d1afe3ca45b786251c6e188c24c861f0c3218cc67985031d76115c22a8631193230341dd8c169e530c5c7944b6f96de18ca53bca771a41370e43686230f02366c4b489330f32186c42c8dd1193a3f147a88dc315792dbe1ae862c9b5b24743cc861b193a36b45b78999197a24cc57e896f0f32331c30d4ae995d2127460b4cc7993a216431087810c323d7c6638af716a63bec7c84d53893a354a663c8590c423d7c57790091c9a2dec6634af19f823d44577900916f63cb2675cdb118623b7c6754cc79da22e426fac62f067e37d2622c8591fd22184310881f0c3e18744068d9b19613e567ca8c449e2f2cdc78b8cc1198d327642c87811b36375464e8618979f2e3c5e74f319bc63cc2675c9d319d5327664e8af11ecd40363d787ad201a036c06e8e231dc2324a805c59d1d293dee24c8c2f0aae3adc7ce500d9f3240347bd4dcf93de31a46e74ceb9f2e38be7178cea9ec73a946e08c6913bd326e64d8bca9d93307c7644ce59b6625f476f8f7f1dc23a946c48b5d19922db44f78ce513a630c47b1900b1ef52c262258503158a18b2625c62b045a312a583cdd11e5a365c7cc8b7a9ecf21643108d991ece364a658c86d10ee188c7968cb11ba13fa66ce8fe89baf18d42fe8dd6992718c44ef8c93160d375e2a68cf69b7f27845ae89f11b7d403e31a85fd181a3caa63ac61b0f3239647344b4f99ba2d3c63a4fe590163f0c3148dc31fca403c6cc4c7593123b4c11a8c749c3f3b7c4b68dbd1efa36248048aed16ba3dec70f4fcf9b123f3a76cc833106a3b6474881731bad3a365c38e8c97ef2fdc5e04dd7849e094c31f4fe59b863df46cc8fe516a1402e8058dd69b9f277c31889ef13e227ac4f68e3f13c20ba46e74c39970e06c467e4da392f2368a57ecdb11f7236e457e4b079b7a2c1a675cd8919d53f3e6df8b5c96b736f479c89ef16b52fde5fb8fce9c432efc5fb8e20988f311c319862d0c4612242ff835d18720d6431a8b090a0a0ef47d68ead1af22d946b8861d0c52342c18d8eb119ea3c3c2518b88961318cc31683590c4630e458489690c5618d41ae889906aa0d5c62385ff091227dc4cd8e2b13a218bc30d879901163a1c4bc862906360a2c01d8f331caa382c11682291e3213ac6708fc91b16169c6858f07200e2e5468d880b18da189c48e8e53177e2f245c18f831de630cc4998d9118062e1c7e08cfd1d6636cc2288fc716ca16bc76f83bb195a27747ea8c371dd234426b8c6351cd635c45f083d10b4e3a8a759ceb31d2d3956319862d0c36187472a862f060e04940458cbb054a03c47938d1f180a0c547d78bd8986f337461b8e2315f92f3611d82371799387e70f8cc89a0f37047528c1f13b9318e4e98ce4988f18cc715862f0c622d9c30e8c470c563e7c3144f1182722dac6b64c478c5a38ac317863116ce1874319829f0632311c78884eb1e9e30e46b68e9d18c6113c13986230a0a341c8018de11f4218d41e98dcb1c5a17f45f08b7d181a2afc67b8e17165e2cb45988b9f1ab6310a623ce2b0c5e18b43148f4f113218c45b3880b194a1e645df8bc91b4218cc14f8d6f0c363ccc1168fc9172a24745e38c0b011625e461c8355173200ec145861d1f3e25a47888c1f0632277c4cd89d10c462e0c6f08f8310423bcc7e18c331266311c5608d91180606bc7328db31dbe36f45ad89ef1e723b8471189891316096456b4e659f823d4457b8e649b972d9c30e86331e4a0d745b58d709ab7356c21b8dcb167a2cec2ae85909dd310642528ee897c313ac62a83d117c1368e6d9897d1dbe368c57ecdbd1dc22c1e6c48f3919d72d744f78dbf96da3322717ce2f1b7d3e5e71789e49d4b3a946df4ce59d4a27927bfc983132536ce4c08db29b4726044c94bb5976a368a6d0cbb51b41362650b8d889993285c6644d779aee18ca751c4d31d452e265c48624996732cc3124d4f9a9e18ba5f1cbe30c692afe55f86349f373e6c3164ae795ce187a7dfcfbf0c4930fe61f86249e4b3c943194f6b977e3daa58fcb1f0c6136a66d4862e9d03))))) (q (q (q (ReplayFast.packedGroup 6 0x4944bc899b0c32186c3cb8e6f0a0a0ef45dd8cb51f763d1c4b68b671b9e273c4ef8c691266339269ac98b1c3634342b38d3517d1373e4bc899b13ee2d9c4e78dce986b18d42fc859d0bd6153461a4c099a1e302422586190c5a3dfc31a8abd0c453026604861f0c32343c278862d1efe18d47ca8fd3024a188c24c8e37185e3adc53f85571bf6320461c8d909fa730246878f7f0c4e186431185c5072618d471b8c2f0aae3adc2788fd30c6a126475b8c509f2b302430d86230c32343c1e384f11efe18d471b8c5498130d743164bad8d7a33da6afc2291abd343e316863306ba1892536c9330c522474313897d1f4e3b845d18a6d1862343c4c4898b1da62eb42bf85811db230247ca4e1f92d2373c4b689330c52247431389271c3e24ec71f4dcf92fa312c7d38edf1dc23ce46e08dcf1f9d29b67c78e371c5d3f5679b896c9823188c2ab8c111819387e4b489271fc224ec6258e1f1b453d366188f4d1a1d2bce311848915e612fc1dc861b00763f5271fc9eb13da38fc5368f7c95db2bb466e4b93825635fc75d4b5596aa186c31184891726382c6468d6516893dfe31983590c593b2676489ce9a1f37646874fa79f4e3dfa625c9791b652da631184991c253d1e7a3861e9b573e7c4064f4782ce00cc69d4fd39fa6309a5e5c859101621b45e586230c3a18847a38bba9beb18bc14f8e8a9f2312842ac8cfe9fbb09bc5ea8d689c9f393c3114b6f96de3f747c88b670c5d3e467c886251bea2dbc314861d1f3e18ca6facfdd16de18a418f8df5006636ac10a8b690c4218ac31781cf0c5a09bc6258dee96d318a40f08b689b5736ac75f862c9b572dbc3178fdd1b5618645b7862d1e9e18cc6a8813515fa3a043114d518c322dbc7ee8df50c5a35447a784f11c6e35bc31986291c6e00cc18f81050c463a047ae861b1a760a2c53d8c2a9adf2bf41e38e6b0c4536ae5b3861c95fb18cc679862d06aa0d5c6fa900912d224cc48e88990f02367442c8d8d16de3f743178b6710162f0467c8f8318063f04314803313ee2bf45e38dab186635443158d6f0c4e299460f89d10c42186430d8799051633547cc8e691856249c53c8c9f0c4621b449d8b93170e3f926a8c62d1e9e18926f7c6331f923c926facdf50c5a3afe31a83590c6537d65b7862f1fba2d9c6fa86191d7e18743118e819c6e29fa6facf4f0c59354e6a986229d7f18bc310862b067e3f743148b6f0c32186c01d8ebf039e37d430e8e810c5a09bc1458def00ca354454a8a8d18823b343114def8c423f743158ebf0c5e073c3198c738c5e0c146394e818c523afc7ee862f1d02189275fc62d1d7e24743138def16de186c3cc89691fba18bc60f893313a21e046ce885915fa363431086190c6627dc7a78b67158222644058b7b178e2f0467c8f83170a30cc78f8b870c4621b464d8ffb124e24ec7f24f1f8c5218b43198fdd0c5e0a7c30d828b16de3c7c75f86271bde18d401d86210c560cfc30c8e7d026a335458682f91c7139f65b3861d072613c430d8633158218a41458f1f00760c7c5f98e7d161a36445a1844b020632240b881609fcb18d430e84f10932266c44c89691c6e3bb46008ac5079a0f2c410844f181a3f9460b896d1ce139f63198b670c3a3d3c01d8cd5020a39f43118b8118013afe3128f4f0c5937be31983590c5937a63128e6b1bd212642828def1d7d3c263c08d9d0c322f045fb8f09101939a642c880b1782218430e8e69177218847968e7910b237447968e351c81404680490109fbb3f7431a863306b218b27eec62916de18b47a786251fba18cc6798e370c6230fc6858cd70c4530fe31986191fba30fc314861d17360d743164fdd8c5a186461f8fdd0c5e188459c8e370c6218a45b78633198e3d3c18d812514be342c1528fb30bf218bc315833f01f631dc18383c70c4633a424c85051bd2315474a83bd085a3c647f78c0d1af22d1c59f805f1dc6353c7a04fb38c5a3d3c30c8c3f1fba0f1c71b8e6b0c453f763128f4f0c592ce671b8619187e187459c83c70c6618b41ae8e6b0c452ce63128f4f0c593e467a7862c9e6f24cc6cf8e431e6d326e42c8799177e218443b861b0c421e0464d8f2d1b3e2d545bd8f99179530fe61f86350c5a0d643194c9b977e21843c0861910ee3cb46cf8e931935376e5ea8dda987f30fc3114acd8c562b343174c3f8c3618c45b78621187e3e4459c862f0c5238dc24c85fb0c6637947ee8d8b054a0a8c66b8f191f6618cc69f862c95f318b47cdc28b1f3534fe315862f1a7e2be27d9c62900763ecc61581f918c92ce65b78c3f167204943194b39998e2ce448e862f16de18a461f8f911c6e126471e861b00761e644ee8631126627443c08d9d10b22bf46c686210c3218cc4fb8d4b079a0f2c5d9862d1336305c5f38be311320a2c5608a990ab62f1c1ab8355185635a46478acf163e20846c88b27035e218467c886d192a21dc7c18b071de6300c78b8e9f101a370a6a5cc3f0c5e18cc1838cc716722dbc3148f911c6e126431080fb0c6217ec30d803b13ba18647d98d4b170e06c474c8d6318fe22644068d1d1fde05444108c9d16fe2a1a64ec6290f02367442c8afd123a2f1c6c68799177e33e47c18ef31266300c5b78e3d10c2366c6e88f1710da186c64e892913ee18cc4e8862f1bd63d945608dad1332370a6a5c6290c5e) (ReplayFast.packedGroup 6 0x40247f14cf59ee240246cc4f7b9f1e37046c48f7b16b9314e6d98cc89ef73324764cdb318de3b2471d4d159e5a34545c74c2f9dc2320679c8db29d933b244e84b8f9fee2e3a6cfc899171f2e3c6cf500995de40245bd4ae99c463e9c65e8ae8971708fc4b450059fe240127bac9331eed36c665e8db09f6f307c4ee8e3a9eff3dfc31983590c593d167f8900512f92ba64b48f70975321645d48e6895cb18d45728ae897ef36745fb8fe8964f3abc7438b2698df27c46374db393de31ba588c929162136264fb8d88966f2cdc6d94c33986636ca6d7cb371b5d2d865b08dae9b632d846d84bc5978a3d127bccf791e893d4e7a98fb699633d4c4b74cb7996e18a25d4cba919612d3e5a7862e9d132ea47444fdd9fba18b27c8cf910c6939e61ae862c9fa33f4472f4e279c6e389a5d4ce2117513b4642c86211da239e47ba4f7f9c6e18b47bf8b8b16de18d4640862b0a9a30bc3114c818c6618a4640862317162dbc7bf86350c3239b47bd4c819efe18d464084990c4532066048b8b16de3dfc31a8c8118a6188a640c61d19023dfc30c8b8b16de33d43114c818c360a2c3118c2f1d6e155c6408ebc99eb18d46178eb70aae3c0a629cb8b16de18d4604830b0c3e04946298cf50bd6321c31083550c620c5c6af826f1efe17f475b8eb11e32391c7cd8b8b16de3dfc604826f061618d430f812518a617f478c8eb11d6e30bc67a8c870c4218c418b8d5f0c320f1c78185051b0a29d477f82ad18ca0ef42828619078e17f43108c0919d230447278b19168e33b45d58ff51fba10145858a7c9f37186c7cd8c65166a32045738f0b15952e2e31186190c6a3dfc2498b8b0c662c2430e86311812369c317829f0a0638dc5c9830b19960c5c3144da79b4e18b25c5cf7f0c62302430f8b8b0c5e18cc14f8d370c3e2a0430e86190c6618d471b8f7f092630245c5862f060a18c418c829f0c5a302c7048e9d0c3613b45de813d026a2f547cd86289a6f18ac69b86289503187c5c5862f150218c25c5c6351c6e18647bf84ed092618c460485ed0c6633d46c585a30b4a309c5c5861d1ac211447a586229ac335841ae862c9787187c18f8bc31d1a32827bfc62d0c4a0d743194d5f838e357a710ce211fd13b9e7738a749597187430f8acb1b0a2d0a744ce891c7a39a27cbcf9713b92eb631a8bad19fd30266048632a017402c31a4c098c5238dc604862f1efe18d46878b6f0c463e8c62b83071e5e18626c3c3171b0d3cbe2818635092638bc75d845508ae3cbc8078d8b0b4e30645824c5789261864584861c9f4718b47d1828b0c463dfc31a8d0f18122dbc24986190c5e266c48e86270f02367430f882118ae0c6c01d8dbf17ee18ac4b485fd179238bc6d08899178e3dac0928e371c7a0d5c1aa8f811de20f2c1e689f716ce3c9c31889dd1b163c7478c880d1512366c7bc8f451f063bcc6198af31c163ae47c68c6d124e3f846da8c211ef93dae71b86271efe343c6048b6f0c3213b47d18c5712d21e046ce861f10422fdc5e48da1123a18b4145862b1c5e22645e3862f0c4636fc3cc861d1016366c7b58f451f063bcc61983930c6a17f401d849313a2266c571835706aa2c8c77883cb1e3a18c44ef8c1f10da3ae44938fe118963b7c4fb8da312da3eec5b68b871ce638545b5844f1bf62fcc55f8b2d1662342458e8bfc984324cc49d4f818c3e18d471b81250c5a0a2c30c8e2f0bfa36fc01d831b09263e045c38c2116ce3c9c3188d8b054a0a8c78c8cd51ad239ec6ae8b551bd52db64ef8631183e36f46c48b5d19922db44f78f391dc21e6473d87810c3225e48068e2317423b644c44b238c6a124c571861f16463e046fb8c511e3a2d343188baf19aa34b27d1c6231efe18d46878c0916de124c30c84ed0c5a186c1e385051dd936fe1e384ed0c6a124c2828eec98af18d42a68c571c6e3baa717c35d0c593e5e4fb8b67139e38dc4e98f971c5e3d8c6348d8913be36fa604c62d1a1e3dfc30c8c090c46369e31a8e3706ba3dea806c97920193026314891d0f023674604880d17822f246d0861d0c3e38f44108d9b1ef23d146d3862d06ba22647c18ef31efe18d46878e370c4630bc2a68969186617f424c835506ae04944bc899b0c4e186418d8fa309da3d2c7d08cf1192e0f3430d863113be362c76090031f7e2b2c5b38fd7170e3ae469a89cf16be2fb47f08daf1c463b7c0b28ee11db62d6a7d1c91d0f023674604880d17822f246d0861d0c3e38f44108d9b1ef23d146d3862d06ba22647c18ef31efe18d46878e370c4630bc2a68969186618ac4fb835506ae25e44cd862110b23a247d18fe11b662eec31889dd18d221b46ea8fd514d92eee7bf86351a1e38dc3118c2f0a9a25a448e87811b3a30244068bc11792187430f8e3d1042366c7bc8f450c5a0d7444c8f831d123f8442c8fa30c420c6c6d08da71de630cc4fb85fd093204944bc899b17762b2c4368dd516ce273c70f89df18d234d47118ee119d625f479b896c9c3f187c5b389cf1c7a1e044108d9b1efe18d46878c2f0a9a25a448e8d9d17822f247bc8f451f063a247f08da11b4e3bcc61989f712f2266c70f4bbb9efe18d46878e370c4630bc2a68969123a1e046ce8c09101a2f045e4861d0c3e38f44108d9b1ef23d14316835d11323e0c7448fe1124e0c6c6d08da71de630cc4fb85fd0932)) (q (ReplayFast.packedGroup 6 0x4014576897d1dc23a946c48b5d199236cc79c8c6313ba2d3c6184c5b9d0e21646c68da1178e188431780f914c6299c7b289d11df62d4c31889df19ce2d3c405886d177e316c58a8f831e5a3bcc7f08c409d7b30247bf8b6f1d7a402a6eacb7710b222646cc886d1ba93f266438d0519ee3dfc2ad8f329c5f18cc71b8aa30c3618b401d849914d6299c2fe831b1c5e3f24551861b189218b41458e2f063638dc01d84990bfa379c30c84991bee3dfc5b7900b1d6e155c75e8f9d18a2336454f861d17be058c1858d1c9f93302462383591e0a18842ad822d04522eb47e4862f1f96380c74c8503153d379e624862d0516311c0458de71e0a188475e8fdd1e862eb40778d8b1d152a8e71b8aa31e7a188430c83c70c6630247368e6b0c3a03d40b18de89a0b0cfc6828ac2954738dc319862d1546141424c8ef71546141424c8ecf1546141424c85fd172e358c6ca83d318223a52767cb971b2a32ac5758fad1e1d3bde2d385a91a163bdc7878ece9ac7311c3108d631c0618745b98c470c42019c6858ac315a23e147274aa38a0a1264541863113be3dfc623862110b2266c5518b25035206940d181a10c3a202c44c8e0d0c663e7c65289691b1a2edc67c8f831c6e358c6b68f1114fe3d741e983d1089e1e0c4108fb5173237ec6cd89790aae3ac45978b8f1fd624cc5c28e490c5e3fec1f883e91e4a30cc3cb87af123a364c7fc4aa39c6e3dfc623862100ce2a8c627862d13362164318831f13be141424c8a830bfa2aac2ad8aa7067e0cec19e8ac30c5e273c6c58b330b4a18cc77b8f0f1df23ccc44c8e6b18aa35fc3cb8e470c3a203463d8a751d0e2efc2a68301123a363467c8bb712d2381c7c18ef312f20ef42ac8feb19662c044108bc319c63f0c2b283db12662e3c436898b0f063f147fd8e3117423b7c7a24aa7893214147bf8c470c42019c55380f91a2e064c7274aa79efe311c3108067154e3c0c54d862d04e612642828631063e2a8c6278aab0ab617f46c58c911ae62aec0818aa51d0635345688e1d0c5a383c5708adb0ab609cc282849914d6299c53f8e031ad63c1479d83d315aa3e9461e8c0d077a0d241a58d531b8a371c6e48b9d04ba0bec2bf8ab51e25387630e8f851c9d3c0e5518f7f188e18840338aa7154a2b4424c85050c620c7c6278aab0ab618b413981031a52323c0f0854d0ab2155c7278d4d03263e1456d8d270c3a03bc7818dfb1d06383c6b58ef915aa3c1479d8d5315c2081470e8d251f4a15fc558834b1b8e3c4a627c329065a2a9a555cf7f188e18842fe8bad19ee18bc64380f91a2e064c7274d63964a06846b14e83833205f47414aa5954a2aaa551c6311546040c18f8633189e2d8c695862f139e18c41728aad05c218b43198c4f1dee22647bf8273133617f40f083bd1c6e25e462386211df62164081831f13be141424c8a8314d60d641aa8357175a3adc70c855b0a9a155c79989690f2e3e1c31080670a0a12642fe82870c7e068c5688ac30b4a378c7878ef916022eaa7c3cd691e763e1c62c81351bf637fc62a886d0c3a20345d388211a762c9458a8bc30406348c7968565128e02844c587831ef1313e3168f7f04e617f464786311c6e311c310806702060c7c24c8b531b16359c1548ac31d623d0c5cc8d691922353414382051c3a0d5417d8c4f04b22d5c5428d531a752a8e7bf8c470c62040c18f8aa31a5e38dc5578aa91b16188403384990bfa2b0c5688d57164a06940d08bef1ada1874228844f181932be657821b193d35ee5df861f103e33446ac4edd9d8e187271ace351db92aae5558d169f271e5c30d88590c422e3c7968d971d273a4c7c94cbf96ce202a6a4c3db1a912ed65da8da1197e21646c64d439f3e207a53bc61d034a008c53b8d429a93008c6a44c6b8c4a3aec7c48c6a98273fa46098eae99b701840648d6a9ef336745e08bc91b363de46d08f831b4a3bd47b78edf1b262c447e08f459c4618a477083171ef629d4618891d1e8931ce5b88c729cb718741838e5a99cf18bc19f8e449c03022c1398d6a9be300a46f88e00972b366c7e18c138f06304c3cc4c419ede31025b7cf3d16dd311e6458c470c493cf63148f3d0c660d643164f3d9e7a2bdc3124f3d9efe18d42fc86331e7a2bdc30c8b950c360f1c31a84ed1c6e31543114f3d9e7a18ba5cac633172a339c31a84930c3213b47bf85f9181218cc316826f0516336c18d8e371af63cac78c8aeb1f223af454b8c51012e02647fe861d199e3b0a66dc62d0516187c71b8635092618642768f7f1812336c62c83cb079a3af46624b9586ba18b26bdc6331efe302430c8d8b0b52169c6bd8b9499cf18d47bf86330c5615346734e018c3a06940148e009f6f36cc7db8c6e9ec33ddc7b04b6192663fea7b0cfff1ec23d4a718cdaf1c622d827f3c81f1fce187a762c4891d89314e6c48c5298833b7c7118dbd1dc2362479c8c5398a62d7671b8b5c9ee33ddc8028f611ee12a365468c4096af30f4145861b077a2d5a645c62d06ba18ca576ce2315da2ba2773cee70c653f9e30e880b1fcd38ee6d98c6f18d2277c71d4bd397a6322a6accfc3171d3946317830701f639447194d138c3a0e446894fb9997a3ee2627cc4f1ab13fe68028fa712fa3b845d18f7b18623d347fc8eca95ef18cc1ae862c9dcf0c5c7734f979f2e3dea577caef15ee) (q (ReplayFast.packedGroup 6 0x1872587cbfb0c6638dc77f8b0f17c530563118c151bfe38ca683c9d10c5e318c6838fb719913fde6cd8ff69c9f188c2828e4e9f5732f47d54fdb9fc23f6a6efcddf0c4136be4bc8dae9c270a2c709861a951732f47ed4e35903e187c58b8e351b31330e30e8b670c5d2a3e623862100c22a3c6618a8b19993ad65b78eb50c5d36e64e78ee11b722774318862f139e31a46de4c1f9dc2399c60f4f4d92fa3d3259bcfff15d136be6d78b37197a40025d0cba10c45307e4e8862f0c62277c60f8dbc9d0b25a44bc8c329917311c645861e9eaf29c47ab4f7396a234347b94ec5988e3b1430f4d6b867e29c46b58dbb1d0930be76f8c2e9b7b36f46404c2f9b7a30ba640cc81199130be6178cc999922b1c6c44a8f951e2a4a7c9cbf71f2529de53b8618957b0d6455e8634981f0d646078634971b2e3478a86349a0b0cd4682863499b7336c30c4e019c021862744ce891b2d2bae6298aea9ee33dc43144c8b991633825dacbb50c45376e13b80671bb5337e67c8bb719bd317e2d58c5e986b30d47bf4d7b901635ea6cbc621103e187c6cb8ba8999333245ae4c019e7a21643c08d9d1b1933265638cc894cb299431a4e639cc618d27e4cfc90c6938ce71986349e633cc431a500fa01e18d261dc5fd0c693046608863496d32da431a4e4f9c9e18d2784cf090c69354e6a986349d433a8431a4ce999d218d2713ce270c693ea62a686349547153431a4c29985218d27a4cf490c693d767ae8634971b2e3431a4cfb99f618d2714ce290c6939fe73f86349cd739ac31a4d7d9afa18d264ccc990c69315662a863494c7155c31a4c538b4e18d27bdc5590c692fc62ce86349f73179431a4f018b5218d26eccdd91e023ee45f88f7b18c627746838c1f18a530d661a8b6e94cb2994531861b01162a8a742c33f1d092b1e5638632970f2e1c282861b0516022c01d8fa89ed325e465e8f68958f0d643164e639aa63c3a728cb6f0c3a06947284e338c4a12642818caa9dbb068476e4f5b8c3a187c668881f1016366458b8f6d07b23d6a798c5eb1e613c6e0458f1a9aab18bc18380fb1aaa38ca710c61b0f3239647104cc39986398c68b4a93952636ec6618e63990e398c67b4f159e2a2b1c61d4ed58bc218d25f5c6230bfe2fac76a4e9b8c6a17f474d4efd9dfa18d2551cbdb00623a8277ec5fd1df9340e31a85eb1cfe340a7e4cfc91546187c28184990bfa30043198b6f16a6115422b8c0d1c6e33cc5d64b538c3218cc562862c9f9318b41ae8632980318cc8078aa30c3e12642fe8c011f92186c5a98fbd07a638427decb53201e2a8c2fe849918023f2430d861f1c6e374c7de8c0c96a72d4c62c85fd0932403c6008fc90c362a8c30f850319e638dc24c85fd1cd638145d68e9b1b16347a5a9c5fd0932403c6008fc90c3618b41398aa30c3e140c5a98fb5077a33bc2fe8499201e30047e4861b0c5a3ed471b822d045237f424c85fd1e862eb46c58f3f1cd6347a677cd69187a38dc6778f3f1ce93f2631081a500ce18b41ac8f331c6e156c7a18bad1f92362c5688e32980318b4807862100ce2a8c30f8503093217f430e8c011546187c30e844b0c5a403c31080670a0612642fe8aa506b23ccc71b855b1dfe3d0c6e98edd1f920f441f883ed1b162f9c5688569191e3bba552caa30c3e1874225862d0a06126477f87971546187c24c85fd07a63ed45528c5907a60f44551861f0c3a112c807862100ce18b4139849916a6362c5f38de30c6218bc16e80f9067e30146d48f230c4e3bbc6478b790ab615346038d691a9a344c7e64b79893231646c583d107a62f9c3188de30c5e0b747778c8f1132403c42c8aa3103e2de430f85030c3a112c6098cf91f062a0c4058b95171e188419f80f91b5224745a48d330c5a0d544ef83bd12f209cc5cc8fb5189a1e0c5db8ef500ce266c5a985fd0ad224cc61e83e91ad21ebc5a782391c6e364c71889691dba3d8472e8ff8954b384471b8cfe9803186c1ac8f331c6e156c5cc8c011e862eb476e8fc91b1618bc7008aa515422b4407c80cd019e34c469381911c9538466a98c0c9cbb063468b4eef8c620c5c7778e5ca01f2a8c30f900f1c2218cc6808f3f0c363ccc2ad8e1118b22a8c30f8d010c6633cc3168d8b093217f472b828b1c6e32ec6708aaca01f187471b8ce09e7f362c1e883d317ce378c79f4e119546187c2818d010c6633cc3168d8b093217f4708861d201e2a8c30f8d010932363c2e88dd31f7a30326c7caa30c3e140c708861d1a020ef4551861f0c6633cc3168d8b093217f46c7500f8c36395c1458f33011632ec2ad8e37155b04a45d68d1f8c3a18bc18380f71a3e2ab46024f3f9e7e18c26c7c5031c6e3bb45d68cf71e7e128c6c786309a03340467986329a0338dc3168aa30c3e12642fe8f431a02374c799861a9a032a8c30f8d0108aa403a777ceef1a5134062fe84991a02140c67e84a91a32403a76ecb25034a3b72550caa1153a345a623cc471e792a8e551861b0c5a0a2c71b8e2f18b218cc1ac8ebd188e17f424c8aa30c3638dc319862d1c5e0d643108fc90f323a1c42c8d8d1b423bec73c889913362a0c5358a6714c62d4c72c8f330ab63d0c4bc8bad1b16379c31789d1123a3d9407c8fcb178e3e7c4b48c5b15ca169c6858c2710161e0c5bb8bc518ea39a45e78ef51fc230cc76f8dd51fe2) (ReplayFast.packedGroup 6 0x112c7198d071eb63d7a607cc2d0c5a188c5fd8c3b0c3618a4045828b1f92189c4bc899b181e187c5c38f9f199a25a45fa8b211ee6341a607cc2d19161884033862d17f6140c76e8c0f1c013c6e61686250c5a2fec61d861b1e0a3d0c6c58ca905163f2464586210c5e0cfc03382730116069407d8f1b1aaa2d0c6db8a8f09e23d7430f4f2d8c5a18a45cc828b06aa22647968caf1d56207c6bd8d5511323cb45e88fac9c4330b43cc862517f638845938783104213c47634fad985a2c9c31688991e5a34547b68fc31016069478d4cbd997a18c4312862317f63eb471b8e6b15d63c3a65ece37197a18943118bfb187639ac6748f2519222dd46eb8b1b0ac63c3c5978c429e4b30b431286231cd60f4c1e8862d0c52316465e8f250c462fec5758bea9e4b3f24792862717f630ec7478b511a1a25e4645862115862ec443687831b3a2ed444c891d178e21646c6806704e6266c4b48add0c5e3fa47f98f831de63dbc60f8e231f8224cc6014add985a188c312850517f630ec5d68add1952304477e8d4d1ada2e345928f5695870cfc5618add0c5d3c967928c2d1762188c64586250c6632f431080671cd60f441e98c590c5a09cc5fd8c3b164a31e46a28a711bea3cc45d68add19522b0c77e8d4d171a2a545a18fc90c513c9631186250c6639ac1e98bfb1eba35b430f8d7f089e3c947f5862e9beb30b43178df5067e0a7c18280f31c722a546ed4cbd8c4a18b43118bfb0c6632f430f844b0a0a30ec3158ea91c523bfc1e983d11a0532f631286330c563e7c3144ea9985a22645d887831b3a188c71b8c8b10b23634312862d0c5e30ec315863317f63aa473583d307a22f8c3188fe91fe63e0c4368b1512ce266c4bc8ce9077a2dd465e8b1b16822cbc314893319be15b42b48f9f1ede334c1f8881f183e3e4c67a4fe99fd232fc5e04bb18c4618942828bfb078e18b431984f11dd93a9e31780fb1d4d341661686210c463b7461d8067194634145d84c639dc2318a6d7c9791b5e2cdc6174b87985a18a45608f9f170e3f243154d85985a0c1462386211b0a3e7c10a8ba51e6a18aa6f8cc2d1be218725d2cc2d039e2e946f64c2d8c4618cc3168c2d186a18ac6608fc90c51330666087990c6618b41ae88991e7a21646dc8eb11ab230043c0882117ee33e47c186210c3e30b461a896916c230246c28e1b12f2388c79e885918021e046dc882117ee18cc316835d11322edc67c8f8319821e647588d591dea186c310861f185a30d44b48e371efe2dbc5f88be517f63c64604862b1b0a25e470d8f6f0c3a049469e899b0c522be46f28097199e3b9a758c6330c5a30b471b8f7f16de2fc47588bfb17ca3e441ae8b4b1fbd36e66dc8625186a30243148f7f16de2fc45f28e370c5a18ac1378cc10c360a2c54b8db90c4a2fec3114a979e322bac54b8c149b7318b41ae8632998333043114ee79dce36e2564cac9161d30565648c149c9f2b247274be595922f92532cac914c93ea65648fa8986b2b2461a4e639592398a6eccac91bb13c065648f00951f2b245474fc995923f2277ecac91df92e365648b8c9c672b247194d039592340a798cac91e61403e564900e98772b2461d4bad95922eb2608cac918212da65648b689f232b247c84d539592354a6ebcac91bad3a865648ea097c72b245f14d0b9592342c31a4feb95923faa758cac91d613cae5648f2a99d32b246744e9b95923a6a575cac915d539be564854d0c693bae5648eea9aeb2b246ba4aa395922a8a614cac918513d265648f489ebb2b247ae4cfb959233ea78ccac91e3138a65648e2899532b246544e7f959239fa735cac91cd535f65648d7c95bb2b2456e4c9995923262648cac9192131565648c5494c72b245314c539592314a63ecac918f93dee5648f7a97f72b245fd4b7595922dd276acac91da92fc65648bf09f732b247dc4ee595923b9267fcac919fd33de5648cf6998318cc3168cc106ba1892660cac90c5230d43158fc9181218b413789690a0a2fec30c83c7198224cc319899b1cde32c479e88590c423dfc5b78bf117ca30043c08e3706ba389c7768f2115d63c647c88f9d11322c9457d861d101a187c4108cf919be38f46cd831b1b0a3e0c6cf8e1b1f8a3fec4bc8daf1c463b847338f97186225f47b88d930f2e3c345608af915222d0a658ce37159232c43cc8f3d10b21e046ce8bbf101a2ae456487990c3221bc57b8f2095732ae458a4bbf977e3cf442c878117822c54742861f104238f47fb4ab995722bdc7844bbf959232c43cc8f3d10b21e0430c861d10162f0458a886f1e4218b41ae86329963186471b8cb10c6618b479e88591d0a2c545df8c2d101a112c55e86229d0b2b247bf8b6f17e22f9430c886f15ee18945fd8f911d623e72658cf3d10b21e044108bf710da2c52564cac90c593d7e7af8cb095d325e45744db19b623a12642cc850c312ee630d8e590f322ee460e8d4310192ba657490111c4532c66588f4c9f1f3e3c6e08ec919912c5e58b8af51c692c5e3c18799103e2c5c7688cb895e32bc46194eaf9d5e36ac5df4c6398c63d8c71d8cc897f32fe43104fff90b218847ff8aef1ea52b261ac86329ab32084593861d101a356267acffb1f553a2642c86211fa23a247218cf51ee1356630f88211c7a35625c5cb8b12cd3f6631783071fb203c45644d7b9af6)))) (q (q (ReplayFast.packedGroup 6 0x3fcc7c1886d176a36946cd8c451dea18cc42c8b150c3a06944cd89791d1e3dec5318ce9077a2d946bf8c111bfe2c641e9861f1f1638f418c8b67139e30f40458d670f2e332c6cc862912660c2c5888f711f923d447bb8af10c4e3e9c7b98edf18c530f66b48c3d18352d966168623187618946748b6517f6393c5d68a631ef61414310862b00ce18b41398cd10c3a06947c48cab07a6398c561861f15ba2b447c24d99985a36647498ba0965318943118bfb16523b946eb4b29985a188c61d862517f632446c5863319a218747758621034a18b4317830701f62ca47c48c0512ce31843188c531e023be430d8b7f185a3bac42c878319a220346cd886d0c4630ec3128bfb192218b43198d8b16523e24602896718c218c47808c531df2186c72c87991fa218844e88899194a2f045e48ff31f062ed46d28c451dea18740d2899b14d23b4c5b88adf123a40147f08fdb1f4e3b7c7708f691a0d2dfe5bf8eb514ee29bc065861f04c23a825bfcc2d0c4630ec3128bfb192218b46688eeb0c66362c5948f89180a259c63086311e02314c77c89dd0c5e18845bf8c2d0c5e3bac42c878319a220346cd886d0c3639643cc8fd10c5a18cc602896713a222646528bc117923fcc7c18bb51b4a311477a86210c3a266c7538d551be22dec56f8e91123a2c448028ff117223f847d38db118ba3b8476f8f8e980b30b430e86210c5e03ec18381a504e6019c19f8c0514ee35045688d551b762d0a594cc2d19a2187477586210c5e03ec31983070c4630ec3128bfb1922362c0d2862d1afe332c5948b7512ce2e2c7288a611bbe393c30d4b759dd618cc6308631185a334430e8621034a18bc6bf86250c460c1c61d8bfb1922362c66580fb16ea2f5c7288ddf1946187c18d8628988b2164668880d1782187444c8c451c7a2e3a630ccd10c3a18bc31983070c4a330c14f861f18c22c1418b862898c330b43178633053e334430e8eeb0c4203ec18381a50c4a18b43118bfb1f123184312862317f6375c61686250c463344661861f1c66397c1e88bfb1ba62f8c3168f8911322034652878317822f247f98f8310da2ed46d28eeb188a3bd43178633053e18743108307133630a46f8891d1fc22a2c7d58c1e98c318ac1398c6100ce35aa6f8cc2d04ee37c272fcc2d0c4a188c3168bfb1f123344775862f0c660a7c310861d01f60c1c0d2861b1cbe351c6ee802314e629bc02d862b1a4237f453d8f49156e309272fcc2d0c4a2264668880d194a1e0c5e08bc91fe63e0c7758cc3188a21b430e8e5f16222ed46d28ef516c218b431086330c462fec7c4861b190624747f88db1200a3e9c6168623187618945fd862d19a2187477586210c663e2466d82730c5632446018cc30c3e38cc281862f01f606944cd8e7f19ee321c7228ddf1afa307a7a4cbfb1e92375a601c99b180539fe73f8aff18be307a66dcc2d034a336c6738e450c56321c7d48cf6990730b4317861d034a09dc6418df118e5397e61688590f06186c72c87991cbe2c5c30f4eeb8c6630b43148cd10c3a1894316862317f630ec775862b04e6403c653808b0516395c7998e37197632a41168bad19ee31c43178c87060e3f645e68bfe994f18943118bfb1876186c6538e3714c6186c7bd86250c46311c30f8bfb1cc632ca653ce37175a33dc31786290c4a311c30f862317f6393c65384a30c62361c7624eeb8c4a188c5518c3b1c6e3baa601cf01183d33466688633180618ac65e8623113221b471b8c8b1c42188442c8b151a2a18943148c2d0c5a3e7c5dc861f0f06112c55e4cd1980618ac312862317f630ec668862f1dca38dc7d48cf699a330b466886310c4a32f430d8c030c6618a444c87991d0e18ac7578bc91fe63e0c3118f9f0c3e21b45da8da51dea259c4998ffb1516363442c86210896207c316828b1cb22af43c18c851fa22e8c7b88e891da2366448e8efb17a52e8e4ef8c030c56266c7d38ee117463da47c74cd1985a189465e861b180618cc31488990f323a1c3158eaf17923fcc7c1862317f63e7c30f886d176a369477a896712663fec5458d8d10b21884225850319a2207c316828b1cb2266c64c8a651c6e2af477f8ac91aea3d743c18aff13a236045ee8edf08ee116c6338f6d10162f2c65b8f711bb136363118e371915300e3198c2d0c4a32f430d862317f630ec71b8c03175a32a479986289807188c71b8c8b0c4232f4312862f1806363461681cf0c5a09cc30d808b0c522b047e4828b1b0a3e7c01d8bdb16862a3473b4d8d985a18bc60181cf0c4638dc6458621067e274444c8cbd0f323a1c42c8d8d1c422edc7f98f8300ce186c312862d011609cc72c899b17f630ec30f881f0a06112c76e8ebb18d62dc46418c730f0635ec7b2863113ba2f2c77a8ca316222fe47268f751b5d300e61686231c6e322c310862f067e226465e87991d0e21646c68e211fe63e0c4368b1500ce189431682730c362fec61d891d0c5224cc7828c031e86362c7968e431e36202c5cc8fe11ffe25a46a18fc2973330b43118cbd1c6e18a478d8933123a186c3cc86250c5a09cc645862110b2019c4368e21162a18bc19f8bfb18763c147a18d8b1e5a390c44c8e871b1a3fcc7c18c0317323f245da8bc71de60d544e8897913362ba46d88ee11dbe303c06580c917b6360c72681cd158234e430f8fe71e46) (ReplayFast.packedGroup 4 0x3a6c67b8bd71b16129c6ef8e509dd718a47758cd1103e2084312862316d2207c66888210c4a188c5fd8c910c3638dc6e98d5296d3330c7a1863116d2186a6a9c6231aa63faa648ce37185a3d0c3128bfb187632445d6862b19523cca7a1cc2d0c4a18b430e8bfb1876330c71b86311922342c3158f431e653246312861d17f630ec6488d0b0c62330c7378bac9dd738dc616863319a218747758621034a1894316862317f630ec594862b12d209cc0338df918c230b43128b290c56188c5fd8c3b175a32a468b8eeb16522d94311862517f630ec5d6850518aa2c0c6084c558c4618945fd8c3b175a14146088c2d0c4631543128bfb18762eb4654862d165218ac1398ca50c622fc477e8b8d1f723b545808c2d0c4618942828eeb0c42019c316827319a218740d28bfb18763a3c72783bd165630f47d8808b09fe33b46e68b131a923d042644d178c363ccc3144c618c5e318418380fb067e18c468b8c05185a334430e862101f60694311862517f637cc682861e980b3014616861d034a18b45fd8a7714e635fc7c44c05980a30b4315862f067e18b4139862317f6022c132861b159a3d047274c05980a362c6678f431dad329661686230c4a14145fd8c3b175a32a47758621165218ac033862d04e625a444c8cd1101a32943c18bc11792)) (q (ReplayFast.packedGroup 3 0x18b45fd8ce316022b12794c629185a3bac31786230c4a3344794861f0c6618740928c470c42396c053830701f63d5466186310c5a2fec61d8f431c6e342c30d8f1919fe14141e38d691d762eac5808c109e5318bc7758cd10c3a18943118bfb0a0618cc3148f291dd6188c31986250c5a18a4668850317f6384c6be8e9b1afe2b1274dcc2d0c6618b4317861d060e140c5fd8e9b0c4213b47ac8cfb0c5609cc55e8c591dd93d666168f551eb22af2794c6311e5238dc5c94abd89da140c3168bfb187635a46548e37157a3bb47958457079631f274dcc2d0c5e18741838bfb1876069407d8e5b1eaa029c6b48ca91c6e) (q (ReplayFast.packedGroup 2 0x18943118f290c5230ec6548eed0c3e2a8c3158f050c362fec6e98d529877188c3128f2917f630ec71b8bac9ddb18943118f2917f630ec776862319a23bac31486250c663244671861b0a0a18b45fd8c1115893bb671b8bac99c730b4312862d0c66324430d83c70a0a2fec67183db1dd9338e30d83c70a0a) (ReplayFast.packedGroup 0 0xc5a18cc1ae8e37185a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40004804000000000000000000008000000004004000040000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40004804000000000000000000008000000004004000040000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40004804000000000000000000008000000004004000040000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [54, 74, 86, 123, 206, 215, 218, 234] 0x40004804000000000000000000008000000004004000040000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
